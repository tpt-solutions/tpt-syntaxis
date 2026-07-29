use anyhow::Result;
use std::path::Path;
use std::sync::{Arc, Mutex};
use tracing::info;

use crate::backend::{backend_from_mode, HybridBackend};
use crate::compass::SearchCompass;
use crate::config::{BackendMode, Config};
use crate::discovery_output::{DiscoveryWriter, ProgressRecord};
use crate::openrouter::OpenRouterClient;
use crate::search::{ProgressCallback, SearchProgress, TrialSearch};
use crate::verify;

/// Goal statements can reference Mathlib symbols the search backends know
/// nothing about (they only produce tactic names). This maps a few keywords
/// to the Mathlib imports needed for the *statement itself* to parse; a
/// missing entry just makes verification correctly fail closed rather than
/// falsely accept, so this only needs to be extended as new goal domains
/// come up — it can never cause an incorrect "verified".
pub(crate) fn extra_imports_for_goal(goal: &str) -> Vec<&'static str> {
    let mut imports = Vec::new();
    let checks: &[(&str, &[&str])] = &[
        ("Prime", &["Mathlib.Data.Nat.Prime.Basic"]),
        ("Matrix", &["Mathlib.Data.Matrix.Basic"]),
        (
            "IsOpen",
            &[
                "Mathlib.Topology.Order.OrderClosed",
                "Mathlib.Topology.Instances.Real",
            ],
        ),
        (
            "IsClosed",
            &[
                "Mathlib.Topology.Order.OrderClosed",
                "Mathlib.Topology.Instances.Real",
            ],
        ),
        (
            "ContinuousOn",
            &[
                "Mathlib.Topology.ContinuousOn",
                "Mathlib.Topology.Instances.Real",
            ],
        ),
        ("HasDerivAt", &["Mathlib.Analysis.Calculus.Deriv.Basic"]),
        ("Real.exp", &["Mathlib.Analysis.SpecialFunctions.Exp"]),
        (
            "Real.sin",
            &["Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"],
        ),
        (
            "Real.cos",
            &["Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"],
        ),
        ("Finset", &["Mathlib.Data.Finset.Basic"]),
        ("gcd", &["Mathlib.Data.Nat.GCD.Basic"]),
        ("Gcd", &["Mathlib.Data.Nat.GCD.Basic"]),
        ("List.", &["Mathlib.Data.List.Basic"]),
        ("Set.", &["Mathlib.Data.Set.Basic"]),
        (
            "LinearIndependent",
            &["Mathlib.LinearAlgebra.LinearIndependent"],
        ),
    ];
    for (keyword, mods) in checks {
        if goal.contains(keyword) {
            for m in *mods {
                if !imports.contains(m) {
                    imports.push(*m);
                }
            }
        }
    }
    imports
}

pub struct Orchestrator {
    config: Config,
    writer: DiscoveryWriter,
}

impl Orchestrator {
    pub async fn new(config: Config) -> Result<Self> {
        let data_dir = Path::new("data");
        let writer = DiscoveryWriter::new(data_dir);
        Ok(Self { config, writer })
    }

    fn initial_state(&self) -> tpt_syntaxis_bridge::LeanTacticState {
        tpt_syntaxis_bridge::LeanTacticState {
            goals: vec![tpt_syntaxis_bridge::LeanGoal {
                name: None,
                hypothesis: vec![],
                target: self.config.search.initial_goal.clone(),
            }],
            messages: vec![],
            tactic_pos: None,
        }
    }

    pub async fn run(&self) -> Result<()> {
        if self.config.search.initial_goal.trim().is_empty() {
            anyhow::bail!(
                "No goal set: search.initial_goal is empty. Pass a goal explicitly \
                 (dashboard search form or config.toml) rather than running against a placeholder."
            );
        }

        let mode_name = format!("{:?}", self.config.discovery.backend).to_lowercase();
        info!("TPT Syntaxis starting in {} mode", mode_name);

        self.writer
            .mark_search_started(&mode_name, self.config.search.max_branches * 100);

        match &self.config.discovery.backend {
            BackendMode::Symbolic => {
                info!("Running in symbolic mode (zero AI cost)");
                self.run_symbolic().await?;
            }
            BackendMode::Ai => {
                info!("Running in AI mode");
                self.run_ai().await?;
            }
            BackendMode::Hybrid => {
                info!("Running in hybrid mode");
                self.run_hybrid().await?;
            }
        }

        Ok(())
    }

    async fn run_symbolic(&self) -> Result<()> {
        let backend = backend_from_mode(&BackendMode::Symbolic);
        let max_candidates = self.config.search.max_branches;
        let search = TrialSearch::new(backend, max_candidates);

        let initial = self.initial_state();
        let goal = self.config.search.initial_goal.clone();
        info!("Symbolic search targeting goal: {}", goal);

        let workspace_root = std::env::current_dir().unwrap_or_else(|_| ".".into());
        let extra_imports = extra_imports_for_goal(&goal);

        let progress_callback = self.create_progress_callback("symbolic", max_candidates);
        let result = search
            .search_with_progress(
                &initial,
                &goal,
                &workspace_root,
                &extra_imports,
                Some(progress_callback),
            )
            .await?;

        if result.success {
            self.record_discovery(&goal, &result.proof, "symbolic");
        }

        self.writer
            .mark_search_finished(&result, "symbolic", max_candidates);

        info!(
            "Symbolic search complete: success={}, candidates_tried={}",
            result.success, result.states_explored
        );
        Ok(())
    }

    /// AI-only mode: ask the model directly for tactics (no compass, no
    /// symbolic fallback) and, exactly like every other mode, only ever
    /// report/record success once one of those candidates has actually
    /// kernel-verified — an unverified "suggestion" is not a proof.
    async fn run_ai(&self) -> Result<()> {
        let client = OpenRouterClient::new(
            &self.config.ai.openrouter.api_key,
            &self.config.ai.openrouter.base_url,
        );

        let goal = self.config.search.initial_goal.clone();
        let suggestions = client
            .suggest_tactics(
                &self.config.ai.openrouter.tactic_model,
                &format!("Goal: {}", goal),
                5,
            )
            .await?;

        let workspace_root = std::env::current_dir().unwrap_or_else(|_| ".".into());
        let extra_imports = extra_imports_for_goal(&goal);

        let mut verified_proof: Option<Vec<String>> = None;
        for tactic in &suggestions {
            let candidate = vec![tactic.clone()];
            if let Ok(outcome) =
                verify::verify_proof(&workspace_root, &goal, &candidate, &extra_imports).await
            {
                if outcome.verified {
                    verified_proof = Some(candidate);
                    break;
                }
            }
        }

        let success = verified_proof.is_some();
        if let Some(proof) = &verified_proof {
            self.record_discovery(&goal, proof, "ai");
        }

        let result = crate::search::SearchResult {
            success,
            proof: verified_proof.unwrap_or_default(),
            states_explored: suggestions.len(),
            branches_pruned: 0,
            iterations: suggestions.len(),
            elapsed_ms: 0,
        };
        self.writer
            .mark_search_finished(&result, "ai", suggestions.len().max(1));

        info!(
            "AI search complete: success={}, candidates_tried={}",
            success,
            suggestions.len()
        );
        Ok(())
    }

    async fn run_hybrid(&self) -> Result<()> {
        let initial = self.initial_state();
        let goal = self.config.search.initial_goal.clone();
        info!("Hybrid search targeting goal: {}", goal);

        // The AI compass only ever returns lemma names/strategy metadata
        // (`CompassAdvice`), never tactic code — `HybridBackend` is what
        // turns those into concrete candidates. Oriented once per run, not
        // per candidate, to bound OpenRouter cost/latency; a failed/missing
        // API key falls back to symbolic-only candidates rather than
        // aborting the search.
        let client = OpenRouterClient::new(
            &self.config.ai.openrouter.api_key,
            &self.config.ai.openrouter.base_url,
        );
        let compass = SearchCompass::new(client, &self.config.ai.openrouter.compass_model);
        let compass_lemmas = match compass.orient(&initial).await {
            Ok(advice) => {
                info!(
                    "Compass suggested {} candidate lemma(s), proof shape {:?}",
                    advice.candidate_lemmas.len(),
                    advice.proof_shape
                );
                advice.candidate_lemmas
            }
            Err(e) => {
                info!(
                    "Compass orientation failed, continuing with symbolic-only candidates: {}",
                    e
                );
                Vec::new()
            }
        };

        let backend: Box<dyn crate::backend::DiscoveryBackend> =
            Box::new(HybridBackend::with_compass_lemmas(compass_lemmas));
        let max_candidates = self.config.search.max_branches;
        let search = TrialSearch::new(backend, max_candidates);

        let workspace_root = std::env::current_dir().unwrap_or_else(|_| ".".into());
        let extra_imports = extra_imports_for_goal(&goal);

        let progress_callback = self.create_progress_callback("hybrid", max_candidates);
        let result = search
            .search_with_progress(
                &initial,
                &goal,
                &workspace_root,
                &extra_imports,
                Some(progress_callback),
            )
            .await?;

        if result.success {
            self.record_discovery(&goal, &result.proof, "hybrid");
        }

        self.writer
            .mark_search_finished(&result, "hybrid", max_candidates);

        info!(
            "Hybrid search complete: success={}, candidates_tried={}",
            result.success, result.states_explored
        );
        Ok(())
    }

    /// Records a proof that has already kernel-verified (`TrialSearch`/
    /// `run_ai` only ever call this once `verify::verify_proof` reported
    /// `verified: true`) — there is no separate re-verification step here
    /// anymore, since "success" now only ever means "kernel-verified."
    fn record_discovery(&self, goal: &str, proof: &[String], mode: &str) {
        let slug = goal
            .replace(' ', "_")
            .replace('+', "plus")
            .replace('=', "eq");
        self.writer.write_discovery(
            &format!("{mode}_{slug}"),
            &format!("Kernel-verified by {mode} search: {goal}"),
            proof,
            if mode == "hybrid" {
                "NovelAndDeep"
            } else {
                "NovelButSimple"
            },
        );
        info!("Kernel verification PASSED for goal: {}", goal);
    }

    fn create_progress_callback(&self, mode: &str, _max_iterations: usize) -> ProgressCallback {
        let writer = self.writer.clone();
        let mode = mode.to_string();

        Arc::new(Mutex::new(Some(Box::new(
            move |progress: &SearchProgress| {
                let record = ProgressRecord {
                    running: true,
                    iterations: progress.iteration,
                    max_iterations: progress.max_iterations,
                    states_explored: progress.states_explored,
                    branches_pruned: progress.branches_pruned,
                    discoveries: writer.count_discoveries(),
                    new_discoveries: writer.new_discoveries(),
                    elapsed_ms: progress.elapsed_ms,
                    mode: mode.clone(),
                    started_at: None,
                };
                writer.update_progress(&record);
            },
        ))))
    }

    pub fn config(&self) -> &Config {
        &self.config
    }
}
