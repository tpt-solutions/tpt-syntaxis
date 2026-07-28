use anyhow::Result;
use std::path::Path;
use std::sync::{Arc, Mutex};
use tracing::info;

use crate::backend::backend_from_mode;
use crate::compass::SearchCompass;
use crate::config::{BackendMode, Config};
use crate::discovery_output::{DiscoveryWriter, ProgressRecord};
use crate::openrouter::OpenRouterClient;
use crate::search::{BeamSearch, MctsSearch, ProgressCallback, SearchProgress};
use crate::verify;

/// Goal statements can reference Mathlib symbols the search backends know
/// nothing about (they only produce tactic names). This maps a few keywords
/// to the Mathlib imports needed for the *statement itself* to parse; a
/// missing entry just makes verification correctly fail closed rather than
/// falsely accept, so this only needs to be extended as new goal domains
/// come up — it can never cause an incorrect "verified".
fn extra_imports_for_goal(goal: &str) -> Vec<&'static str> {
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
        let search = BeamSearch::new(backend, self.config.search.beam_width, 100);

        let initial = self.initial_state();
        let goal = &self.config.search.initial_goal;
        info!("Symbolic search targeting goal: {}", goal);

        let progress_callback = self.create_progress_callback("symbolic", 100);
        let result = search
            .search_with_progress(&initial, Some(progress_callback))
            .await?;

        if result.success && !result.proof.is_empty() {
            self.writer.mark_verifying(&result, "symbolic", 100);
            self.verify_and_record(goal, &result.proof, "symbolic")
                .await;
        }

        self.writer.mark_search_finished(&result, "symbolic", 100);

        info!(
            "Symbolic search complete: success={}, explored={}, pruned={}",
            result.success, result.states_explored, result.branches_pruned
        );
        Ok(())
    }

    async fn run_ai(&self) -> Result<()> {
        let client = OpenRouterClient::new(
            &self.config.ai.openrouter.api_key,
            &self.config.ai.openrouter.base_url,
        );

        let goal = &self.config.search.initial_goal;
        let suggestions = client
            .suggest_tactics(
                &self.config.ai.openrouter.tactic_model,
                &format!("Goal: {}", goal),
                5,
            )
            .await?;

        if !suggestions.is_empty() {
            self.writer.write_discovery(
                &format!(
                    "ai_{}",
                    goal.replace(' ', "_")
                        .replace('+', "plus")
                        .replace('=', "eq")
                ),
                &format!("AI-suggested tactics for: {}", goal),
                &suggestions,
                "NovelButSimple",
            );
        }

        let fake_result = crate::search::SearchResult {
            success: !suggestions.is_empty(),
            proof: suggestions.clone(),
            states_explored: 1,
            branches_pruned: 0,
            iterations: 1,
            elapsed_ms: 0,
        };
        self.writer.mark_search_finished(&fake_result, "ai", 1);

        info!("AI suggested tactics: {:?}", suggestions);
        Ok(())
    }

    async fn run_hybrid(&self) -> Result<()> {
        let client = OpenRouterClient::new(
            &self.config.ai.openrouter.api_key,
            &self.config.ai.openrouter.base_url,
        );

        let compass = SearchCompass::new(client, &self.config.ai.openrouter.compass_model);

        let backend = backend_from_mode(&BackendMode::Hybrid);
        let max_iter = self.config.search.max_branches * 100;

        let mcts = MctsSearch::new(backend, max_iter);
        let initial = self.initial_state();
        let goal = &self.config.search.initial_goal;
        info!("Hybrid search targeting goal: {}", goal);

        let progress_callback = self.create_progress_callback("hybrid", max_iter);
        let result = mcts
            .search_with_progress(&initial, Some(progress_callback))
            .await?;

        if result.success && !result.proof.is_empty() {
            self.writer.mark_verifying(&result, "hybrid", max_iter);
            self.verify_and_record(goal, &result.proof, "hybrid").await;
        }

        self.writer
            .mark_search_finished(&result, "hybrid", max_iter);

        info!(
            "Hybrid search complete: success={}, explored={}, pruned={}",
            result.success, result.states_explored, result.branches_pruned
        );

        drop(compass);
        Ok(())
    }

    /// Compiles a heuristically-"found" proof against the real Lean kernel
    /// before ever writing it to `discoveries.jsonl`. The search backends'
    /// notion of success is just pattern-matching on tactic names — this is
    /// the only point where that gets checked against ground truth.
    async fn verify_and_record(&self, goal: &str, proof: &[String], mode: &str) {
        let workspace_root = std::env::current_dir().unwrap_or_else(|_| ".".into());
        let extra_imports = extra_imports_for_goal(goal);

        let outcome = verify::verify_proof(&workspace_root, goal, proof, &extra_imports).await;

        match outcome {
            Ok(outcome) if outcome.verified => {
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
            Ok(outcome) => {
                info!(
                    "Kernel verification FAILED for goal: {} — heuristic search claimed success \
                     but the proof did not actually check; discarding. Log: {}",
                    goal, outcome.log
                );
            }
            Err(e) => {
                info!(
                    "Kernel verification could not run for goal: {} — {}",
                    goal, e
                );
            }
        }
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
