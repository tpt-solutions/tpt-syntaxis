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
        let mode_name = format!("{:?}", self.config.discovery.backend).to_lowercase();
        info!("TPT Syntaxis starting in {} mode", mode_name);

        self.writer.mark_search_started(&mode_name, self.config.search.max_branches * 100);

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
        let result = search.search_with_progress(&initial, Some(progress_callback)).await?;

        if result.success && !result.proof.is_empty() {
            self.writer.write_discovery(
                &format!("symbolic_{}", goal.replace(' ', "_").replace('+', "plus").replace('=', "eq")),
                &format!("Proved by symbolic search: {}", goal),
                &result.proof,
                "NovelButSimple",
            );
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
                &format!("ai_{}", goal.replace(' ', "_").replace('+', "plus").replace('=', "eq")),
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

        let compass = SearchCompass::new(
            client,
            &self.config.ai.openrouter.compass_model,
        );

        let backend = backend_from_mode(&BackendMode::Hybrid);
        let max_iter = self.config.search.max_branches * 100;

        let mcts = MctsSearch::new(backend, max_iter);
        let initial = self.initial_state();
        let goal = &self.config.search.initial_goal;
        info!("Hybrid search targeting goal: {}", goal);

        let progress_callback = self.create_progress_callback("hybrid", max_iter);
        let result = mcts.search_with_progress(&initial, Some(progress_callback)).await?;

        if result.success && !result.proof.is_empty() {
            self.writer.write_discovery(
                &format!("hybrid_{}", goal.replace(' ', "_").replace('+', "plus").replace('=', "eq")),
                &format!("Discovered by hybrid MCTS search: {}", goal),
                &result.proof,
                "NovelAndDeep",
            );
        }

        self.writer.mark_search_finished(&result, "hybrid", max_iter);

        info!(
            "Hybrid search complete: success={}, explored={}, pruned={}",
            result.success, result.states_explored, result.branches_pruned
        );

        drop(compass);
        Ok(())
    }

    fn create_progress_callback(&self, mode: &str, _max_iterations: usize) -> ProgressCallback {
        let writer = self.writer.clone();
        let mode = mode.to_string();
        
        Arc::new(Mutex::new(Some(Box::new(move |progress: &SearchProgress| {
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
        }))))
    }

    pub fn config(&self) -> &Config {
        &self.config
    }
}
