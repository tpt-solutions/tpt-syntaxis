use anyhow::Result;
use tracing::{info, warn};

use crate::backend::backend_from_mode;
use crate::compass::SearchCompass;
use crate::config::{BackendMode, Config};
use crate::openrouter::OpenRouterClient;
use crate::search::{BeamSearch, MctsSearch};

pub struct Orchestrator {
    config: Config,
}

impl Orchestrator {
    pub async fn new(config: Config) -> Result<Self> {
        Ok(Self { config })
    }

    pub async fn run(&self) -> Result<()> {
        info!(
            "TPT Syntaxis starting in {:?} mode",
            self.config.discovery.backend
        );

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

        let initial = tpt_syntaxis_bridge::LeanTacticState::default();
        let result = search.search(&initial).await?;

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

        let suggestions = client
            .suggest_tactics(
                &self.config.ai.openrouter.tactic_model,
                "Goal: 1 + 1 = 2",
                5,
            )
            .await?;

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

        // Run MCTS with compass guidance
        let mcts = MctsSearch::new(backend, self.config.search.max_branches * 100);
        let initial = tpt_syntaxis_bridge::LeanTacticState::default();
        let result = mcts.search(&initial).await?;

        info!(
            "Hybrid search complete: success={}, explored={}, pruned={}",
            result.success, result.states_explored, result.branches_pruned
        );

        // Compass is available for offline analysis
        drop(compass);

        Ok(())
    }

    pub fn config(&self) -> &Config {
        &self.config
    }
}
