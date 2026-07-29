use anyhow::Result;
use std::path::PathBuf;
use std::sync::Arc;
use tokio::sync::Semaphore;
use tracing::{info, warn};

use crate::backend::DiscoveryBackend;
use crate::orchestrator::extra_imports_for_goal;
use crate::search::TrialSearch;
use tpt_syntaxis_bridge::LeanTacticState;

pub struct ParallelSearch {
    max_instances: usize,
    semaphore: Arc<Semaphore>,
}

impl ParallelSearch {
    pub fn new(max_instances: usize) -> Self {
        Self {
            max_instances,
            semaphore: Arc::new(Semaphore::new(max_instances)),
        }
    }

    /// Runs one `TrialSearch` per `(initial_state, goal)` pair concurrently,
    /// bounded by `max_instances`. `goal` must be the same closed
    /// proposition string the state's target was built from — it's needed
    /// separately because kernel verification (`verify::verify_proof`)
    /// checks the real Lean source, not the heuristic tactic state.
    pub async fn search_parallel(
        &self,
        initial_states: Vec<(LeanTacticState, String)>,
        backend_factory: impl Fn() -> Box<dyn DiscoveryBackend> + Send + Sync + 'static,
        max_candidates: usize,
        workspace_root: PathBuf,
    ) -> Vec<Result<crate::search::SearchResult>> {
        let mut handles = vec![];

        for (idx, (state, goal)) in initial_states.into_iter().enumerate() {
            let permit = match self.semaphore.clone().acquire_owned().await {
                Ok(p) => p,
                Err(_) => {
                    warn!("Semaphore closed, skipping instance {}", idx);
                    continue;
                }
            };
            let backend = backend_factory();
            let workspace_root = workspace_root.clone();

            handles.push(tokio::spawn(async move {
                let _permit = permit; // Held until task completes
                let search = TrialSearch::new(backend, max_candidates);
                let extra_imports = extra_imports_for_goal(&goal);
                let result = search
                    .search_with_progress(&state, &goal, &workspace_root, &extra_imports, None)
                    .await;
                info!("Instance {} completed", idx);
                result
            }));
        }

        let mut results = vec![];
        for handle in handles {
            match handle.await {
                Ok(r) => results.push(r),
                Err(e) => {
                    warn!("Search instance failed: {}", e);
                    results.push(Err(anyhow::anyhow!("Task join error: {}", e)));
                }
            }
        }

        results
    }

    pub fn max_instances(&self) -> usize {
        self.max_instances
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parallel_search_creation() {
        let ps = ParallelSearch::new(4);
        assert_eq!(ps.max_instances(), 4);
    }
}
