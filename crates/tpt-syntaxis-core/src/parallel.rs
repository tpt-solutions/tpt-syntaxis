use anyhow::Result;
use std::sync::Arc;
use tokio::sync::Semaphore;
use tracing::{info, warn};

use crate::backend::DiscoveryBackend;
use crate::search::BeamSearch;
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

    pub async fn search_parallel(
        &self,
        initial_states: Vec<LeanTacticState>,
        backend_factory: impl Fn() -> Box<dyn DiscoveryBackend> + Send + Sync + 'static,
        beam_width: usize,
    ) -> Vec<Result<crate::search::SearchResult>> {
        let mut handles = vec![];

        for (idx, state) in initial_states.into_iter().enumerate() {
            let permit = match self.semaphore.clone().acquire_owned().await {
                Ok(p) => p,
                Err(_) => {
                    warn!("Semaphore closed, skipping instance {}", idx);
                    continue;
                }
            };
            let backend = backend_factory();
            let bw = beam_width;

            handles.push(tokio::spawn(async move {
                let _permit = permit; // Held until task completes
                let search = BeamSearch::new(backend, bw, 100);
                let result = search.search(&state).await;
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
