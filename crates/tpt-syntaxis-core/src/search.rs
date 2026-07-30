use std::sync::{Arc, Mutex};
use std::time::Instant;

use serde::{Deserialize, Serialize};
use tpt_syntaxis_bridge::LeanTacticState;

use crate::backend::DiscoveryBackend;
use crate::verify;

// ── Progress Callback ──

/// Progress callback type for reporting search progress
pub type ProgressCallback = Arc<Mutex<Option<Box<dyn Fn(&SearchProgress) + Send + Sync>>>>;

#[derive(Debug, Clone)]
pub struct SearchProgress {
    pub iteration: usize,
    pub max_iterations: usize,
    pub states_explored: usize,
    pub branches_pruned: usize,
    pub elapsed_ms: u64,
}

impl SearchProgress {
    pub fn new(
        iteration: usize,
        max_iterations: usize,
        states_explored: usize,
        branches_pruned: usize,
        elapsed_ms: u64,
    ) -> Self {
        Self {
            iteration,
            max_iterations,
            states_explored,
            branches_pruned,
            elapsed_ms,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SearchResult {
    pub success: bool,
    pub proof: Vec<String>,
    pub states_explored: usize,
    pub branches_pruned: usize,
    pub iterations: usize,
    pub elapsed_ms: u64,
}

/// A search that only ever reports `success` after a real Lean kernel check.
///
/// Earlier versions of this search simulated tactic application by pattern-
/// matching tactic *names* (`apply_tactic_heuristic`) and treated a
/// heuristic "goal closed" as `success`, with the real kernel check
/// (`verify::verify_proof`) run once, separately, at the very end. That let
/// the search report `success=true` for candidates the kernel then rejected
/// almost every time on anything beyond bare arithmetic — the heuristic
/// never reasoned about the goal, it just guessed. `TrialSearch` instead
/// tries each candidate tactic script against the real kernel directly, in
/// ranked order, and stops at the first one that actually verifies: a
/// candidate either kernel-verifies or it doesn't, with nothing in between
/// that could be mistaken for progress.
pub struct TrialSearch {
    backend: Box<dyn DiscoveryBackend>,
    max_candidates: usize,
}

impl TrialSearch {
    pub fn new(backend: Box<dyn DiscoveryBackend>, max_candidates: usize) -> Self {
        Self {
            backend,
            max_candidates: max_candidates.max(1),
        }
    }

    /// Builds ranked candidate tactic scripts from the backend's tactic
    /// suggestions. A goal still headed by a binder needs `intros` applied
    /// before a closing tactic can even be tried against it — see
    /// `SymbolicBackend::suggest_from_simp` — so any other suggested tactic
    /// is combined with a leading `intros` whenever the backend offered one.
    fn build_candidates(&self, suggestions: Vec<(String, f64)>) -> Vec<Vec<String>> {
        let has_intro = suggestions.iter().any(|(t, _)| t == "intros");
        let mut candidates: Vec<Vec<String>> = Vec::new();
        for (tactic, _prior) in suggestions {
            if tactic == "intros" {
                continue;
            }
            if has_intro {
                candidates.push(vec!["intros".to_string(), tactic]);
            } else {
                candidates.push(vec![tactic]);
            }
        }
        candidates.truncate(self.max_candidates);
        candidates
    }

    pub async fn search_with_progress(
        &self,
        initial_state: &LeanTacticState,
        goal: &str,
        workspace_root: &std::path::Path,
        extra_imports: &[&str],
        progress_callback: Option<ProgressCallback>,
    ) -> anyhow::Result<SearchResult> {
        let start = Instant::now();

        let suggestions = self
            .backend
            .suggest_tactics_weighted(initial_state, self.max_candidates)
            .await?;
        let candidates = self.build_candidates(suggestions);
        let total = candidates.len().max(1);

        let mut states_explored = 0;
        for candidate in &candidates {
            states_explored += 1;

            if let Some(ref cb) = progress_callback {
                let progress = SearchProgress::new(
                    states_explored,
                    total,
                    states_explored,
                    0,
                    start.elapsed().as_millis() as u64,
                );
                if let Ok(guard) = cb.lock() {
                    if let Some(ref f) = *guard {
                        f(&progress);
                    }
                }
            }

            let outcome =
                verify::verify_proof(workspace_root, goal, candidate, extra_imports).await;
            if let Ok(outcome) = outcome {
                if outcome.verified {
                    return Ok(SearchResult {
                        success: true,
                        proof: candidate.clone(),
                        states_explored,
                        branches_pruned: 0,
                        iterations: states_explored,
                        elapsed_ms: start.elapsed().as_millis() as u64,
                    });
                }
            }
        }

        Ok(SearchResult {
            success: false,
            proof: Vec::new(),
            states_explored,
            branches_pruned: 0,
            iterations: states_explored,
            elapsed_ms: start.elapsed().as_millis() as u64,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backend::SymbolicBackend;

    #[test]
    fn test_search_result_has_new_fields() {
        let result = SearchResult {
            success: true,
            proof: vec!["norm_num".to_string()],
            states_explored: 10,
            branches_pruned: 2,
            iterations: 100,
            elapsed_ms: 500,
        };
        assert_eq!(result.iterations, 100);
        assert_eq!(result.elapsed_ms, 500);
    }

    #[test]
    fn test_build_candidates_prepends_intros_for_quantified_goals() {
        let search = TrialSearch::new(Box::new(SymbolicBackend::new()), 8);
        let suggestions = vec![("intros".to_string(), 1.0), ("norm_num".to_string(), 1.0)];
        let candidates = search.build_candidates(suggestions);
        assert_eq!(
            candidates,
            vec![vec!["intros".to_string(), "norm_num".to_string()]]
        );
    }

    #[test]
    fn test_build_candidates_bare_tactic_without_intro() {
        let search = TrialSearch::new(Box::new(SymbolicBackend::new()), 8);
        let suggestions = vec![("norm_num".to_string(), 1.0), ("ring".to_string(), 1.0)];
        let candidates = search.build_candidates(suggestions);
        assert_eq!(
            candidates,
            vec![vec!["norm_num".to_string()], vec!["ring".to_string()]]
        );
    }

    #[test]
    fn test_build_candidates_respects_max_candidates() {
        let search = TrialSearch::new(Box::new(SymbolicBackend::new()), 2);
        let suggestions = vec![
            ("norm_num".to_string(), 1.0),
            ("ring".to_string(), 1.0),
            ("omega".to_string(), 1.0),
        ];
        let candidates = search.build_candidates(suggestions);
        assert_eq!(candidates.len(), 2);
    }
}
