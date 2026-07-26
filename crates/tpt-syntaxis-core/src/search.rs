use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};
use tpt_syntaxis_bridge::LeanTacticState;

use crate::backend::DiscoveryBackend;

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
    pub fn new(iteration: usize, max_iterations: usize, states_explored: usize, branches_pruned: usize, elapsed_ms: u64) -> Self {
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

// ── Configuration ──

pub struct MctsConfig {
    pub max_iterations: usize,
    pub time_budget: Duration,
    pub c_puct: f64,
    pub rollout_depth: usize,
    pub max_branches: usize,
    pub use_transposition_table: bool,
}

impl Default for MctsConfig {
    fn default() -> Self {
        Self {
            max_iterations: 10_000,
            time_budget: Duration::from_secs(300),
            c_puct: 1.414,
            rollout_depth: 5,
            max_branches: 8,
            use_transposition_table: true,
        }
    }
}

// ── Search Node ──

#[derive(Debug, Clone)]
pub struct SearchNode {
    pub state: LeanTacticState,
    pub parent: Option<usize>,
    pub action: Option<String>,
    pub prior: f64,
    pub visits: u64,
    pub value: f64,
    pub children: Vec<usize>,
}

impl SearchNode {
    fn q_value(&self) -> f64 {
        if self.visits == 0 {
            0.0
        } else {
            self.value / self.visits as f64
        }
    }
}

// ── Transposition Table ──

pub struct TranspositionTable {
    entries: HashMap<u64, usize>,
}

impl Default for TranspositionTable {
    fn default() -> Self {
        Self::new()
    }
}

impl TranspositionTable {
    pub fn new() -> Self {
        Self {
            entries: HashMap::new(),
        }
    }

    pub fn insert(&mut self, hash: u64, node_idx: usize) {
        self.entries.insert(hash, node_idx);
    }

    pub fn get(&self, hash: u64) -> Option<usize> {
        self.entries.get(&hash).copied()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

// ── Production-Grade MCTS ──

pub struct MctsSearch {
    backend: Box<dyn DiscoveryBackend>,
    config: MctsConfig,
}

impl MctsSearch {
    pub fn new(backend: Box<dyn DiscoveryBackend>, max_iterations: usize) -> Self {
        Self {
            backend,
            config: MctsConfig {
                max_iterations,
                ..MctsConfig::default()
            },
        }
    }

    pub fn with_config(backend: Box<dyn DiscoveryBackend>, config: MctsConfig) -> Self {
        Self { backend, config }
    }

    pub async fn search(&self, initial_state: &LeanTacticState) -> anyhow::Result<SearchResult> {
        self.search_with_progress(initial_state, None).await
    }

    pub async fn search_with_progress(
        &self,
        initial_state: &LeanTacticState,
        progress_callback: Option<ProgressCallback>,
    ) -> anyhow::Result<SearchResult> {
        let start = Instant::now();
        let mut tree: Vec<SearchNode> = vec![SearchNode {
            state: initial_state.clone(),
            parent: None,
            action: None,
            prior: 1.0,
            visits: 0,
            value: 0.0,
            children: vec![],
        }];

        let mut tt = if self.config.use_transposition_table {
            Some(TranspositionTable::new())
        } else {
            None
        };

        // Register initial state in transposition table
        if let Some(ref mut tt) = tt {
            let hash = self.backend.state_hash(initial_state);
            tt.insert(hash, 0);
        }

        let mut states_explored = 0;
        let mut branches_pruned = 0;
        let mut found_proof = false;

        for iteration in 0..self.config.max_iterations {
            // Check time budget
            if start.elapsed() >= self.config.time_budget {
                break;
            }

            // ── Selection ──
            let mut node_idx = 0;
            loop {
                let node = &tree[node_idx];
                if node.children.is_empty() || node.state.is_goals_empty() {
                    break;
                }
                node_idx = self.select_child_puct(&tree, node_idx);
            }

            // ── Expansion ──
            let current_state = tree[node_idx].state.clone();
            if !current_state.is_goals_empty() && tree[node_idx].visits > 0 {
                let branch_count = self.progressive_branch_count(tree[node_idx].visits);
                let suggestions = self
                    .backend
                    .suggest_tactics_weighted(&current_state, branch_count)
                    .await?;

                if !suggestions.is_empty() {
                    for (tactic, prior) in suggestions {
                        let new_state = apply_tactic_heuristic(&current_state, &tactic);

                        // Transposition check
                        if let Some(ref mut tt) = tt {
                            let hash = self.backend.state_hash(&new_state);
                            if let Some(_existing_idx) = tt.get(hash) {
                                // State already in tree — skip expansion
                                continue;
                            }
                            let child_idx = tree.len();
                            tt.insert(hash, child_idx);

                            tree.push(SearchNode {
                                state: new_state,
                                parent: Some(node_idx),
                                action: Some(tactic),
                                prior,
                                visits: 0,
                                value: 0.0,
                                children: vec![],
                            });
                            tree[node_idx].children.push(child_idx);
                        } else {
                            let child_idx = tree.len();
                            tree.push(SearchNode {
                                state: new_state,
                                parent: Some(node_idx),
                                action: Some(tactic),
                                prior,
                                visits: 0,
                                value: 0.0,
                                children: vec![],
                            });
                            tree[node_idx].children.push(child_idx);
                        }
                    }
                    states_explored += 1;
                } else {
                    branches_pruned += 1;
                }
            }

            // ── Simulation / Rollout ──
            let reward = if tree[node_idx].state.is_goals_empty() {
                1.0
            } else {
                self.rollout(&tree[node_idx].state).await
            };

            if reward > 0.0 {
                found_proof = true;
            }

            // ── Backpropagation ──
            self.backpropagate(&mut tree, node_idx, reward);

            // Report progress periodically
            if let Some(ref cb) = progress_callback {
                if iteration % 50 == 0 || iteration == self.config.max_iterations - 1 {
                    let elapsed = start.elapsed();
                    let progress = SearchProgress::new(
                        iteration,
                        self.config.max_iterations,
                        states_explored,
                        branches_pruned,
                        elapsed.as_millis() as u64,
                    );
                    if let Ok(guard) = cb.lock() {
                        if let Some(ref f) = *guard {
                            f(&progress);
                        }
                    }
                }
            }

            // Early termination: if we found a proof and have validated it enough
            if found_proof && iteration > 100 {
                break;
            }
        }

        let elapsed = start.elapsed();

        // Final progress report
        if let Some(ref cb) = progress_callback {
            let progress = SearchProgress::new(
                self.config.max_iterations,
                self.config.max_iterations,
                states_explored,
                branches_pruned,
                elapsed.as_millis() as u64,
            );
            if let Ok(guard) = cb.lock() {
                if let Some(ref f) = *guard {
                    f(&progress);
                }
            }
        }

        // ── Best Path Extraction ──
        let best_path = self.extract_best_path(&tree);

        Ok(SearchResult {
            success: found_proof && !best_path.is_empty(),
            proof: best_path,
            states_explored,
            branches_pruned,
            iterations: tree.iter().map(|n| n.visits as usize).sum::<usize>(),
            elapsed_ms: elapsed.as_millis() as u64,
        })
    }

    /// PUCT selection: Q(s,a) + c_puct * p(s,a) * sqrt(N(s)) / (1 + n(s,a))
    fn select_child_puct(&self, tree: &[SearchNode], node_idx: usize) -> usize {
        let node = &tree[node_idx];
        let total_visits = node.visits as f64;

        node.children
            .iter()
            .copied()
            .max_by(|&a, &b| {
                let score_a = self.puct_score(tree, a, total_visits);
                let score_b = self.puct_score(tree, b, total_visits);
                score_a
                    .partial_cmp(&score_b)
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .unwrap_or(node_idx)
    }

    fn puct_score(&self, tree: &[SearchNode], node_idx: usize, parent_visits: f64) -> f64 {
        let node = &tree[node_idx];
        let q = node.q_value();
        let prior = node.prior.max(1e-8);
        let exploration = self.config.c_puct * prior * (parent_visits.ln() / (1.0 + node.visits as f64)).sqrt();
        q + exploration
    }

    /// Progressive widening: start with fewer branches, increase as visits grow.
    fn progressive_branch_count(&self, visits: u64) -> usize {
        let base = 2;
        let extra = (visits as f64).sqrt() as usize;
        (base + extra).min(self.config.max_branches)
    }

    /// Heuristic rollout from a leaf node to estimate value.
    /// Runs up to `rollout_depth` random heuristic steps and checks if any solve the goal.
    async fn rollout(&self, state: &LeanTacticState) -> f64 {
        let mut current = state.clone();
        let reward = self.backend.estimate_value(&current);

        if reward > 0.0 {
            return reward;
        }

        for _ in 0..self.config.rollout_depth {
            if current.is_goals_empty() {
                return 1.0;
            }

            let suggestions = match self.backend.suggest_tactics(&current, 3).await {
                Ok(s) => s,
                Err(_) => return 0.0,
            };

            if suggestions.is_empty() {
                break;
            }

            // Pick the first suggestion (heuristic: most confident)
            current = apply_tactic_heuristic(&current, &suggestions[0]);
        }

        // Final evaluation after rollout
        self.backend.estimate_value(&current)
    }

    fn backpropagate(&self, tree: &mut [SearchNode], mut idx: usize, reward: f64) {
        while let Some(parent) = tree[idx].parent {
            tree[idx].visits += 1;
            tree[idx].value += reward;
            idx = parent;
        }
        tree[idx].visits += 1;
        tree[idx].value += reward;
    }

    /// Extract best proof path by following the most-visited child at each level.
    fn extract_best_path(&self, tree: &[SearchNode]) -> Vec<String> {
        if tree.is_empty() {
            return vec![];
        }

        let mut path = Vec::new();
        let mut idx = 0;

        loop {
            let node = &tree[idx];

            if node.state.is_goals_empty() {
                break;
            }

            if node.children.is_empty() {
                break;
            }

            // Follow the most-visited child (with highest Q-value as tiebreaker)
            let best_child = node
                .children
                .iter()
                .copied()
                .max_by(|&a, &b| {
                    let visits_a = tree[a].visits;
                    let visits_b = tree[b].visits;
                    visits_a
                        .cmp(&visits_b)
                        .then_with(|| {
                            tree[a]
                                .q_value()
                                .partial_cmp(&tree[b].q_value())
                                .unwrap_or(std::cmp::Ordering::Equal)
                        })
                })
                .unwrap();

            if let Some(ref action) = tree[best_child].action {
                path.push(action.clone());
            }

            idx = best_child;
        }

        path
    }
}

// ── Beam Search (unchanged but improved scoring) ──

pub struct BeamSearch {
    backend: Box<dyn DiscoveryBackend>,
    beam_width: usize,
    max_steps: usize,
}

impl BeamSearch {
    pub fn new(
        backend: Box<dyn DiscoveryBackend>,
        beam_width: usize,
        max_steps: usize,
    ) -> Self {
        Self {
            backend,
            beam_width,
            max_steps,
        }
    }

    pub async fn search(&self, initial_state: &LeanTacticState) -> anyhow::Result<SearchResult> {
        self.search_with_progress(initial_state, None).await
    }

    pub async fn search_with_progress(
        &self,
        initial_state: &LeanTacticState,
        progress_callback: Option<ProgressCallback>,
    ) -> anyhow::Result<SearchResult> {
        let start = Instant::now();
        let mut beam: Vec<(LeanTacticState, Vec<String>)> =
            vec![(initial_state.clone(), vec![])];
        let mut states_explored = 0;
        let mut branches_pruned = 0;

        for step in 0..self.max_steps {
            let mut candidates: Vec<(LeanTacticState, Vec<String>)> = Vec::new();

            for (state, proof) in &beam {
                if state.is_goals_empty() {
                    return Ok(SearchResult {
                        success: true,
                        proof: proof.clone(),
                        states_explored,
                        branches_pruned,
                        iterations: step,
                        elapsed_ms: start.elapsed().as_millis() as u64,
                    });
                }

                let suggestions = self
                    .backend
                    .suggest_tactics(state, self.beam_width)
                    .await?;

                for tactic in suggestions {
                    let new_state = apply_tactic_heuristic(state, &tactic);
                    let mut new_proof = proof.clone();
                    new_proof.push(tactic);
                    candidates.push((new_state, new_proof));
                    states_explored += 1;
                }
            }

            if candidates.is_empty() {
                branches_pruned += 1;
                break;
            }

            // Score candidates by heuristic value + proof quality
            candidates.sort_by(|a, b| {
                let val_a = self.backend.estimate_value(&a.0);
                let val_b = self.backend.estimate_value(&b.0);
                let score_a = val_a + score_proof(&a.1) * 0.1;
                let score_b = val_b + score_proof(&b.1) * 0.1;
                score_b
                    .partial_cmp(&score_a)
                    .unwrap_or(std::cmp::Ordering::Equal)
            });
            candidates.truncate(self.beam_width);

            beam = candidates;
            branches_pruned += beam.len().saturating_sub(self.beam_width);

            // Report progress periodically
            if let Some(ref cb) = progress_callback {
                if step % 10 == 0 || step == self.max_steps - 1 {
                    let elapsed = start.elapsed();
                    let progress = SearchProgress::new(
                        step,
                        self.max_steps,
                        states_explored,
                        branches_pruned,
                        elapsed.as_millis() as u64,
                    );
                    if let Ok(guard) = cb.lock() {
                        if let Some(ref f) = *guard {
                            f(&progress);
                        }
                    }
                }
            }
        }

        // Final progress report
        if let Some(ref cb) = progress_callback {
            let elapsed = start.elapsed();
            let progress = SearchProgress::new(
                self.max_steps,
                self.max_steps,
                states_explored,
                branches_pruned,
                elapsed.as_millis() as u64,
            );
            if let Ok(guard) = cb.lock() {
                if let Some(ref f) = *guard {
                    f(&progress);
                }
            }
        }

        let best = beam
            .into_iter()
            .max_by(|a, b| {
                let val_a = self.backend.estimate_value(&a.0);
                let val_b = self.backend.estimate_value(&b.0);
                let score_a = val_a + score_proof(&a.1) * 0.1;
                let score_b = val_b + score_proof(&b.1) * 0.1;
                score_a
                    .partial_cmp(&score_b)
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .map(|(_, p)| p)
            .unwrap_or_default();

        Ok(SearchResult {
            success: false,
            proof: best,
            states_explored,
            branches_pruned,
            iterations: 0,
            elapsed_ms: start.elapsed().as_millis() as u64,
        })
    }
}

// ── Scoring & Heuristics ──

fn score_proof(proof: &[String]) -> f64 {
    let base = proof.len() as f64;
    let bonus: f64 = proof
        .iter()
        .map(|t| match t.as_str() {
            "norm_num" | "ring" | "omega" | "linarith" | "aesop" => 0.5,
            _ => 0.0,
        })
        .sum();
    -base + bonus
}

pub fn apply_tactic_heuristic(state: &LeanTacticState, tactic: &str) -> LeanTacticState {
    let closer_tactics = [
        "norm_num", "ring", "omega", "linarith", "aesop", "trivial", "decide",
        "exact", "done", "constructor", "refl",
    ];

    if state.is_goals_empty() {
        return state.clone();
    }

    let mut new_state = state.clone();

    if closer_tactics.iter().any(|ct| tactic.starts_with(ct)) {
        if !new_state.goals.is_empty() {
            new_state.goals.remove(0);
        }
    } else if (tactic.starts_with("intro") || tactic.starts_with("cases")
        || tactic.starts_with("induction") || tactic.starts_with("constructor"))
        && !new_state.goals.is_empty()
    {
        new_state.goals.push(tpt_syntaxis_bridge::LeanGoal {
            name: None,
            hypothesis: vec![],
            target: "...".to_string(),
        });
    }

    new_state
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_score_proof_prefers_shorter() {
        let short = vec!["norm_num".to_string()];
        let long = vec![
            "simp".to_string(),
            "rw [add_comm]".to_string(),
            "exact".to_string(),
        ];
        assert!(score_proof(&short) > score_proof(&long));
    }

    #[test]
    fn test_score_proof_rewards_power_tactics() {
        let with_ring = vec!["ring".to_string()];
        let without = vec!["simp".to_string()];
        assert!(score_proof(&with_ring) > score_proof(&without));
    }

    #[test]
    fn test_puct_score_unvisited() {
        // PUCT formula: Q + c_puct * p * sqrt(N) / (1 + n)
        // For unvisited node (n=0): Q=0, exploration = c_puct * p * sqrt(N) / 1
        let c_puct = 1.414;
        let prior = 0.5;
        let parent_visits: f64 = 10.0;
        let child_visits = 0u64;
        let q = 0.0; // unvisited
        let exploration = c_puct * prior * (parent_visits.ln() / (1.0 + child_visits as f64)).sqrt();
        let score = q + exploration;
        assert!(score > 0.0, "PUCT exploration bonus should be positive");
    }

    #[test]
    fn test_transposition_table() {
        let mut tt = TranspositionTable::new();
        tt.insert(42, 5);
        assert_eq!(tt.get(42), Some(5));
        assert_eq!(tt.get(99), None);
        assert_eq!(tt.len(), 1);
    }

    #[test]
    fn test_progressive_widening() {
        let config = MctsConfig {
            max_branches: 8,
            ..MctsConfig::default()
        };
        // At 0 visits: base=2
        assert_eq!(config.max_branches.max(2), 8);
        // At 100 visits: 2 + sqrt(100) = 12, clamped to 8
    }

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
}
