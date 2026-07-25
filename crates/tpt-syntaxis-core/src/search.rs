use std::collections::HashMap;

use rand::Rng;
use serde::{Deserialize, Serialize};
use tpt_syntaxis_bridge::LeanTacticState;

use crate::backend::DiscoveryBackend;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SearchResult {
    pub success: bool,
    pub proof: Vec<String>,
    pub states_explored: usize,
    pub branches_pruned: usize,
}

#[derive(Debug, Clone)]
pub struct SearchNode {
    pub state: LeanTacticState,
    pub parent: Option<usize>,
    pub action: Option<String>,
    pub visits: u64,
    pub value: f64,
    pub children: Vec<usize>,
}

pub struct MctsSearch {
    backend: Box<dyn DiscoveryBackend>,
    max_iterations: usize,
    exploration_weight: f64,
}

impl MctsSearch {
    pub fn new(backend: Box<dyn DiscoveryBackend>, max_iterations: usize) -> Self {
        Self {
            backend,
            max_iterations,
            exploration_weight: 1.414, // sqrt(2)
        }
    }

    pub async fn search(&self, initial_state: &LeanTacticState) -> anyhow::Result<SearchResult> {
        let mut tree: Vec<SearchNode> = vec![SearchNode {
            state: initial_state.clone(),
            parent: None,
            action: None,
            visits: 0,
            value: 0.0,
            children: vec![],
        }];

        let mut states_explored = 0;
        let mut branches_pruned = 0;

        for _ in 0..self.max_iterations {
            // Selection: traverse tree using UCB1
            let mut node_idx = 0;
            loop {
                let node = &tree[node_idx];
                if node.children.is_empty() {
                    break;
                }
                node_idx = self.select_child(&tree, node_idx);
            }

            // Expansion: add new child nodes
            let current_state = tree[node_idx].state.clone();
            if !current_state.is_goals_empty() && tree[node_idx].visits > 0 {
                let suggestions = self
                    .backend
                    .suggest_tactics(&current_state, self.backend_max_branches())
                    .await?;

                if !suggestions.is_empty() {
                    let new_idx = tree.len();
                    for tactic in suggestions {
                        tree.push(SearchNode {
                            state: current_state.clone(), // Simplified; real impl would apply tactic
                            parent: Some(node_idx),
                            action: Some(tactic),
                            visits: 0,
                            value: 0.0,
                            children: vec![],
                        });
                        tree[node_idx].children.push(tree.len() - 1);
                    }
                    states_explored += 1;
                } else {
                    branches_pruned += 1;
                }
            }

            // Simulation: evaluate the node
            let node = &tree[node_idx];
            let reward = if node.state.is_goals_empty() {
                1.0
            } else {
                0.0
            };

            // Backpropagation: update ancestors
            self.backpropagate(&mut tree, node_idx, reward);
        }

        // Find the best proof path
        let best_path = self.extract_best_path(&tree);

        Ok(SearchResult {
            success: !best_path.is_empty()
                && tree
                    .iter()
                    .any(|n| n.state.is_goals_empty() && n.visits > 0),
            proof: best_path,
            states_explored,
            branches_pruned,
        })
    }

    fn select_child(&self, tree: &[SearchNode], node_idx: usize) -> usize {
        let node = &tree[node_idx];
        let total_visits = node.visits as f64;

        node.children
            .iter()
            .copied()
            .max_by(|&a, &b| {
                let ucb_a = self.ucb1(tree, a, total_visits);
                let ucb_b = self.ucb1(tree, b, total_visits);
                ucb_a.partial_cmp(&ucb_b).unwrap_or(std::cmp::Ordering::Equal)
            })
            .unwrap_or(node_idx)
    }

    fn ucb1(&self, tree: &[SearchNode], node_idx: usize, total_visits: f64) -> f64 {
        let node = &tree[node_idx];
        if node.visits == 0 {
            return f64::INFINITY;
        }

        let exploit = node.value / node.visits as f64;
        let explore =
            self.exploration_weight * (total_visits.ln() / node.visits as f64).sqrt();
        exploit + explore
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

    fn extract_best_path(&self, tree: &[SearchNode]) -> Vec<String> {
        // Find leaf with highest value/visits ratio
        let best_idx = tree
            .iter()
            .enumerate()
            .filter(|(_, n)| n.visits > 0)
            .max_by(|a, b| {
                let ratio_a = a.1.value / a.1.visits as f64;
                let ratio_b = b.1.value / b.1.visits as f64;
                ratio_a
                    .partial_cmp(&ratio_b)
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .map(|(i, _)| i)
            .unwrap_or(0);

        let mut path = Vec::new();
        let mut idx = best_idx;
        while let Some(parent) = tree[idx].parent {
            if let Some(ref action) = tree[idx].action {
                path.push(action.clone());
            }
            idx = parent;
        }
        path.reverse();
        path
    }

    fn backend_max_branches(&self) -> usize {
        4
    }
}

// ── Beam Search ──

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
                    });
                }

                let suggestions = self
                    .backend
                    .suggest_tactics(state, self.beam_width)
                    .await?;

                for tactic in suggestions {
                    let mut new_proof = proof.clone();
                    new_proof.push(tactic);
                    candidates.push((state.clone(), new_proof)); // Simplified state transition
                    states_explored += 1;
                }
            }

            if candidates.is_empty() {
                branches_pruned += 1;
                break;
            }

            // Keep top beam_width candidates (simplified scoring)
            candidates.sort_by(|a, b| {
                let score_a = score_proof(&a.1);
                let score_b = score_proof(&b.1);
                score_b
                    .partial_cmp(&score_a)
                    .unwrap_or(std::cmp::Ordering::Equal)
            });
            candidates.truncate(self.beam_width);

            beam = candidates;
            branches_pruned += beam.len().saturating_sub(self.beam_width);
        }

        // Return best proof found
        let best = beam
            .into_iter()
            .max_by(|a, b| {
                score_proof(&a.1)
                    .partial_cmp(&score_proof(&b.1))
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .map(|(_, p)| p)
            .unwrap_or_default();

        Ok(SearchResult {
            success: false,
            proof: best,
            states_explored,
            branches_pruned,
        })
    }
}

fn score_proof(proof: &[String]) -> f64 {
    // Shorter proofs are better; power tactics get bonus
    let base = proof.len() as f64;
    let bonus: f64 = proof
        .iter()
        .map(|t| match t.as_str() {
            "norm_num" | "ring" | "omega" | "linarith" | "aesop" => 0.5,
            _ => 0.0,
        })
        .sum();
    -base + bonus // Negative because shorter is better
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
}
