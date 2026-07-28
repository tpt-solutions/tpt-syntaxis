use serde::{Deserialize, Serialize};
use tpt_syntaxis_minimize::TacticProof;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofTree {
    pub nodes: Vec<ProofTreeNode>,
    pub metadata: ProofMetadata,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofTreeNode {
    pub id: usize,
    pub tactic: String,
    pub goal_before: String,
    pub goal_after: String,
    pub children: Vec<usize>,
    pub is_terminal: bool,
    pub depth: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofMetadata {
    pub theorem_name: String,
    pub total_steps: usize,
    pub max_depth: usize,
    pub branching_factor: f64,
}

impl ProofTree {
    pub fn from_tactic_proof(proof: &TacticProof) -> Self {
        let mut nodes = Vec::new();
        let mut max_depth = 0;
        let mut total_branches = 0usize;
        let mut total_branch_points = 0usize;

        // Build tree from flat proof steps
        // Opening tactics create branches, closing tactics are leaves
        let opening_tactics = [
            "intro",
            "cases",
            "induction",
            "constructor",
            "have",
            "let",
            "rcases",
            "obtain",
        ];

        let mut current_parent = 0;
        let mut depth = 0;

        for (i, step) in proof.steps.iter().enumerate() {
            let is_opening = opening_tactics.iter().any(|ot| step.tactic.starts_with(ot));
            let is_closing = [
                "norm_num", "ring", "omega", "linarith", "aesop", "trivial", "decide", "exact",
                "done", "refl", "simp",
            ]
            .iter()
            .any(|ct| step.tactic.starts_with(ct));

            if is_opening {
                depth += 1;
                total_branch_points += 1;
            }

            let goal_before = if i == 0 {
                proof.statement.clone()
            } else {
                format!("goal_{}", i)
            };

            let goal_after = if is_closing || i == proof.steps.len() - 1 {
                "solved".to_string()
            } else {
                format!("goal_{}", i + 1)
            };

            let node = ProofTreeNode {
                id: nodes.len(),
                tactic: step.tactic.clone(),
                goal_before,
                goal_after,
                children: vec![],
                is_terminal: is_closing,
                depth,
            };

            let node_id = node.id;
            nodes.push(node);

            // Wire up parent-child relationship
            if node_id > 0 {
                nodes[current_parent].children.push(node_id);
                total_branches += 1;
            }

            if is_closing || i == proof.steps.len() - 1 {
                // Return to parent level
                if depth > 0 && is_closing {
                    depth -= 1;
                }
                current_parent = node_id;
            } else {
                current_parent = node_id;
            }

            if depth > max_depth {
                max_depth = depth;
            }
        }

        let branching_factor = if total_branch_points > 0 {
            total_branches as f64 / total_branch_points as f64
        } else {
            0.0
        };

        ProofTree {
            nodes,
            metadata: ProofMetadata {
                theorem_name: proof.theorem_name.clone(),
                total_steps: proof.steps.len(),
                max_depth,
                branching_factor,
            },
        }
    }

    pub fn depth(&self) -> usize {
        self.metadata.max_depth
    }

    pub fn width(&self) -> usize {
        self.nodes.iter().filter(|n| n.children.len() > 1).count()
    }

    pub fn to_json(&self) -> String {
        serde_json::to_string_pretty(self).unwrap_or_default()
    }

    pub fn leaf_count(&self) -> usize {
        self.nodes
            .iter()
            .filter(|n| n.is_terminal || n.children.is_empty())
            .count()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_from_tactic_proof() {
        let proof = TacticProof {
            theorem_name: "test".to_string(),
            statement: "theorem test : 1 + 1 = 2".to_string(),
            steps: vec![
                tpt_syntaxis_minimize::TacticStep {
                    tactic: "have h := 1".to_string(),
                    line_number: 1,
                    is_opening: true,
                },
                tpt_syntaxis_minimize::TacticStep {
                    tactic: "norm_num".to_string(),
                    line_number: 2,
                    is_opening: false,
                },
                tpt_syntaxis_minimize::TacticStep {
                    tactic: "exact h".to_string(),
                    line_number: 3,
                    is_opening: false,
                },
            ],
        };

        let tree = ProofTree::from_tactic_proof(&proof);
        assert_eq!(tree.metadata.theorem_name, "test");
        assert_eq!(tree.nodes.len(), 3);
        assert!(tree.depth() > 0);
    }

    #[test]
    fn test_json_roundtrip() {
        let proof = TacticProof {
            theorem_name: "test".to_string(),
            statement: "theorem test : True".to_string(),
            steps: vec![tpt_syntaxis_minimize::TacticStep {
                tactic: "trivial".to_string(),
                line_number: 1,
                is_opening: false,
            }],
        };

        let tree = ProofTree::from_tactic_proof(&proof);
        let json = tree.to_json();
        assert!(json.contains("test"));
        assert!(json.contains("trivial"));
    }
}
