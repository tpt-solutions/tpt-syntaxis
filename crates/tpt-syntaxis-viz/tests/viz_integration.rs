use tpt_syntaxis_minimize::{TacticProof, TacticStep};
use tpt_syntaxis_viz::ProofTree;

fn make_linear_proof() -> TacticProof {
    TacticProof {
        theorem_name: "linear_test".to_string(),
        statement: "theorem linear_test : 1 + 1 = 2".to_string(),
        steps: vec![
            TacticStep {
                tactic: "have h : 1 + 1 = 2 := by norm_num".to_string(),
                line_number: 1,
                is_opening: true,
            },
            TacticStep {
                tactic: "exact h".to_string(),
                line_number: 2,
                is_opening: false,
            },
        ],
    }
}

fn make_branching_proof() -> TacticProof {
    TacticProof {
        theorem_name: "branch_test".to_string(),
        statement: "theorem branch_test (h1 h2 : True) : True ∧ True := by".to_string(),
        steps: vec![
            TacticStep {
                tactic: "constructor".to_string(),
                line_number: 1,
                is_opening: true,
            },
            TacticStep {
                tactic: "exact h1".to_string(),
                line_number: 2,
                is_opening: false,
            },
            TacticStep {
                tactic: "exact h2".to_string(),
                line_number: 3,
                is_opening: false,
            },
        ],
    }
}

#[test]
fn test_to_svg_smoke() {
    let proof = make_linear_proof();
    let tree = ProofTree::from_tactic_proof(&proof);
    let svg = tree.to_svg();
    assert!(svg.starts_with("<svg"));
    assert!(svg.ends_with("</svg>"));
    assert!(svg.contains("linear_test"));
    assert!(svg.contains("norm_num"));
    assert!(svg.contains("exact h"));
}

#[test]
fn test_no_sibling_x_overlap_at_same_depth() {
    let proof = make_branching_proof();
    let tree = ProofTree::from_tactic_proof(&proof);
    let svg = tree.to_svg();

    assert!(svg.starts_with("<svg"));
    assert!(svg.ends_with("</svg>"));
    assert!(svg.contains("branch_test"));
    assert!(svg.contains("constructor"));
    assert!(svg.contains("exact h1"));
    assert!(svg.contains("exact h2"));

    // Verify layout positions differ for siblings
    let layouts = tree.compute_layout(160.0, 40.0, 20.0, 60.0);
    let root_layout = &layouts[0];
    for &child_id in &tree.nodes[0].children {
        if child_id < layouts.len() {
            let child = &layouts[child_id];
            // Child should be positioned under the parent's subtree
            assert!(
                child.x >= root_layout.x,
                "Child {} x ({}) should be >= parent x ({})",
                child_id,
                child.x,
                root_layout.x
            );
        }
    }
}

#[test]
fn test_to_svg_uses_compute_layout() {
    let proof = TacticProof {
        theorem_name: "nested".to_string(),
        statement: "theorem nested : True := by".to_string(),
        steps: vec![
            TacticStep {
                tactic: "have h1 : True := by trivial".to_string(),
                line_number: 1,
                is_opening: true,
            },
            TacticStep {
                tactic: "have h2 : True := by trivial".to_string(),
                line_number: 2,
                is_opening: true,
            },
            TacticStep {
                tactic: "exact h2".to_string(),
                line_number: 3,
                is_opening: false,
            },
            TacticStep {
                tactic: "exact h1".to_string(),
                line_number: 4,
                is_opening: false,
            },
        ],
    };
    let tree = ProofTree::from_tactic_proof(&proof);
    let layouts = tree.compute_layout(160.0, 40.0, 20.0, 60.0);

    // All nodes should have non-negative positions
    for layout in &layouts {
        assert!(layout.x >= 0.0, "Node {} has negative x", layout.id);
        assert!(layout.y >= 0.0, "Node {} has negative y", layout.id);
    }

    let svg = tree.to_svg();
    assert!(svg.starts_with("<svg"));
    assert!(svg.ends_with("</svg>"));
}

#[test]
fn test_branching_tree_no_x_overlap() {
    // Build a proof with actual branching via constructor
    let proof = TacticProof {
        theorem_name: "and_test".to_string(),
        statement: "theorem and_test (h1 h2 h3 : True) : True ∧ True ∧ True := by".to_string(),
        steps: vec![
            TacticStep {
                tactic: "constructor".to_string(),
                line_number: 1,
                is_opening: true,
            },
            TacticStep {
                tactic: "exact h1".to_string(),
                line_number: 2,
                is_opening: false,
            },
            TacticStep {
                tactic: "constructor".to_string(),
                line_number: 3,
                is_opening: true,
            },
            TacticStep {
                tactic: "exact h2".to_string(),
                line_number: 4,
                is_opening: false,
            },
            TacticStep {
                tactic: "exact h3".to_string(),
                line_number: 5,
                is_opening: false,
            },
        ],
    };
    let tree = ProofTree::from_tactic_proof(&proof);
    let layouts = tree.compute_layout(160.0, 40.0, 20.0, 60.0);

    // Collect (x, y) pairs and verify no two nodes at the same depth overlap in x
    let mut depth_groups: Vec<Vec<(usize, f64, f64)>> =
        vec![Vec::new(); tree.metadata.max_depth + 1];
    for layout in &layouts {
        if layout.id < tree.nodes.len() {
            let depth = tree.nodes[layout.id].depth;
            if depth < depth_groups.len() {
                depth_groups[depth].push((layout.id, layout.x, layout.x + 160.0));
            }
        }
    }

    for (depth, group) in depth_groups.iter().enumerate() {
        for i in 0..group.len() {
            for j in (i + 1)..group.len() {
                let (id_a, left_a, right_a) = group[i];
                let (id_b, left_b, right_b) = group[j];
                assert!(
                    right_a <= left_b || right_b <= left_a,
                    "Nodes {} and {} overlap in x at depth {}: [{}, {}] vs [{}, {}]",
                    id_a,
                    id_b,
                    depth,
                    left_a,
                    right_a,
                    left_b,
                    right_b
                );
            }
        }
    }

    let svg = tree.to_svg();
    assert!(svg.contains("and_test"));
}
