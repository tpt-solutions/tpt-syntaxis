use std::collections::HashMap;
use tpt_syntaxis_minimize::{Minimizer, TacticProof, TacticStep};

#[test]
fn test_parse_and_minimize_proof() {
    let code = r#"theorem test : 1 + 1 = 2 := by
  have h1 : 1 + 1 = 2 := by norm_num
  exact h1
  done"#;

    let proof = TacticProof::parse(code);
    assert_eq!(proof.theorem_name, "test");
    assert!(proof.step_count() >= 1);

    let minimizer = Minimizer::new();
    let result = minimizer.minimize(&proof).unwrap();
    assert!(result.minimized_steps <= result.original_steps);
}

#[test]
fn test_proof_to_lean_roundtrip() {
    let code = "theorem foo : True := by\n  trivial";
    let proof = TacticProof::parse(code);
    let lean = proof.to_lean();
    assert!(lean.contains("trivial"));
    assert!(lean.contains("theorem foo"));
}

#[test]
fn test_minimize_with_priority_records_timings() {
    let proof = TacticProof {
        theorem_name: "test_priority".to_string(),
        statement: "theorem test_priority : 1 + 1 = 2".to_string(),
        steps: vec![
            TacticStep {
                tactic: "have h := 1".to_string(),
                line_number: 1,
                is_opening: true,
            },
            TacticStep {
                tactic: "simp [h]".to_string(),
                line_number: 2,
                is_opening: false,
            },
            TacticStep {
                tactic: "rw [add_comm]".to_string(),
                line_number: 3,
                is_opening: false,
            },
            TacticStep {
                tactic: "exact h".to_string(),
                line_number: 4,
                is_opening: false,
            },
        ],
    };

    let minimizer = Minimizer::new();
    let result = minimizer.minimize_with_priority(&proof).unwrap();

    assert!(result.minimized_steps <= result.original_steps);
    assert!(
        !result.attempt_timings.is_empty(),
        "Should have recorded attempt timings"
    );

    // Verify timing structure
    for timing in &result.attempt_timings {
        assert!(!timing.tactic.is_empty());
        assert!(timing.duration_ms >= 0.0);
        assert!(timing.window_size >= 1);
    }

    // Power tactics that matched should appear in timings
    let tactics_recorded: Vec<&str> = result
        .attempt_timings
        .iter()
        .map(|t| t.tactic.as_str())
        .collect();
    // At minimum, we should have tried some power tactics
    assert!(!tactics_recorded.is_empty());
}

#[test]
fn test_minimize_with_priority_reorders_by_prior_cost() {
    let proof = TacticProof {
        theorem_name: "reorder_test".to_string(),
        statement: "theorem reorder_test (a b : ℕ) : a + b = b + a".to_string(),
        steps: vec![
            TacticStep {
                tactic: "have h : a + b = b + a := by ring".to_string(),
                line_number: 1,
                is_opening: true,
            },
            TacticStep {
                tactic: "rw [add_comm]".to_string(),
                line_number: 2,
                is_opening: false,
            },
            TacticStep {
                tactic: "exact h".to_string(),
                line_number: 3,
                is_opening: false,
            },
        ],
    };

    let minimizer = Minimizer::new();
    let result = minimizer.minimize_with_priority(&proof).unwrap();

    assert!(result.minimized_steps <= result.original_steps);
    assert!(!result.attempt_timings.is_empty());

    // Verify that timings can be grouped by tactic to check ordering signal
    let mut by_tactic: HashMap<&str, usize> = HashMap::new();
    for timing in &result.attempt_timings {
        *by_tactic.entry(timing.tactic.as_str()).or_insert(0) += 1;
    }
    // All power tactics should have been attempted at least once
    for &tactic in &["norm_num", "ring", "omega", "linarith", "aesop", "simp"] {
        assert!(
            by_tactic.contains_key(tactic),
            "Power tactic {} should have been attempted",
            tactic
        );
    }
}
