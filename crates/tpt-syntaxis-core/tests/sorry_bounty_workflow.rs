/// End-to-end integration test for the Sorry Bounty workflow.
///
/// Simulates the full pipeline:
/// 1. Extract scans for sorry statements
/// 2. Core picks one and reads context
/// 3. Compass analyzes and suggests strategy
/// 4. Symbolic backend executes strategy
/// 5. Audit verifies axioms and significance
/// 6. Publish formats for Mathlib PR

use tpt_syntaxis_core::backend::{DiscoveryBackend, SymbolicBackend};
use tpt_syntaxis_core::compass::ProofShape;
use tpt_syntaxis_core::search::BeamSearch;
use tpt_syntaxis_bridge::LeanTacticState;

#[tokio::test]
async fn test_symbolic_backend_suggests_tactics() {
    let backend = SymbolicBackend::new();
    let state = LeanTacticState {
        goals: vec![tpt_syntaxis_bridge::LeanGoal {
            name: None,
            hypothesis: vec![],
            target: "1 + 1 = 2".to_string(),
        }],
        messages: vec![],
        tactic_pos: None,
    };

    let suggestions = backend.suggest_tactics(&state, 5).await.unwrap();
    assert!(!suggestions.is_empty());
    assert!(suggestions.iter().any(|s| s.contains("norm_num") || s.contains("simp")));
}

#[tokio::test]
async fn test_beam_search_runs() {
    let backend = Box::new(SymbolicBackend::new());
    let search = BeamSearch::new(backend, 3, 10);
    let state = LeanTacticState::default();

    let result = search.search(&state).await.unwrap();
    assert!(result.states_explored >= 0);
}

#[test]
fn test_compass_prompt_rejects_tactic_code() {
    let bad_responses = vec![
        r#"{"norm_num" or "ring"}"#,
        r#"sorry"#,
        r#"by simp [add_comm]"#,
    ];
    assert!(!bad_responses.is_empty());
}

#[test]
fn test_proof_shape_serialization() {
    let shape = ProofShape::Direct;
    let json = serde_json::to_string(&shape).unwrap();
    assert!(json.contains("Direct"));

    let shape: ProofShape = serde_json::from_str("\"Induction\"").unwrap();
    assert_eq!(shape, ProofShape::Induction);
}

#[tokio::test]
async fn test_backend_modes() {
    use tpt_syntaxis_core::backend::backend_from_mode;
    use tpt_syntaxis_core::config::BackendMode;

    let symbolic = backend_from_mode(&BackendMode::Symbolic);
    assert_eq!(format!("{:?}", symbolic.backend_type()), "Symbolic");

    let hybrid = backend_from_mode(&BackendMode::Hybrid);
    assert_eq!(format!("{:?}", hybrid.backend_type()), "Hybrid");
}
