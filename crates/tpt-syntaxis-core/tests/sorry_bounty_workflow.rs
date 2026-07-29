use tpt_syntaxis_bridge::LeanTacticState;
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
use tpt_syntaxis_core::search::TrialSearch;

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
    assert!(suggestions
        .iter()
        .any(|s| s.contains("norm_num") || s.contains("simp")));
}

/// `TrialSearch` shells out to the real `lake env lean` toolchain per
/// candidate — unlike the old fake-simulation `BeamSearch` this replaces,
/// there's no in-memory-only path to exercise. Run manually with:
///   cargo test -p tpt-syntaxis-core -- --ignored test_trial_search_runs
#[tokio::test]
#[ignore = "requires lake/lean binary on PATH"]
async fn test_trial_search_runs() {
    let backend = Box::new(SymbolicBackend::new());
    let search = TrialSearch::new(backend, 3);
    let state = LeanTacticState {
        goals: vec![tpt_syntaxis_bridge::LeanGoal {
            name: None,
            hypothesis: vec![],
            target: "1 + 1 = 2".to_string(),
        }],
        messages: vec![],
        tactic_pos: None,
    };
    let workspace_root = std::env::current_dir().unwrap();

    let result = search
        .search_with_progress(&state, "1 + 1 = 2", &workspace_root, &[], None)
        .await
        .unwrap();
    assert!(
        result.success,
        "1 + 1 = 2 should kernel-verify via norm_num"
    );
}

#[test]
fn test_compass_prompt_rejects_tactic_code() {
    let bad_responses = [
        r#"{"norm_num" or "ring"}"#,
        r#"sorry"#,
        r#"by simp [add_comm]"#,
    ];
    for response in bad_responses {
        assert!(serde_json::from_str::<tpt_syntaxis_core::CompassAdvice>(response).is_err());
    }
}

#[test]
fn test_proof_shape_serialization() {
    let shape = ProofShape::Direct;
    let json = serde_json::to_string(&shape).unwrap();
    assert!(json.contains("Direct"));

    let shape: ProofShape = serde_json::from_str("\"Induction\"").unwrap();
    assert_eq!(shape, ProofShape::Induction);
}

/// End-to-end Lean kernel verification: replaces a `sorry` with a valid proof
/// and confirms the sorry diagnostic disappears.
///
/// Requires a working `lean` binary on PATH. Run manually with:
///   cargo test -p tpt-syntaxis-core -- --ignored test_lean_kernel_verifies_sorry_gone
#[tokio::test]
#[ignore = "requires lean binary on PATH"]
async fn test_lean_kernel_verifies_sorry_gone() {
    use std::time::Duration;
    use tpt_syntaxis_bridge::LeanServer;

    // Write a Lean file containing a sorry into a temp location.
    let tmp_dir = std::env::temp_dir().join("tpt_syntaxis_sorry_test");
    tokio::fs::create_dir_all(&tmp_dir)
        .await
        .expect("create tmp dir");
    let file_path = tmp_dir.join("sorry_test.lean");
    let uri = format!("file://{}", file_path.display());

    let sorry_content = "theorem simple_add (a b : Nat) : a + b = b + a := by\n  sorry\n";
    tokio::fs::write(&file_path, sorry_content)
        .await
        .expect("write lean file");

    let mut server = LeanServer::spawn(None).await.expect("spawn lean server");
    server.initialize().await.expect("lean initialize");
    server
        .open_file(&file_path)
        .await
        .expect("open file with sorry");

    // Wait for Lean to emit a diagnostic containing "sorry".
    let deadline = tokio::time::Instant::now() + Duration::from_secs(60);
    let mut saw_sorry = false;
    while tokio::time::Instant::now() < deadline && !saw_sorry {
        match tokio::time::timeout(Duration::from_millis(500), server.recv_notification()).await {
            Ok(Some(notif)) if notif.method == "textDocument/publishDiagnostics" => {
                let has_sorry = notif
                    .params
                    .as_ref()
                    .and_then(|p| p.get("diagnostics"))
                    .and_then(|d| d.as_array())
                    .map(|diags| {
                        diags.iter().any(|d| {
                            d.get("message")
                                .and_then(|m| m.as_str())
                                .unwrap_or("")
                                .contains("sorry")
                        })
                    })
                    .unwrap_or(false);
                if has_sorry {
                    saw_sorry = true;
                }
            }
            _ => {}
        }
    }
    assert!(
        saw_sorry,
        "Lean should report a sorry diagnostic for the initial file"
    );

    // Replace sorry with a valid proof.
    let proof_content =
        "theorem simple_add (a b : Nat) : a + b = b + a := by\n  exact Nat.add_comm a b\n";
    server
        .change_file(&uri, 2, proof_content)
        .await
        .expect("update file with proof");

    // Wait until Lean re-checks and the sorry diagnostic is absent.
    let deadline = tokio::time::Instant::now() + Duration::from_secs(60);
    let mut sorry_gone = false;
    while tokio::time::Instant::now() < deadline && !sorry_gone {
        match tokio::time::timeout(Duration::from_millis(500), server.recv_notification()).await {
            Ok(Some(notif)) if notif.method == "textDocument/publishDiagnostics" => {
                let has_sorry = notif
                    .params
                    .as_ref()
                    .and_then(|p| p.get("diagnostics"))
                    .and_then(|d| d.as_array())
                    .map(|diags| {
                        diags.iter().any(|d| {
                            d.get("message")
                                .and_then(|m| m.as_str())
                                .unwrap_or("")
                                .contains("sorry")
                        })
                    })
                    .unwrap_or(false);
                if !has_sorry {
                    sorry_gone = true;
                }
            }
            _ => {}
        }
    }
    assert!(
        sorry_gone,
        "sorry diagnostic should be absent after valid proof replaces it"
    );

    server.shutdown().await.expect("shutdown lean server");
    let _ = tokio::fs::remove_file(&file_path).await;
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
