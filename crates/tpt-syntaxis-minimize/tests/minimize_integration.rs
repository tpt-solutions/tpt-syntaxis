use tpt_syntaxis_minimize::{TacticProof, Minimizer};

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
