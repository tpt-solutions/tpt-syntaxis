use tpt_syntaxis_audit::{
    AxiomChecker, SignificanceClassifier, Auditor, Significance,
};

#[test]
fn test_full_audit_pipeline() {
    let auditor = Auditor::new();

    // Test a safe, verified proof
    let result = auditor.audit(
        "add_comm",
        "theorem add_comm (a b : Nat) : a + b = b + a",
        "simp [Nat.add_comm]",
        &["Nat.add_comm".to_string()],
        1,
        false,
        true,
    );

    assert!(result.passed);
    assert_eq!(result.audit.significance, Significance::Trivial);
    assert!(result.audit.definitions_are_standard);
}

#[test]
fn test_audit_rejects_unsafe() {
    let auditor = Auditor::new();
    let result = auditor.audit(
        "bad_theorem",
        "theorem bad : True",
        "sorry",
        &["sorry".to_string()],
        1,
        false,
        true,
    );

    assert!(!result.passed);
    assert!(result.issues.iter().any(|i| i.contains("dangerous")));
}

#[test]
fn test_significance_open_problem() {
    let classifier = SignificanceClassifier::new();
    let sig = classifier.classify(20, true, true, false);
    assert_eq!(sig, Significance::OpenProblem);
}

#[test]
fn test_axiom_checker_comprehensive() {
    let checker = AxiomChecker::new();

    // All safe
    assert!(checker.is_safe(&[
        "Nat.add_comm".to_string(),
        "Nat.mul_assoc".to_string(),
    ]));

    // Has sorry
    assert!(!checker.is_safe(&["sorry".to_string()]));

    // Has propext
    assert!(!checker.is_safe(&["propext".to_string()]));

    // Has Quot.sound
    assert!(!checker.is_safe(&["Quot.sound".to_string()]));
}
