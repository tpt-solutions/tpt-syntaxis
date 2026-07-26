use tpt_syntaxis_audit::{
    AxiomChecker, SignificanceClassifier, Auditor, Significance, AuditParams,
};

#[test]
fn test_full_audit_pipeline() {
    let auditor = Auditor::new();

    // Test a safe, verified proof
    let result = auditor.audit(AuditParams {
        theorem_name: "add_comm",
        statement: "theorem add_comm (a b : Nat) : a + b = b + a",
        proof_text: "simp [Nat.add_comm]",
        axioms: &["Nat.add_comm".to_string()],
        proof_steps: 1,
        is_sorry_resolution: false,
        is_kernel_verified: true,
    });

    assert!(result.passed);
    assert_eq!(result.audit.significance, Significance::Trivial);
    assert!(result.audit.definitions_are_standard);
}

#[test]
fn test_audit_rejects_unsafe() {
    let auditor = Auditor::new();
    let result = auditor.audit(AuditParams {
        theorem_name: "bad_theorem",
        statement: "theorem bad : True",
        proof_text: "sorry",
        axioms: &["sorry".to_string()],
        proof_steps: 1,
        is_sorry_resolution: false,
        is_kernel_verified: true,
    });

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
