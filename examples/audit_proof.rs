/// Example: Audit a proof for axiom safety and significance.
///
/// Usage: cargo run --example audit_proof
use tpt_syntaxis_audit::{AuditParams, Auditor, Significance};

fn main() {
    let auditor = Auditor::new();

    // Test 1: Safe proof
    println!("=== Audit 1: Safe Proof ===");
    let result = auditor.audit(AuditParams {
        theorem_name: "add_zero",
        statement: "theorem add_zero (a : Nat) : a + 0 = a",
        proof_text: "simp [Nat.add_zero]",
        axioms: &["Nat.add_zero".to_string()],
        proof_steps: 1,
        is_sorry_resolution: false,
        is_kernel_verified: true,
    });
    println!("  Passed: {}", result.passed);
    println!("  Significance: {}", result.audit.significance);
    println!("  Axioms: {:?}", result.audit.axiom_report.axioms_used);
    println!("  Warnings: {:?}", result.audit.axiom_report.warnings);
    println!();

    // Test 2: Unsafe proof (uses sorry)
    println!("=== Audit 2: Unsafe Proof ===");
    let result = auditor.audit(AuditParams {
        theorem_name: "bad_theorem",
        statement: "theorem bad : True",
        proof_text: "sorry",
        axioms: &["sorry".to_string()],
        proof_steps: 1,
        is_sorry_resolution: false,
        is_kernel_verified: true,
    });
    println!("  Passed: {}", result.passed);
    println!("  Issues: {:?}", result.issues);
    println!();

    // Test 3: Open problem resolution
    println!("=== Audit 3: Open Problem ===");
    let result = auditor.audit(AuditParams {
        theorem_name: "resolved_sorry",
        statement: "theorem lattice_comm (a b : Prop) : a ⊔ b = b ⊔ a",
        proof_text: "simp [sup_comm]",
        axioms: &["Nat.sup_comm".to_string()],
        proof_steps: 1,
        is_sorry_resolution: true,
        is_kernel_verified: true,
    });
    println!("  Passed: {}", result.passed);
    println!("  Significance: {}", result.audit.significance);
    assert_eq!(result.audit.significance, Significance::OpenProblem);
    println!("  (Correctly classified as Open Problem!)");
}
