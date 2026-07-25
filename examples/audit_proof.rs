/// Example: Audit a proof for axiom safety and significance.
///
/// Usage: cargo run --example audit_proof
use tpt_syntaxis_audit::{Auditor, Significance};

fn main() {
    let auditor = Auditor::new();

    // Test 1: Safe proof
    println!("=== Audit 1: Safe Proof ===");
    let result = auditor.audit(
        "add_zero",
        "theorem add_zero (a : Nat) : a + 0 = a",
        "simp [Nat.add_zero]",
        &["Nat.add_zero".to_string()],
        1,
        false,
        true,
    );
    println!("  Passed: {}", result.passed);
    println!("  Significance: {}", result.audit.significance);
    println!("  Axioms: {:?}", result.audit.axiom_report.axioms_used);
    println!("  Warnings: {:?}", result.audit.axiom_report.warnings);
    println!();

    // Test 2: Unsafe proof (uses sorry)
    println!("=== Audit 2: Unsafe Proof ===");
    let result = auditor.audit(
        "bad_theorem",
        "theorem bad : True",
        "sorry",
        &["sorry".to_string()],
        1,
        false,
        true,
    );
    println!("  Passed: {}", result.passed);
    println!("  Issues: {:?}", result.issues);
    println!();

    // Test 3: Open problem resolution
    println!("=== Audit 3: Open Problem ===");
    let result = auditor.audit(
        "resolved_sorry",
        "theorem lattice_comm (a b : Prop) : a ⊔ b = b ⊔ a",
        "simp [sup_comm]",
        &["Nat.sup_comm".to_string()],
        1,
        true, // is_sorry_resolution
        true,
    );
    println!("  Passed: {}", result.passed);
    println!("  Significance: {}", result.audit.significance);
    assert_eq!(result.audit.significance, Significance::OpenProblem);
    println!("  (Correctly classified as Open Problem!)");
}
