/// Example: Translate a Lean proof to Coq and Isabelle.
///
/// Usage: cargo run --example translate_proof
use tpt_syntaxis_crossprove::{CrossProver, Prover};

fn main() {
    let crossprover = CrossProver::new();

    let lean_proof = r#"theorem add_comm (a b : Nat) : a + b = b + a := by
  simp [Nat.add_comm]"#;

    println!("=== Original Lean Proof ===");
    println!("{}\n", lean_proof);

    // Lean → Coq
    println!("=== Translated to Coq ===");
    let coq = crossprover.translate(lean_proof, &Prover::Lean4, &Prover::Coq);
    println!("Confidence: {:.0}%", coq.confidence * 100.0);
    if !coq.warnings.is_empty() {
        println!("Warnings: {:?}", coq.warnings);
    }
    println!("{}\n", coq.translated_code);

    // Lean → Isabelle
    println!("=== Translated to Isabelle ===");
    let isa = crossprover.translate(lean_proof, &Prover::Lean4, &Prover::Isabelle);
    println!("Confidence: {:.0}%", isa.confidence * 100.0);
    if !isa.warnings.is_empty() {
        println!("Warnings: {:?}", isa.warnings);
    }
    println!("{}\n", isa.translated_code);

    // Coq → Lean (round-trip)
    println!("=== Coq → Lean (round-trip) ===");
    let back = crossprover.translate(&coq.translated_code, &Prover::Coq, &Prover::Lean4);
    println!("Confidence: {:.0}%", back.confidence * 100.0);
    println!("{}", back.translated_code);
}
