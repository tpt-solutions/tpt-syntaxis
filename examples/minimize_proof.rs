/// Example: Minimize a verbose proof using the window-replacement algorithm.
///
/// Usage: cargo run --example minimize_proof
use tpt_syntaxis_minimize::{TacticProof, Minimizer};

fn main() {
    let code = r#"theorem add_zero (a : Nat) : a + 0 = a := by
  have h1 : a + 0 = a := by
    simp [Nat.add_zero]
  exact h1
  done"#;

    println!("=== Original Proof ===");
    println!("{}", code);
    println!();

    let proof = TacticProof::parse(code);
    println!("Parsed {} steps", proof.step_count());
    println!();

    let minimizer = Minimizer::new();
    let result = minimizer.minimize(&proof).unwrap();

    println!("=== Minimized Proof ===");
    println!("{}", result.compressed_proof.to_lean());
    println!();
    println!(
        "Compression: {} -> {} steps ({:.0}% reduction)",
        result.original_steps,
        result.minimized_steps,
        (1.0 - result.compression_ratio) * 100.0
    );
}
