/// Example: Render a proof as SVG, ASCII, and JSON.
///
/// Usage: cargo run --example proof_tree
use tpt_syntaxis_minimize::TacticProof;
use tpt_syntaxis_viz::ProofTree;

fn main() {
    let code = r#"theorem add_zero (a : Nat) : a + 0 = a := by
  have h1 : a + 0 = a := by
    simp [Nat.add_zero]
  exact h1
  done"#;

    let proof = TacticProof::parse(code);
    let tree = ProofTree::from_tactic_proof(&proof);

    println!("=== ASCII Proof Tree ===");
    println!("{}", tree.to_ascii());

    println!("=== SVG (first 500 chars) ===");
    let svg = tree.to_svg();
    println!("{}...", &svg[..500.min(svg.len())]);

    println!("\n=== JSON ===");
    println!("{}", tree.to_json());

    println!("\nTree Stats:");
    println!("  Nodes: {}", tree.nodes.len());
    println!("  Depth: {}", tree.depth());
    println!("  Width: {}", tree.width());
    println!("  Leaves: {}", tree.leaf_count());
}
