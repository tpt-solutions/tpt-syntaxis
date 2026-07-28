use tpt_syntaxis_bridge::LeanTacticState;
/// Example: Solve a simple arithmetic theorem using the symbolic backend.
///
/// Usage: cargo run --example solve_simple
use tpt_syntaxis_core::backend::{DiscoveryBackend, SymbolicBackend};

#[tokio::main]
async fn main() {
    let backend = SymbolicBackend::new();

    // Create a simple goal: 1 + 1 = 2
    let state = LeanTacticState {
        goals: vec![tpt_syntaxis_bridge::LeanGoal {
            name: None,
            hypothesis: vec![],
            target: "1 + 1 = 2".to_string(),
        }],
        messages: vec![],
        tactic_pos: None,
    };

    println!("Goal: {}", state.goals[0].target);
    println!();

    let suggestions = backend.suggest_tactics(&state, 5).await.unwrap();

    println!("Suggested tactics:");
    for (i, tactic) in suggestions.iter().enumerate() {
        println!("  {}. {}", i + 1, tactic);
    }
}
