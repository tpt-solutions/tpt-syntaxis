/// Example: Get tactic recommendations for a goal.
///
/// Usage: cargo run --example recommend_tactics
use tpt_syntaxis_extract::{IndexEntry, MathlibIndex};
use tpt_syntaxis_suggest::{RecommendationContext, Recommender};

fn main() {
    let mut index = MathlibIndex::new();

    // Populate with sample theorems
    let theorems = vec![
        (
            "Nat.add_comm",
            "theorem Nat.add_comm (a b : Nat) : a + b = b + a",
            vec!["fundamental"],
        ),
        (
            "Nat.mul_comm",
            "theorem Nat.mul_comm (a b : Nat) : a * b = b * a",
            vec!["fundamental"],
        ),
        (
            "Nat.add_zero",
            "theorem Nat.add_zero (a : Nat) : a + 0 = a",
            vec!["fundamental"],
        ),
        (
            "List.length_nil",
            "theorem List.length_nil : List.length [] = 0",
            vec!["list"],
        ),
        (
            "Int.add_comm",
            "theorem Int.add_comm (a b : Int) : a + b = b + a",
            vec!["fundamental"],
        ),
    ];

    for (name, statement, tags) in theorems {
        index.add_entry(IndexEntry {
            name: name.to_string(),
            file: format!("Mathlib/{}.lean", name.replace('.', "/")),
            line: 0,
            statement: statement.to_string(),
            imports: vec![],
            tags: tags.into_iter().map(String::from).collect(),
        });
    }
    index.build_vector_index();

    let recommender = Recommender::new(&index);

    // Get recommendations for a new goal
    let ctx = RecommendationContext {
        goal_target: "a + b = b + a".to_string(),
        hypothesis: vec![],
        current_proof: vec![],
    };

    println!("=== Recommendations for: a + b = b + a ===\n");
    let recs = recommender.recommend(&ctx, 5);
    for (i, rec) in recs.iter().enumerate() {
        println!(
            "  {}. {} ({:.0}% confidence)",
            i + 1,
            rec.tactic,
            rec.confidence * 100.0
        );
        println!("     Reason: {}", rec.reason);
    }

    println!("\n=== Similar Theorems ===\n");
    let similar = recommender.similar_theorems("a + b = b + a", 3);
    for (name, score) in &similar {
        println!("  {:.3} — {}", score, name);
    }
}
