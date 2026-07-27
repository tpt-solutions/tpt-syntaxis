/// Example: Build a Mathlib index and perform hybrid search.
///
/// Usage: cargo run --example index_mathlib
use tpt_syntaxis_extract::{MathlibIndex, IndexEntry};

fn main() {
    let mut index = MathlibIndex::new();

    // Simulate Mathlib entries
    let entries = vec![
        ("Nat.add_comm", "theorem Nat.add_comm (a b : Nat) : a + b = b + a", vec!["fundamental"]),
        ("Nat.mul_comm", "theorem Nat.mul_comm (a b : Nat) : a * b = b * a", vec!["fundamental"]),
        ("Nat.add_zero", "theorem Nat.add_zero (a : Nat) : a + 0 = a", vec!["fundamental"]),
        ("Nat.mul_one", "theorem Nat.mul_one (a b : Nat) : a * 1 = a", vec!["fundamental"]),
        ("List.length_nil", "theorem List.length_nil : List.length [] = 0", vec!["list"]),
        ("List.length_cons", "theorem List.length_cons (a : Nat) (as : List Nat) : List.length (a :: as) = (List.length as) + 1", vec!["list"]),
        ("Int.add_comm", "theorem Int.add_comm (a b : Int) : a + b = b + a", vec!["fundamental"]),
        ("Fin.val_mk", "theorem Fin.val_mk (n : Nat) : (Fin.mk val proof).val = val", vec!["finite"]),
    ];

    for (name, statement, tags) in entries {
        index.add_entry(IndexEntry {
            name: name.to_string(),
            file: format!("Mathlib/{}.lean", name.replace('.', "/")),
            line: 0,
            statement: statement.to_string(),
            imports: vec![],
            tags: tags.into_iter().map(String::from).collect(),
        });
    }

    // Build vector index for semantic search
    index.build_vector_index();

    println!("Built index with {} entries", index.entries.len());
    println!("Namespaces: {:?}", index.namespaces());
    println!();

    // Symbolic search
    println!("=== Symbolic Search: 'comm' ===");
    let results = index.search_by_name("comm");
    for entry in &results {
        println!("  {} — {}", entry.name, entry.statement);
    }
    println!();

    // Semantic search
    println!("=== Semantic Search: 'addition' ===");
    let results = index.search_semantic("addition", 3);
    for (idx, score) in &results {
        println!("  {:.3} — {}", score, index.entries[*idx].name);
    }
    println!();

    // Hybrid search
    println!("=== Hybrid Search: 'comm' ===");
    let results = index.hybrid_search("comm", 3);
    for (idx, score) in &results {
        println!("  {:.3} — {}", score, index.entries[*idx].name);
    }
}
