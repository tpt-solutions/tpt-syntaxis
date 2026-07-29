use tpt_syntaxis_coverage::CoverageAnalyzer;
/// Example: Generate a coverage report.
///
/// Usage: cargo run --example coverage_report
use tpt_syntaxis_extract::{IndexEntry, MathlibIndex, SorryEntry};

fn main() {
    let mut index = MathlibIndex::new();

    // Simulate Mathlib entries
    let entries = vec![
        ("Nat.add_comm", "Nat.lean"),
        ("Nat.mul_comm", "Nat.lean"),
        ("Nat.add_zero", "Nat.lean"),
        ("List.length_nil", "List.lean"),
        ("List.length_cons", "List.lean"),
        ("Int.add_comm", "Int.lean"),
    ];

    for (name, file) in entries {
        index.add_entry(IndexEntry {
            name: name.to_string(),
            file: file.to_string(),
            line: 0,
            statement: format!("theorem {}", name),
            imports: vec![],
            tags: vec![],
        });
    }

    // Simulate sorry entries
    let sorry_entries = vec![SorryEntry {
        file_path: "Nat.lean".to_string(),
        line_number: 10,
        theorem_name: Some("Nat.mul_comm".to_string()),
        theorem_statement: "theorem Nat.mul_comm".to_string(),
        surrounding_context: String::new(),
        imports: vec![],
        goal: None,
    }];

    let analyzer = CoverageAnalyzer::new(&index, sorry_entries);
    let report = analyzer.analyze();

    println!("=== Mathlib Coverage Report ===\n");
    println!("  Total theorems: {}", report.total_theorems);
    println!("  Proven: {}", report.proven_theorems);
    println!("  Sorry count: {}", report.sorry_count);
    println!("  Coverage: {:.1}%", report.overall_coverage_pct);

    println!("\n=== By Namespace ===\n");
    for ns in &report.namespace_coverage {
        println!(
            "  {}: {:.1}% ({}/{})",
            ns.namespace, ns.coverage_pct, ns.proven, ns.total
        );
    }

    println!("\n=== Sorry Hotspots ===\n");
    let hotspots = analyzer.sorry_hotspots(5);
    for file in &hotspots {
        println!("  {} — {} sorrys", file.file_path, file.sorrys);
    }
}
