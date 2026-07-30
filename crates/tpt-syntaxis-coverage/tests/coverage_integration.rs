use tpt_syntaxis_coverage::{CoverageAnalyzer, DependencyGraph};
use tpt_syntaxis_extract::{build_index_from_dir, MathlibIndex, IndexEntry};

#[test]
fn test_index_to_sorries_to_analyze_to_graph_pipeline() {
    let mut index = MathlibIndex::new();
    index.add_entry(IndexEntry {
        name: "Nat.add_comm".to_string(),
        file: "Nat.lean".to_string(),
        line: 0,
        statement: "theorem Nat.add_comm : ∀ a b : ℕ, a + b = b + a".to_string(),
        imports: vec!["Nat.add_zero".to_string(), "Nat.succ_eq_add_one".to_string()],
        tags: vec![],
    });
    index.add_entry(IndexEntry {
        name: "Nat.mul_comm".to_string(),
        file: "Nat.lean".to_string(),
        line: 0,
        statement: "theorem Nat.mul_comm : ∀ a b : ℕ, a * b = b * a".to_string(),
        imports: vec!["Nat.add_comm".to_string()],
        tags: vec![],
    });
    index.add_entry(IndexEntry {
        name: "List.length_nil".to_string(),
        file: "List.lean".to_string(),
        line: 0,
        statement: "theorem List.length_nil : [].length = 0".to_string(),
        imports: vec![],
        tags: vec![],
    });

    let sorries = vec![
        tpt_syntaxis_extract::SorryEntry {
            file_path: "Nat.lean".to_string(),
            line_number: 42,
            theorem_name: Some("Nat.mul_comm".to_string()),
            theorem_statement: "theorem Nat.mul_comm : ∀ a b : ℕ, a * b = b * a".to_string(),
            surrounding_context: String::new(),
            imports: vec![],
            goal: None,
        },
    ];

    let analyzer = CoverageAnalyzer::new(&index, sorries);
    let report = analyzer.analyze();

    assert_eq!(report.total_theorems, 3);
    assert_eq!(report.sorry_count, 1);
    assert_eq!(report.proven_theorems, 2);

    let graph = DependencyGraph::from_index(&index);
    assert_eq!(graph.node_count(), 3);
    assert_eq!(graph.edge_count(), 3);

    let gaps = graph.highest_impact_gaps(5);
    let nat_add_zero = gaps.iter().find(|g| g.theorem == "Nat.add_zero");
    assert!(nat_add_zero.is_some());
    if let Some(g) = nat_add_zero {
        assert_eq!(g.dependent_count, 1);
    }

    let isolated = graph.isolated_nodes();
    assert!(isolated.contains(&"List.length_nil".to_string()));
}

#[test]
fn test_dependency_chain_ranking() {
    let mut index = MathlibIndex::new();
    index.add_entry(IndexEntry {
        name: "Top".to_string(),
        file: "top.lean".to_string(),
        line: 0,
        statement: String::new(),
        imports: vec!["Mid1".to_string(), "Mid2".to_string()],
        tags: vec![],
    });
    index.add_entry(IndexEntry {
        name: "Mid1".to_string(),
        file: "mid1.lean".to_string(),
        line: 0,
        statement: String::new(),
        imports: vec!["Base".to_string()],
        tags: vec![],
    });
    index.add_entry(IndexEntry {
        name: "Mid2".to_string(),
        file: "mid2.lean".to_string(),
        line: 0,
        statement: String::new(),
        imports: vec!["Base".to_string()],
        tags: vec![],
    });
    index.add_entry(IndexEntry {
        name: "Base".to_string(),
        file: "base.lean".to_string(),
        line: 0,
        statement: String::new(),
        imports: vec![],
        tags: vec![],
    });

    let graph = DependencyGraph::from_index(&index);
    let gaps = graph.highest_impact_gaps(10);

    // Base has 2 dependents (Mid1, Mid2), making it the highest-impact gap
    let base_gap = gaps.iter().find(|g| g.theorem == "Base");
    assert!(base_gap.is_some());
    assert_eq!(base_gap.unwrap().dependent_count, 2);

    // Mid1 and Mid2 each have 1 dependent (Top)
    let mid1_gap = gaps.iter().find(|g| g.theorem == "Mid1");
    assert!(mid1_gap.is_some());
    assert_eq!(mid1_gap.unwrap().dependent_count, 1);
}

#[test]
fn test_isolated_node_detection() {
    let mut index = MathlibIndex::new();
    index.add_entry(IndexEntry {
        name: "HasDep".to_string(),
        file: "a.lean".to_string(),
        line: 0,
        statement: String::new(),
        imports: vec!["Other".to_string()],
        tags: vec![],
    });
    index.add_entry(IndexEntry {
        name: "IsDependedOn".to_string(),
        file: "b.lean".to_string(),
        line: 0,
        statement: String::new(),
        imports: vec![],
        tags: vec![],
    });
    index.add_entry(IndexEntry {
        name: "Orphan".to_string(),
        file: "orphan.lean".to_string(),
        line: 0,
        statement: String::new(),
        imports: vec![],
        tags: vec![],
    });
    index.add_entry(IndexEntry {
        name: "Other".to_string(),
        file: "other.lean".to_string(),
        line: 0,
        statement: String::new(),
        imports: vec![],
        tags: vec![],
    });

    // Index contains: HasDep depends on Other; IsDependedOn is depended on by ??? not in index;
    // Orphan is truly isolated (no deps, no dependents); Other has 1 dependent (HasDep)
    let graph = DependencyGraph::from_index(&index);
    let isolated = graph.isolated_nodes();

    // Orphan is the only truly isolated node
    assert!(isolated.contains(&"Orphan".to_string()));
    // IsDependedOn has no deps but someone might depend on it not in index — still isolated in graph
    // Actually looking at it: IsDependedOn has no outgoing edges (imports empty), and no incoming edges,
    // so it's isolated too.
    assert!(isolated.contains(&"IsDependedOn".to_string()));
    // Other has a dependent (HasDep), so it's not isolated
    assert!(!isolated.contains(&"Other".to_string()));
}
