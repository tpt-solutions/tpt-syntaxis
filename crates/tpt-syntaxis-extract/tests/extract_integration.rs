use tpt_syntaxis_extract::{MathlibIndex, IndexEntry};

#[test]
fn test_mathlib_index_search() {
    let mut index = MathlibIndex::new();
    index.add_entry(IndexEntry {
        name: "Nat.add_zero".to_string(),
        file: "test.lean".to_string(),
        line: 2,
        statement: "theorem add_zero (a : Nat) : a + 0 = a".to_string(),
        imports: vec!["Mathlib.Init".to_string()],
        tags: vec!["fundamental".to_string()],
    });

    let results = index.search_by_name("add_zero");
    assert_eq!(results.len(), 1);
    assert_eq!(results[0].name, "Nat.add_zero");
}

#[test]
fn test_mathlib_index_namespaces() {
    let mut index = MathlibIndex::new();
    index.add_entry(IndexEntry {
        name: "Nat.add_comm".to_string(),
        file: "a.lean".to_string(),
        line: 0,
        statement: String::new(),
        imports: vec![],
        tags: vec![],
    });
    index.add_entry(IndexEntry {
        name: "Nat.mul_comm".to_string(),
        file: "b.lean".to_string(),
        line: 0,
        statement: String::new(),
        imports: vec![],
        tags: vec![],
    });
    index.add_entry(IndexEntry {
        name: "List.length_nil".to_string(),
        file: "c.lean".to_string(),
        line: 0,
        statement: String::new(),
        imports: vec![],
        tags: vec![],
    });

    let ns = index.namespaces();
    assert!(ns.contains(&"Nat".to_string()));
    assert!(ns.contains(&"List".to_string()));
}
