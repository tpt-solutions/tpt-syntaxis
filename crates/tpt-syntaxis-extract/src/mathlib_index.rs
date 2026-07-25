use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IndexEntry {
    pub name: String,
    pub file: String,
    pub line: usize,
    pub statement: String,
    pub imports: Vec<String>,
    pub tags: Vec<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct MathlibIndex {
    pub entries: Vec<IndexEntry>,
    pub total_namespaces: usize,
    pub total_theorems: usize,
}

impl MathlibIndex {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_entry(&mut self, entry: IndexEntry) {
        self.entries.push(entry);
    }

    pub fn search_by_name(&self, query: &str) -> Vec<&IndexEntry> {
        self.entries
            .iter()
            .filter(|e| e.name.to_lowercase().contains(&query.to_lowercase()))
            .collect()
    }

    pub fn search_by_tag(&self, tag: &str) -> Vec<&IndexEntry> {
        self.entries
            .iter()
            .filter(|e| e.tags.iter().any(|t| t == tag))
            .collect()
    }

    pub fn search_by_namespace(&self, namespace: &str) -> Vec<&IndexEntry> {
        self.entries
            .iter()
            .filter(|e| e.name.starts_with(namespace))
            .collect()
    }

    pub fn namespaces(&self) -> Vec<String> {
        let mut namespaces: Vec<String> = self
            .entries
            .iter()
            .filter_map(|e| {
                let parts: Vec<&str> = e.name.split('.').collect();
                if parts.len() > 1 {
                    Some(parts[..parts.len() - 1].join("."))
                } else {
                    None
                }
            })
            .collect();
        namespaces.sort();
        namespaces.dedup();
        namespaces
    }

    pub fn relevance_score(&self, theorem_name: &str, target_namespaces: &[String]) -> f64 {
        let theorem = match self.entries.iter().find(|e| e.name == theorem_name) {
            Some(e) => e,
            None => return 0.0,
        };

        let namespace_overlap: usize = target_namespaces
            .iter()
            .filter(|ns| theorem.name.starts_with(ns.as_str()))
            .count();

        let tag_bonus: f64 = theorem.tags.iter().map(|t| {
            match t.as_str() {
                "fundamental" => 0.3,
                "lemma" => 0.2,
                "definition" => 0.1,
                _ => 0.0,
            }
        }).sum();

        (namespace_overlap as f64 * 0.2) + tag_bonus
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_search() {
        let mut index = MathlibIndex::new();
        index.add_entry(IndexEntry {
            name: "Nat.add_comm".to_string(),
            file: "Mathlib/Data/Nat/Basic.lean".to_string(),
            line: 10,
            statement: "theorem Nat.add_comm (a b : Nat) : a + b = b + a".to_string(),
            imports: vec![],
            tags: vec!["fundamental".to_string()],
        });

        let results = index.search_by_name("comm");
        assert_eq!(results.len(), 1);

        let results = index.search_by_tag("fundamental");
        assert_eq!(results.len(), 1);
    }

    #[test]
    fn test_namespaces() {
        let mut index = MathlibIndex::new();
        index.add_entry(IndexEntry {
            name: "Nat.add_comm".to_string(),
            file: "test.lean".to_string(),
            line: 0,
            statement: String::new(),
            imports: vec![],
            tags: vec![],
        });
        index.add_entry(IndexEntry {
            name: "Nat.mul_comm".to_string(),
            file: "test.lean".to_string(),
            line: 0,
            statement: String::new(),
            imports: vec![],
            tags: vec![],
        });

        let ns = index.namespaces();
        assert_eq!(ns, vec!["Nat"]);
    }
}
