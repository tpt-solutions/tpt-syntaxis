use serde::{Deserialize, Serialize};

use crate::vector_index::VectorIndex;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IndexEntry {
    pub name: String,
    pub file: String,
    pub line: usize,
    pub statement: String,
    pub imports: Vec<String>,
    pub tags: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MathlibIndex {
    pub entries: Vec<IndexEntry>,
    pub total_namespaces: usize,
    pub total_theorems: usize,
    #[serde(skip)]
    vector_index: Option<VectorIndex>,
}

impl Default for MathlibIndex {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            total_namespaces: 0,
            total_theorems: 0,
            vector_index: None,
        }
    }
}

impl MathlibIndex {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_entry(&mut self, entry: IndexEntry) {
        self.entries.push(entry);
        self.total_theorems = self.entries.len();
        // Invalidate vector index when entries change
        self.vector_index = None;
    }

    /// Build the TF-IDF vector index for semantic search.
    /// Call after all entries are added for best performance.
    pub fn build_vector_index(&mut self) {
        let texts: Vec<String> = self
            .entries
            .iter()
            .map(|e| format!("{} {} {}", e.name, e.statement, e.tags.join(" ")))
            .collect();

        let docs: Vec<(usize, &str)> = texts
            .iter()
            .enumerate()
            .map(|(i, text)| (i, text.as_str()))
            .collect();

        self.vector_index = Some(VectorIndex::build(&docs));
    }

    /// Semantic search using TF-IDF vectors.
    /// Returns (entry_index, score) pairs.
    pub fn search_semantic(&self, query: &str, top_k: usize) -> Vec<(usize, f64)> {
        match &self.vector_index {
            Some(idx) => idx.search(query, top_k),
            None => vec![],
        }
    }

    /// Hybrid retrieval: combines symbolic (name/tag/namespace) with semantic (vector) search.
    /// Symbolic matches get a boost. Returns entries sorted by combined relevance.
    pub fn hybrid_search(&self, query: &str, top_k: usize) -> Vec<(usize, f64)> {
        let mut scores: Vec<(usize, f64)> = vec![0.0; self.entries.len()]
            .into_iter()
            .enumerate()
            .map(|(i, _)| (i, 0.0))
            .collect();

        // Symbolic boost: name match
        for (i, entry) in self.entries.iter().enumerate() {
            if entry.name.to_lowercase().contains(&query.to_lowercase()) {
                scores[i].1 += 0.5;
            }
        }

        // Symbolic boost: tag match
        for (i, entry) in self.entries.iter().enumerate() {
            if entry.tags.iter().any(|t| t.to_lowercase().contains(&query.to_lowercase())) {
                scores[i].1 += 0.3;
            }
        }

        // Symbolic boost: statement contains query
        let query_lower = query.to_lowercase();
        for (i, entry) in self.entries.iter().enumerate() {
            if entry.statement.to_lowercase().contains(&query_lower) {
                scores[i].1 += 0.4;
            }
        }

        // Semantic search
        if let Some(ref vec_idx) = self.vector_index {
            let semantic_results = vec_idx.search(query, top_k * 2);
            for (entry_idx, score) in semantic_results {
                scores[entry_idx].1 += score * 0.6; // Semantic weight
            }
        }

        // Sort by combined score
        scores.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));
        scores.truncate(top_k);
        scores.retain(|(_, s)| *s > 0.01);
        scores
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

    #[test]
    fn test_vector_index_semantic_search() {
        let mut index = MathlibIndex::new();
        index.add_entry(IndexEntry {
            name: "Nat.add_comm".to_string(),
            file: "test.lean".to_string(),
            line: 0,
            statement: "theorem Nat.add_comm (a b : Nat) : a + b = b + a".to_string(),
            imports: vec![],
            tags: vec!["fundamental".to_string()],
        });
        index.add_entry(IndexEntry {
            name: "Nat.mul_comm".to_string(),
            file: "test.lean".to_string(),
            line: 0,
            statement: "theorem Nat.mul_comm (a b : Nat) : a * b = b * a".to_string(),
            imports: vec![],
            tags: vec!["fundamental".to_string()],
        });
        index.add_entry(IndexEntry {
            name: "List.length_nil".to_string(),
            file: "test.lean".to_string(),
            line: 0,
            statement: "theorem List.length_nil : List.length [] = 0".to_string(),
            imports: vec![],
            tags: vec![],
        });

        index.build_vector_index();

        // Semantic search for "add" — matches via subword tokenization
        let results = index.search_semantic("add", 2);
        assert!(!results.is_empty());
        // Nat.add_comm should rank highest
        assert_eq!(results[0].0, 0);
    }

    #[test]
    fn test_hybrid_search() {
        let mut index = MathlibIndex::new();
        index.add_entry(IndexEntry {
            name: "Nat.add_comm".to_string(),
            file: "test.lean".to_string(),
            line: 0,
            statement: "theorem Nat.add_comm (a b : Nat) : a + b = b + a".to_string(),
            imports: vec![],
            tags: vec!["fundamental".to_string()],
        });
        index.add_entry(IndexEntry {
            name: "List.length_nil".to_string(),
            file: "test.lean".to_string(),
            line: 0,
            statement: "theorem List.length_nil : List.length [] = 0".to_string(),
            imports: vec![],
            tags: vec![],
        });

        index.build_vector_index();

        // Hybrid search should combine name + semantic matches
        let results = index.hybrid_search("add_comm", 5);
        assert!(!results.is_empty());
        // Nat.add_comm should be top result (name match + semantic)
        assert_eq!(results[0].0, 0);
    }

    #[test]
    fn test_vector_index_empty() {
        let index = MathlibIndex::new();
        let results = index.search_semantic("anything", 5);
        assert!(results.is_empty());
    }
}
