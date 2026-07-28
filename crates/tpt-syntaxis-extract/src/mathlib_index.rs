use std::path::Path;

use serde::{Deserialize, Serialize};
use walkdir::WalkDir;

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

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct MathlibIndex {
    pub entries: Vec<IndexEntry>,
    pub total_namespaces: usize,
    pub total_theorems: usize,
    #[serde(skip)]
    vector_index: Option<VectorIndex>,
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
            if entry
                .tags
                .iter()
                .any(|t| t.to_lowercase().contains(&query.to_lowercase()))
            {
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

        let tag_bonus: f64 = theorem
            .tags
            .iter()
            .map(|t| match t.as_str() {
                "fundamental" => 0.3,
                "lemma" => 0.2,
                "definition" => 0.1,
                _ => 0.0,
            })
            .sum();

        (namespace_overlap as f64 * 0.2) + tag_bonus
    }
}

/// Recursively scan a directory of `.lean` files and build a `MathlibIndex` from the
/// `theorem`/`lemma`/`def` declarations found in them, tracking `namespace ... end`
/// blocks so entries get dotted names (`Nat.add_comm`) the way a real Mathlib index would.
///
/// This is a line-based heuristic scanner (same approach as `LeanParser` and
/// `sorry_scanner::scan_sorries`), not a full parse — it's meant to index a local
/// Lean source tree (this repo's `lean-src/`, or a Mathlib checkout) well enough for
/// `search_by_name` / `search_semantic` / `hybrid_search`, not to be a source of truth
/// for anything the Lean kernel needs to check.
pub fn build_index_from_dir(root: impl AsRef<Path>) -> MathlibIndex {
    let mut index = MathlibIndex::new();

    for entry in WalkDir::new(root)
        .into_iter()
        .filter_map(|e| e.ok())
        .filter(|e| e.path().extension().is_some_and(|ext| ext == "lean"))
    {
        let path = entry.path();
        if let Ok(content) = std::fs::read_to_string(path) {
            index_file(&mut index, path, &content);
        }
    }

    index.total_namespaces = index.namespaces().len();
    index
}

fn index_file(index: &mut MathlibIndex, path: &Path, content: &str) {
    let mut namespace_stack: Vec<String> = Vec::new();
    let mut imports: Vec<String> = Vec::new();
    let lines: Vec<&str> = content.lines().collect();

    for (idx, line) in lines.iter().enumerate() {
        let trimmed = line.trim();

        if let Some(rest) = trimmed.strip_prefix("import ") {
            imports.push(rest.trim().to_string());
        } else if let Some(rest) = trimmed.strip_prefix("namespace ") {
            namespace_stack.push(rest.trim().to_string());
        } else if trimmed == "end" || trimmed.starts_with("end ") {
            namespace_stack.pop();
        } else if let Some((kind, bare_name)) = parse_declaration(trimmed) {
            let name = if namespace_stack.is_empty() {
                bare_name
            } else {
                format!("{}.{}", namespace_stack.join("."), bare_name)
            };

            let mut tags = vec![kind.to_string()];
            let body_end = (idx + 1..lines.len())
                .find(|&i| parse_declaration(lines[i].trim()).is_some())
                .unwrap_or(lines.len());
            if lines[idx..body_end].iter().any(|l| l.contains("sorry")) {
                tags.push("sorry".to_string());
            }

            index.add_entry(IndexEntry {
                name,
                file: path.display().to_string(),
                line: idx + 1,
                statement: trimmed.to_string(),
                imports: imports.clone(),
                tags,
            });
        }
    }
}

fn parse_declaration(trimmed: &str) -> Option<(&'static str, String)> {
    let (kind, rest) = ["theorem ", "lemma ", "def "]
        .iter()
        .zip(["theorem", "lemma", "definition"])
        .find_map(|(prefix, kind)| trimmed.strip_prefix(prefix).map(|r| (kind, r)))?;

    let name = rest
        .split(|c: char| c.is_whitespace() || c == '(' || c == ':' || c == '{' || c == '[')
        .next()?
        .to_string();
    if name.is_empty() {
        None
    } else {
        Some((kind, name))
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

    #[test]
    fn test_build_index_from_dir() {
        let dir =
            std::env::temp_dir().join(format!("tpt_mathlib_index_test_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("Basic.lean"),
            r#"
import Mathlib.Init

namespace Nat

theorem add_comm (a b : Nat) : a + b = b + a := by
  ring

lemma mul_comm (a b : Nat) : a * b = b * a := by
  sorry

end Nat

def helper (a : Nat) : Nat := a
"#,
        )
        .unwrap();

        let index = build_index_from_dir(&dir);
        std::fs::remove_dir_all(&dir).ok();

        assert_eq!(index.entries.len(), 3);

        let add_comm = index
            .entries
            .iter()
            .find(|e| e.name == "Nat.add_comm")
            .expect("Nat.add_comm indexed");
        assert_eq!(add_comm.tags, vec!["theorem".to_string()]);
        assert!(add_comm.imports.contains(&"Mathlib.Init".to_string()));

        let mul_comm = index
            .entries
            .iter()
            .find(|e| e.name == "Nat.mul_comm")
            .expect("Nat.mul_comm indexed");
        assert!(mul_comm.tags.contains(&"sorry".to_string()));

        let helper = index
            .entries
            .iter()
            .find(|e| e.name == "helper")
            .expect("helper indexed outside namespace after `end Nat`");
        assert_eq!(helper.tags, vec!["definition".to_string()]);

        assert_eq!(index.namespaces(), vec!["Nat".to_string()]);
        assert_eq!(index.total_namespaces, 1);
    }
}
