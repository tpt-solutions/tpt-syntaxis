use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use tpt_syntaxis_extract::MathlibIndex;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DependencyGraph {
    pub nodes: Vec<String>,
    pub edges: Vec<DependencyEdge>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DependencyEdge {
    pub from: String,
    pub to: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImpactGap {
    pub theorem: String,
    pub dependent_count: usize,
    pub dependents: Vec<String>,
}

impl DependencyGraph {
    pub fn from_index(index: &MathlibIndex) -> Self {
        let mut nodes: Vec<String> = index.entries.iter().map(|e| e.name.clone()).collect();
        nodes.sort();
        nodes.dedup();

        let mut edges = Vec::new();
        for entry in &index.entries {
            for import in &entry.imports {
                edges.push(DependencyEdge {
                    from: entry.name.clone(),
                    to: import.clone(),
                });
            }
        }

        DependencyGraph { nodes, edges }
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn edge_count(&self) -> usize {
        self.edges.len()
    }

    pub fn dependencies_of(&self, node: &str) -> Vec<&str> {
        self.edges
            .iter()
            .filter(|e| e.from == node)
            .map(|e| e.to.as_str())
            .collect()
    }

    pub fn dependents_of(&self, node: &str) -> Vec<&str> {
        self.edges
            .iter()
            .filter(|e| e.to == node)
            .map(|e| e.from.as_str())
            .collect()
    }

    /// Rank theorems by dependent count descending.
    /// Proving theorems with many dependents unblocks the most other work.
    pub fn highest_impact_gaps(&self, n: usize) -> Vec<ImpactGap> {
        let mut dependent_counts: HashMap<&str, Vec<&str>> = HashMap::new();
        for edge in &self.edges {
            dependent_counts
                .entry(&edge.to)
                .or_default()
                .push(&edge.from);
        }

        let mut gaps: Vec<ImpactGap> = dependent_counts
            .into_iter()
            .map(|(theorem, dependents)| ImpactGap {
                theorem: theorem.to_string(),
                dependent_count: dependents.len(),
                dependents: dependents.into_iter().map(|s| s.to_string()).collect(),
            })
            .collect();

        gaps.sort_by_key(|b| std::cmp::Reverse(b.dependent_count));
        gaps.truncate(n);
        gaps
    }

    /// Theorems with no incoming dependencies and no outgoing dependents.
    pub fn isolated_nodes(&self) -> Vec<String> {
        let mut has_deps: HashSet<&str> = HashSet::new();
        let mut is_depended_on: HashSet<&str> = HashSet::new();

        for edge in &self.edges {
            has_deps.insert(edge.from.as_str());
            is_depended_on.insert(edge.to.as_str());
        }

        self.nodes
            .iter()
            .filter(|n| !has_deps.contains(n.as_str()) && !is_depended_on.contains(n.as_str()))
            .cloned()
            .collect()
    }

    pub fn to_json(&self) -> String {
        serde_json::to_string_pretty(self).unwrap_or_default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dependency_graph() {
        let mut index = MathlibIndex::new();
        index.add_entry(tpt_syntaxis_extract::IndexEntry {
            name: "Nat.add_comm".to_string(),
            file: "test.lean".to_string(),
            line: 0,
            statement: String::new(),
            imports: vec!["Nat.add_zero".to_string()],
            tags: vec![],
        });

        let graph = DependencyGraph::from_index(&index);
        assert_eq!(graph.node_count(), 1);
        assert_eq!(graph.edge_count(), 1);
        assert_eq!(graph.dependencies_of("Nat.add_comm"), vec!["Nat.add_zero"]);
    }

    #[test]
    fn test_highest_impact_gaps() {
        let mut index = MathlibIndex::new();
        index.add_entry(tpt_syntaxis_extract::IndexEntry {
            name: "A".to_string(),
            file: "a.lean".to_string(),
            line: 0,
            statement: String::new(),
            imports: vec!["B".to_string(), "C".to_string()],
            tags: vec![],
        });
        index.add_entry(tpt_syntaxis_extract::IndexEntry {
            name: "D".to_string(),
            file: "d.lean".to_string(),
            line: 0,
            statement: String::new(),
            imports: vec!["B".to_string()],
            tags: vec![],
        });
        index.add_entry(tpt_syntaxis_extract::IndexEntry {
            name: "E".to_string(),
            file: "e.lean".to_string(),
            line: 0,
            statement: String::new(),
            imports: vec![],
            tags: vec![],
        });

        let graph = DependencyGraph::from_index(&index);
        let gaps = graph.highest_impact_gaps(5);
        assert!(!gaps.is_empty());
        // B has 2 dependents (A, D), C has 1 (A)
        let b_gap = gaps.iter().find(|g| g.theorem == "B").unwrap();
        assert_eq!(b_gap.dependent_count, 2);
    }

    #[test]
    fn test_isolated_nodes() {
        let mut index = MathlibIndex::new();
        index.add_entry(tpt_syntaxis_extract::IndexEntry {
            name: "A".to_string(),
            file: "a.lean".to_string(),
            line: 0,
            statement: String::new(),
            imports: vec!["B".to_string()],
            tags: vec![],
        });
        index.add_entry(tpt_syntaxis_extract::IndexEntry {
            name: "C".to_string(),
            file: "c.lean".to_string(),
            line: 0,
            statement: String::new(),
            imports: vec![],
            tags: vec![],
        });

        let graph = DependencyGraph::from_index(&index);
        let isolated = graph.isolated_nodes();
        assert_eq!(isolated, vec!["C"]);
    }
}
