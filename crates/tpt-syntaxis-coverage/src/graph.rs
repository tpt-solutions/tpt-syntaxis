use serde::{Deserialize, Serialize};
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
}
