use serde::{Deserialize, Serialize};
use std::collections::HashMap;
#[cfg(test)]
use tpt_syntaxis_extract::IndexEntry;
use tpt_syntaxis_extract::{MathlibIndex, SorryEntry};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoverageReport {
    pub file_coverage: Vec<FileCoverage>,
    pub namespace_coverage: Vec<NamespaceCoverage>,
    pub total_theorems: usize,
    pub proven_theorems: usize,
    pub sorry_count: usize,
    pub overall_coverage_pct: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FileCoverage {
    pub file_path: String,
    pub total_theorems: usize,
    pub proven: usize,
    pub sorrys: usize,
    pub coverage_pct: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NamespaceCoverage {
    pub namespace: String,
    pub total: usize,
    pub proven: usize,
    pub coverage_pct: f64,
}

pub struct CoverageAnalyzer<'a> {
    index: &'a MathlibIndex,
    sorry_entries: Vec<SorryEntry>,
}

impl<'a> CoverageAnalyzer<'a> {
    pub fn new(index: &'a MathlibIndex, sorry_entries: Vec<SorryEntry>) -> Self {
        Self {
            index,
            sorry_entries,
        }
    }

    pub fn analyze(&self) -> CoverageReport {
        let file_coverage = self.by_file();
        let namespace_coverage = self.by_namespace();

        let total_theorems = self.index.entries.len();
        let sorry_count = self.sorry_entries.len();
        let proven_theorems = total_theorems.saturating_sub(sorry_count);
        let overall_coverage_pct = if total_theorems > 0 {
            proven_theorems as f64 / total_theorems as f64 * 100.0
        } else {
            0.0
        };

        CoverageReport {
            file_coverage,
            namespace_coverage,
            total_theorems,
            proven_theorems,
            sorry_count,
            overall_coverage_pct,
        }
    }

    pub fn by_file(&self) -> Vec<FileCoverage> {
        let mut file_map: HashMap<String, (usize, usize)> = HashMap::new();

        // Count theorems per file
        for entry in &self.index.entries {
            let entry = file_map.entry(entry.file.clone()).or_insert((0, 0));
            entry.0 += 1;
        }

        // Count sorrys per file
        for sorry in &self.sorry_entries {
            let entry = file_map.entry(sorry.file_path.clone()).or_insert((0, 0));
            entry.1 += 1;
        }

        let mut file_coverage: Vec<FileCoverage> = file_map
            .into_iter()
            .map(|(file_path, (total, sorrys))| {
                let proven = total.saturating_sub(sorrys);
                let coverage_pct = if total > 0 {
                    proven as f64 / total as f64 * 100.0
                } else {
                    100.0
                };
                FileCoverage {
                    file_path,
                    total_theorems: total,
                    proven,
                    sorrys,
                    coverage_pct,
                }
            })
            .collect();

        file_coverage.sort_by(|a, b| {
            a.coverage_pct
                .partial_cmp(&b.coverage_pct)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        file_coverage
    }

    pub fn by_namespace(&self) -> Vec<NamespaceCoverage> {
        let mut ns_map: HashMap<String, (usize, usize)> = HashMap::new();

        for entry in &self.index.entries {
            let namespace = entry
                .name
                .split('.')
                .next()
                .unwrap_or("unknown")
                .to_string();
            let ns = ns_map.entry(namespace).or_insert((0, 0));
            ns.0 += 1;
        }

        for sorry in &self.sorry_entries {
            if let Some(name) = &sorry.theorem_name {
                let namespace = name.split('.').next().unwrap_or("unknown").to_string();
                let ns = ns_map.entry(namespace).or_insert((0, 0));
                ns.1 += 1;
            }
        }

        let mut ns_coverage: Vec<NamespaceCoverage> = ns_map
            .into_iter()
            .map(|(namespace, (total, sorrys))| {
                let proven = total.saturating_sub(sorrys);
                let coverage_pct = if total > 0 {
                    proven as f64 / total as f64 * 100.0
                } else {
                    100.0
                };
                NamespaceCoverage {
                    namespace,
                    total,
                    proven,
                    coverage_pct,
                }
            })
            .collect();

        ns_coverage.sort_by(|a, b| {
            a.coverage_pct
                .partial_cmp(&b.coverage_pct)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        ns_coverage
    }

    pub fn sorry_hotspots(&self, n: usize) -> Vec<FileCoverage> {
        let mut files = self.by_file();
        files.sort_by_key(|b| std::cmp::Reverse(b.sorrys));
        files.truncate(n);
        files
    }

    pub fn to_json(&self) -> String {
        let report = self.analyze();
        serde_json::to_string_pretty(&report).unwrap_or_default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_coverage_analyzer() {
        let mut index = MathlibIndex::new();
        index.add_entry(IndexEntry {
            name: "Nat.add_comm".to_string(),
            file: "Nat.lean".to_string(),
            line: 0,
            statement: "theorem Nat.add_comm".to_string(),
            imports: vec![],
            tags: vec![],
        });
        index.add_entry(IndexEntry {
            name: "Nat.mul_comm".to_string(),
            file: "Nat.lean".to_string(),
            line: 0,
            statement: "theorem Nat.mul_comm".to_string(),
            imports: vec![],
            tags: vec![],
        });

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

        assert_eq!(report.total_theorems, 2);
        assert_eq!(report.sorry_count, 1);
        assert_eq!(report.proven_theorems, 1);
        assert!((report.overall_coverage_pct - 50.0).abs() < 0.1);
    }

    #[test]
    fn test_sorry_hotspots() {
        let mut index = MathlibIndex::new();
        index.add_entry(IndexEntry {
            name: "A.thm1".to_string(),
            file: "A.lean".to_string(),
            line: 0,
            statement: String::new(),
            imports: vec![],
            tags: vec![],
        });

        let sorry_entries = vec![SorryEntry {
            file_path: "A.lean".to_string(),
            line_number: 1,
            theorem_name: Some("A.thm1".to_string()),
            theorem_statement: String::new(),
            surrounding_context: String::new(),
            imports: vec![],
            goal: None,
        }];

        let analyzer = CoverageAnalyzer::new(&index, sorry_entries);
        let hotspots = analyzer.sorry_hotspots(5);
        assert_eq!(hotspots.len(), 1);
        assert_eq!(hotspots[0].sorrys, 1);
    }
}
