# tpt-syntaxis-coverage

Mathlib coverage analysis, sorry density, and dependency graphs for TPT Syntaxis.

## Overview

`tpt-syntaxis-coverage` analyzes the completeness of Mathlib's theorem library, computing coverage percentages by file and namespace, identifying sorry hotspots, and building dependency graphs between theorems.

## Key Types

| Type | Description |
|------|-------------|
| `CoverageAnalyzer` | Main entry point — computes coverage from index + sorry data |
| `CoverageReport` | Full coverage report: file, namespace, overall stats |
| `FileCoverage` | Per-file: total theorems, proven, sorrys, coverage % |
| `NamespaceCoverage` | Per-namespace: total, proven, coverage % |
| `DependencyGraph` | Theorem dependency graph: nodes + edges |
| `DependencyEdge` | Single edge: from theorem → to dependency |

## Quick Start

```rust
use tpt_syntaxis_extract::{MathlibIndex, IndexEntry, SorryEntry};
use tpt_syntaxis_coverage::{CoverageAnalyzer, DependencyGraph};

// Build index
let mut index = MathlibIndex::new();
index.add_entry(IndexEntry {
    name: "Nat.add_comm".to_string(),
    file: "Nat.lean".to_string(),
    line: 0,
    statement: "theorem Nat.add_comm".to_string(),
    imports: vec!["Nat.add_zero".to_string()],
    tags: vec![],
});

// Analyze coverage
let analyzer = CoverageAnalyzer::new(&index, vec![]);
let report = analyzer.analyze();
println!("Coverage: {:.1}%", report.overall_coverage_pct);

// Find sorry hotspots
let hotspots = analyzer.sorry_hotspots(5);
for file in &hotspots {
    println!("{} — {} sorrys", file.file_path, file.sorrys);
}

// Build dependency graph
let graph = DependencyGraph::from_index(&index);
println!("Nodes: {}, Edges: {}", graph.node_count(), graph.edge_count());
```

## Features

- **File-level coverage**: Per-file theorem count, sorry count, coverage percentage
- **Namespace coverage**: Aggregate coverage by Lean namespace
- **Sorry hotspots**: Find files with the most unresolved sorrys
- **Dependency graph**: Theorem dependency relationships
- **JSON export**: Full report serialization for dashboards

## License

MIT OR Apache-2.0
