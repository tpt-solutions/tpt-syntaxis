# tpt-syntaxis-extract

Data pipeline for TPT Syntaxis — AST parsing, Mathlib indexing, sorry scanning, and proof trajectory mining.

## Overview

`tpt-syntaxis-extract` is the data layer that feeds the discovery engine. It processes Lean 4 source files, builds searchable indexes, and outputs structured data for AI training and significance filtering.

## Modules

### Mathlib Index (`mathlib_index.rs`)
- `MathlibIndex` — Searchable index of Mathlib theorems with symbolic + semantic search
- `IndexEntry` — Per-theorem record: name, file, line, statement, imports, tags
- `hybrid_search()` — Combines name/tag/namespace matching with TF-IDF vector search
- `build_vector_index()` — Builds local TF-IDF index (zero external API calls)

### Vector Index (`vector_index.rs`)
- TF-IDF vector index with subword tokenization (splits `add_comm` into `add` + `comm`)
- Cosine similarity search
- No external dependencies — fully local, preserves symbolic-mode zero-cost guarantee

### Sorry Scanner (`sorry_scanner.rs`)
- `scan_sorries()` — Recursively scans directories for `sorry` in Lean files
- `SorryEntry` — Structured record with file path, line number, theorem name, surrounding context

### Lean AST Parser (`tree_sitter_lean.rs`)
- `LeanParser` — Pattern-based AST extraction for theorems, defs, imports, sorrys
- `LeanAst` / `LeanAstNode` — Tree representation of Lean source structure
- `theorem_names()` / `sorry_locations()` — Extract specific patterns from parsed AST

### Proof Trajectories (`proof_trajectories.rs`)
- Extract human-written proof trajectories from `.trace` files
- Convert to JSONL format for LLM fine-tuning
- Track tactic steps with before/after goal states

### JSONL Utilities (`jsonl.rs`)
- `write_jsonl()` / `read_jsonl()` / `append_jsonl()` — File I/O for JSONL datasets

## Quick Start

```rust
use tpt_syntaxis_extract::{MathlibIndex, IndexEntry, scan_sorries, LeanParser};

// Build a searchable index
let mut index = MathlibIndex::new();
index.add_entry(IndexEntry {
    name: "Nat.add_comm".to_string(),
    file: "Mathlib/Data/Nat/Basic.lean".to_string(),
    line: 10,
    statement: "theorem Nat.add_comm (a b : Nat) : a + b = b + a".to_string(),
    imports: vec![],
    tags: vec!["fundamental".to_string()],
});
index.build_vector_index();

// Hybrid search (symbolic + semantic)
let results = index.hybrid_search("commutativity", 5);

// Scan for sorry statements
let sorrys = scan_sorries("/path/to/mathlib")?;

// Parse Lean AST
let parser = LeanParser::new();
let ast = parser.parse_file("theorem.lean")?;
```

## License

MIT OR Apache-2.0
