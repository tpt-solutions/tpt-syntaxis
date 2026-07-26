# tpt-syntaxis-viz

Proof tree visualization for TPT Syntaxis — SVG, ASCII, and JSON rendering.

## Overview

`tpt-syntaxis-viz` reconstructs flat tactic proofs into tree structures and renders them in multiple formats for human understanding. It detects branching points (opening tactics like `cases`, `induction`) and terminal nodes (closing tactics like `norm_num`, `exact`).

## Proof Tree Structure

```
Root: "theorem add_zero (a : Nat) : a + 0 = a"
├── [1] have h : a + 0 = a
│   └── [2] simp [Nat.add_zero] ✓
├── [3] exact h ✓
└── [4] done ✓
```

## Rendering Formats

### ASCII (`to_ascii()`)
```
Proof Tree: add_zero
========================================
├── [0][1] have h := 1
  └── [1][2] norm_num ✓
├── [2][3] exact h ✓
└── [3] done ✓
========================================
Steps: 3 | Depth: 1 | Branches: 1.0
```

### SVG (`to_svg()`)
Pure Rust SVG generation — no external dependencies. Color-coded nodes:
- Blue borders: intermediate tactics
- Green borders: terminal (solved) nodes

### JSON (`to_json()`)
D3.js-compatible tree structure for interactive web visualization.

## Quick Start

```rust
use tpt_syntaxis_minimize::TacticProof;
use tpt_syntaxis_viz::ProofTree;

let proof = TacticProof::parse("theorem x : True := by\n  trivial");
let tree = ProofTree::from_tactic_proof(&proof);

println!("{}", tree.to_ascii());
println!("SVG: {} bytes", tree.to_svg().len());
println!("Nodes: {}, Depth: {}", tree.nodes.len(), tree.depth());
```

## Key Types

| Type | Description |
|------|-------------|
| `ProofTree` | Complete proof tree with nodes and metadata |
| `ProofTreeNode` | Single node: tactic, goals, children, terminal flag |
| `ProofMetadata` | Tree stats: theorem name, steps, depth, branching factor |

## License

MIT OR Apache-2.0
