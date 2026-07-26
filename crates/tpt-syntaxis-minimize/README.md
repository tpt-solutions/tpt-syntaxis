# tpt-syntaxis-minimize

Proof compression for TPT Syntaxis — parse, window-replace, and verify tactic proofs.

## Overview

`tpt-syntaxis-minimize` takes raw, often verbose proofs discovered by the search engine and compresses them to their most elegant form. It uses a window-replacement algorithm that tries powerful tactics over N-step windows, verifying each replacement via a `TacticVerifier` trait.

## Algorithm

1. **Parse** the proof into individual tactic steps
2. **Slide** a window of size 1–5 over consecutive steps
3. **Replace** each window with a single power tactic (`simp`, `omega`, `linarith`, `ring`, `norm_num`)
4. **Verify** the replacement via `TacticVerifier` (heuristic or Lean bridge)
5. **Recurse** until no further compression is possible

## Key Types

| Type | Description |
|------|-------------|
| `TacticProof` | Parsed proof with theorem name, statement, and tactic steps |
| `TacticStep` | Single tactic application: text, line number, opening flag |
| `Minimizer` | The compression engine with configurable window sizes |
| `MinimizationResult` | Compression statistics and minimized proof |
| `TacticVerifier` | Trait for verifying tactic replacements (heuristic or kernel-backed) |
| `HeuristicVerifier` | Default verifier using power-tactic heuristics |

## Quick Start

```rust
use tpt_syntaxis_minimize::{TacticProof, Minimizer};

let code = r#"theorem add_zero (a : Nat) : a + 0 = a := by
  have h : a + 0 = a := by simp [Nat.add_zero]
  exact h
  done"#;

let proof = TacticProof::parse(code);
let minimizer = Minimizer::new();
let result = minimizer.minimize(&proof)?;

println!("Original: {} steps", result.original_steps);
println!("Minimized: {} steps", result.minimized_steps);
println!("Compression: {:.0}%", (1.0 - result.compression_ratio) * 100.0);
println!("\n{}", result.compressed_proof.to_lean());
```

## Bridge Integration

For kernel-verified compression, implement `TacticVerifier` with a real Lean server:

```rust
use tpt_syntaxis_minimize::TacticVerifier;

struct LeanVerifier { /* bridge connection */ }

#[async_trait]
impl TacticVerifier for LeanVerifier {
    async fn verify(&self, statement: &str, tactic: &str) -> bool {
        // Send tactic to Lean server, check if it succeeds
    }
}
```

## License

MIT OR Apache-2.0
