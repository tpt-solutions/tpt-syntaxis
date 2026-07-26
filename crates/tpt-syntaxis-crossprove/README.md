# tpt-syntaxis-crossprove

Cross-prover proof translation for TPT Syntaxis — Lean 4 ↔ Coq ↔ Isabelle.

## Overview

`tpt-syntaxis-crossprove` translates proofs and tactics between Lean 4, Coq, and Isabelle. This enables cross-prover validation: a proof found by TPT Syntaxis can be translated to another prover for independent verification.

## Supported Translations

| From | To | Confidence | Notes |
|------|----|------------|-------|
| Lean 4 | Coq | 80% | Tactic mapping + theorem syntax |
| Lean 4 | Isabelle | 70% | Approximate — Isabelle has different foundations |
| Coq | Lean 4 | 75% | Reverse translation |
| Coq | Isabelle | 50% | Approximate |
| Isabelle | Lean 4 | 60% | Approximate |
| Isabelle | Coq | 50% | Approximate |

## Tactic Mapping

| Lean | Coq | Isabelle |
|------|-----|----------|
| `simp` | `simpl` | `simp` |
| `norm_num` | `lia` | `arith` |
| `ring` | `ring` | `algebra` |
| `omega` | `lia` | `arith` |
| `aesop` | `auto` | `auto` |
| `constructor` | `split` | `rule_tac conjI` |
| `intro` | `intros` | `rule impI` |
| `exact` | `exact` | `assumption` |
| `sorry` | `admit` | `sorry` |

## Quick Start

```rust
use tpt_syntaxis_crossprove::{CrossProver, Prover};

let crossprover = CrossProver::new();

let lean_proof = r#"theorem add_comm (a b : Nat) : a + b = b + a := by
  simp [Nat.add_comm]"#;

// Lean → Coq
let coq = crossprover.translate(lean_proof, &Prover::Lean4, &Prover::Coq);
println!("Confidence: {:.0}%", coq.confidence * 100.0);
println!("{}", coq.translated_code);

// Lean → Isabelle
let isa = crossprover.translate(lean_proof, &Prover::Lean4, &Prover::Isabelle);
println!("{}", isa.translated_code);
```

## Safety

Translations are approximate and should be verified by the target prover. The `warnings` field in `TranslationResult` flags known limitations.

## License

MIT OR Apache-2.0
