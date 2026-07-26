# tpt-syntaxis-audit

Proof auditing for TPT Syntaxis — axiom checking, significance filtering, and classification.

## Overview

`tpt-syntaxis-audit` verifies that discovered proofs are safe, standard, and significant. It checks for dangerous axioms, classifies mathematical novelty, and produces audit reports that gate whether a discovery is published.

## Modules

### Axiom Checker (`axiom_checker.rs`)
- Flags dangerous axioms: `Classical.choice`, `propext`, `Quot.sound`, `sorry`
- Determines constructiveness (no dangerous axioms = constructive)
- Produces per-axiom warnings with human-readable descriptions

### Significance Classifier (`significance.rs`)
- Five-tier classification: `Trivial`, `KnownVariant`, `NovelButSimple`, `NovelAndDeep`, `OpenProblem`
- Heuristic based on proof depth, tactic type, and sorry resolution status

### Proof Auditor (`proof_audit.rs`)
- Orchestrates axiom check + significance classification + definition standardness check
- Produces `AuditResult` with pass/fail and issue list

## Significance Tiers

| Tier | Criteria | Example |
|------|----------|---------|
| `Trivial` | ≤ 2 proof steps | `simp [Nat.add_zero]` |
| `KnownVariant` | Slight rewording of existing theorem | Reversed argument order |
| `NovelButSimple` | New, but follows from known results | `a + 0 = a` via `ring` |
| `NovelAndDeep` | New, required non-obvious strategy | Multi-step induction proof |
| `OpenProblem` | Resolved a known `sorry` in Mathlib |填补 a gap in Mathlib |

## Quick Start

```rust
use tpt_syntaxis_audit::{Auditor, Significance};

let auditor = Auditor::new();
let result = auditor.audit(
    "add_zero",
    "theorem add_zero (a : Nat) : a + 0 = a",
    "simp [Nat.add_zero]",
    &["Nat.add_zero".to_string()],
    1,    // proof steps
    false, // is_sorry_resolution
    true,  // is_kernel_verified
);

assert!(result.passed);
assert_eq!(result.audit.significance, Significance::Trivial);
assert!(result.audit.axiom_report.is_constructive);
```

## License

MIT OR Apache-2.0
