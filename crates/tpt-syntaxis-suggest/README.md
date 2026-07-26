# tpt-syntaxis-suggest

Tactic recommendation engine for TPT Syntaxis — suggests tactics based on similar theorems and goal patterns.

## Overview

`tpt-syntaxis-suggest` analyzes the current proof state and recommends tactics by combining:
1. **Goal pattern analysis** — detecting arithmetic, ordering, equality, algebraic structure
2. **Similar theorem lookup** — finding proven theorems with similar statements via hybrid search
3. **Tactic inference** — extracting tactic patterns from similar theorems' proof contexts

## Key Types

| Type | Description |
|------|-------------|
| `Recommender` | Main entry point — builds recommendations from index + context |
| `Recommendation` | Single recommendation: tactic, confidence, reason, similar theorems |
| `RecommendationContext` | Current proof state: goal, hypotheses, proof so far |
| `GoalPattern` | Detected pattern: arithmetic, ordering, equality, logic, etc. |

## Goal Patterns

| Pattern | Detected When | Suggested Tactics |
|---------|---------------|-------------------|
| Arithmetic | `+`, `*`, `-`, `/` in goal | `norm_num`, `ring` |
| Ordering | `≤`, `≥`, `<`, `>` in goal | `omega`, `linarith` |
| Equality | `=` in goal | `simp`, `refl` |
| Algebraic | `group`, `ring`, `field` in goal | `simp`, `ring` |
| List | `list`, `array`, `map` in goal | `simp`, `induction` |
| Logic | `and`, `or`, `not`, `∀`, `∃` in goal | `constructor`, `intro` |

## Quick Start

```rust
use tpt_syntaxis_suggest::{Recommender, RecommendationContext};
use tpt_syntaxis_extract::{MathlibIndex, IndexEntry};

let mut index = MathlibIndex::new();
index.add_entry(IndexEntry {
    name: "Nat.add_comm".to_string(),
    file: "test.lean".to_string(),
    line: 0,
    statement: "theorem Nat.add_comm (a b : Nat) : a + b = b + a".to_string(),
    imports: vec![],
    tags: vec!["fundamental".to_string()],
});
index.build_vector_index();

let recommender = Recommender::new(&index);
let ctx = RecommendationContext {
    goal_target: "a + b = b + a".to_string(),
    hypothesis: vec![],
    current_proof: vec![],
};

let recs = recommender.recommend(&ctx, 5);
for rec in &recs {
    println!("{} ({:.0}%) — {}", rec.tactic, rec.confidence * 100.0, rec.reason);
}
```

## License

MIT OR Apache-2.0
