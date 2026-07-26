# tpt-syntaxis-profile

Tactic profiling, timing, and proof performance metrics for TPT Syntaxis.

## Overview

`tpt-syntaxis-profile` instruments proof search and minimization to track tactic execution times, success rates, and performance bottlenecks. It provides per-proof and aggregate statistics for optimizing the discovery engine.

## Key Types

| Type | Description |
|------|-------------|
| `Profiler` | Collects per-step timing and goal data during proof search |
| `ProofProfile` | Aggregated profile for a single proof: timing, frequency, success rate |
| `TacticStepProfile` | Per-step data: tactic name, execution time, goals before/after, success |
| `TacticStats` | Aggregate stats for a tactic across multiple proofs |
| `ProofStatsReport` | Cross-proof aggregate statistics |

## Quick Start

```rust
use tpt_syntaxis_profile::{Profiler, ProofStatsReport};

// Profile a proof
let mut profiler = Profiler::new("add_zero");
profiler.record_step("simp [Nat.add_zero]", 10.5, 1, 0, true);
profiler.record_step("done", 0.1, 0, 0, true);

let profile = profiler.build_profile();
println!("Total time: {:.1}ms", profile.total_time_ms);
println!("Success rate: {:.0}%", profile.success_rate() * 100.0);
println!("Slowest: {}", profile.slowest_steps(1)[0].tactic);

// Aggregate across proofs
let report = ProofStatsReport::from_profiles(vec![profile]);
println!("Unique tactics: {}", report.tactic_stats.len());
```

## Features

- **Per-step timing**: Record execution time for each tactic application
- **Goal tracking**: Track goals before/after each step
- **Success rate**: Compute success rate per tactic and per proof
- **Bottleneck detection**: Find slowest steps for optimization
- **Aggregate statistics**: Cross-proof tactic frequency and performance
- **JSON serialization**: Full round-trip for persistence and analysis

## License

MIT OR Apache-2.0
