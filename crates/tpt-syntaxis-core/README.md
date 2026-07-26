# tpt-syntaxis-core

The brain of TPT Syntaxis — orchestrator, search compass, and production-grade search algorithms.

## Overview

`tpt-syntaxis-core` houses the central intelligence of the mathematical discovery engine:

- **DiscoveryBackend trait**: Abstraction for tactic suggestion engines (symbolic, AI, hybrid)
- **Production MCTS**: PUCT selection, transposition tables, time budgets, progressive widening, heuristic rollouts
- **Beam Search**: Top-K branch exploration with heuristic scoring
- **SearchCompass**: AI-guided strategy advisor returning JSON metadata (never tactic code)
- **OpenRouter client**: LLM integration with automatic model fallback
- **ParallelSearch**: Semaphore-bounded concurrent search across multiple instances
- **Orchestrator**: End-to-end pipeline from config to discovered proofs

## Architecture

```
┌─────────────────────────────────────────────┐
│               Orchestrator                    │
│  Config → Mode Selection → Search → Results  │
├─────────────────────────────────────────────┤
│  SearchCompass         DiscoveryBackend      │
│  (AI strategy)         (tactic suggestions)  │
├─────────────────────────────────────────────┤
│  MctsSearch            BeamSearch            │
│  (PUCT + transpos.)    (top-K branches)      │
└─────────────────────────────────────────────┘
```

## MCTS Features

The MCTS implementation includes state-of-the-art features:

| Feature | Description |
|---------|-------------|
| **PUCT Selection** | `Q + c_puct * p * sqrt(N) / (1+n)` — favors high-priority actions |
| **Transposition Table** | HashMap deduplication of identical goal states |
| **Time Budget** | Wall-clock timeout with early termination |
| **Progressive Widening** | Adaptive branching factor (2 → max as visits grow) |
| **Heuristic Rollouts** | Short playouts from leaf nodes for real reward signals |
| **Best Path Extraction** | Follow most-visited children for optimal proof reconstruction |

## Quick Start

```rust
use tpt_syntaxis_core::{Config, Orchestrator};

let config = Config::load("config.toml")?.expand_env();
let orchestrator = Orchestrator::new(config).await?;
orchestrator.run().await?;
```

## Backend Modes

| Mode | Description | Cost |
|------|-------------|------|
| `Symbolic` | Pure algorithmic search, BFS over simp lemmas, SMT solvers | Zero |
| `Ai` | LLM-driven tactic/conjecture generation via OpenRouter | API cost |
| `Hybrid` | AI compass guides search; symbolic engine proves | API cost |

## Key Types

| Type | Description |
|------|-------------|
| `DiscoveryBackend` | Trait for tactic suggestion engines with value estimation and policy |
| `MctsSearch` | Production MCTS with PUCT, transposition table, rollouts |
| `BeamSearch` | Top-K branch exploration |
| `SearchCompass` | AI strategy advisor (returns JSON metadata, never tactic code) |
| `CompassAdvice` | Structured strategy advice: namespaces, lemmas, proof shape |
| `OpenRouterClient` | LLM client with automatic model fallback |
| `MctsConfig` | MCTS configuration: iterations, time budget, c_puct, rollout depth |

## License

MIT OR Apache-2.0
