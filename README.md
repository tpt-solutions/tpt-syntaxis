# TPT Syntaxis

**AI-optional, 100% Rust mathematical discovery engine** powered by Lean 4.

TPT Syntaxis combines formal verification (Lean 4 kernel) with high-performance Rust computation and heuristic AI search to automatically discover, verify, minimize, and publish novel mathematical theorems.

## Architecture

```
┌──────────────────────────────────────────────────────────────┐
│                        TPT Syntaxis                          │
├──────────────────────────────────────────────────────────────┤
│                                                              │
│  ┌──────────────┐    ┌──────────────┐    ┌──────────────┐   │
│  │  Conjecture   │───▶│ Proof Search │───▶│ Lean Kernel  │   │
│  │  Generator    │    │ (Symbolic +  │    │ Verification │   │
│  │  (AI Compass) │    │  Compass)    │    │ (Absolute)   │   │
│  └──────────────┘    └──────────────┘    └──────┬───────┘   │
│         ▲                                        │          │
│         │          ┌──────────────┐    ┌─────────▼────────┐ │
│         └──────────│  Mathlib PR  │◀───│ Minimize + Audit │ │
│                    │  / Journal   │    └──────────────────┘ │
│                    └──────────────┘                          │
└──────────────────────────────────────────────────────────────┘
```

## Three Modes

| Mode | Description | Cost |
|------|-------------|------|
| **Symbolic** | Pure algorithmic search, BFS over simp lemmas, SMT solvers | Zero |
| **AI** | LLM-driven tactic/conjecture generation via OpenRouter | API cost |
| **Hybrid** | AI compass guides search; symbolic engine proves | API cost |

## Quickstart

```bash
# Install prerequisites
# Rust 1.82+, Lean 4 v4.12+ (via Elan), Just command runner

# Build everything
just build

# Run in symbolic mode (zero API cost)
just run

# Run the review dashboard
just dashboard
```

## Configuration

Edit `config.toml` to configure the discovery backend, AI models, search parameters, and publication settings.

```toml
[discovery]
backend = "hybrid"  # "symbolic" | "ai" | "hybrid"

[ai.openrouter]
api_key = "${OPENROUTER_API_KEY}"
compass_model = "deepseek/deepseek-r1"
```

## Workspace Crates

| Crate | Purpose |
|-------|---------|
| `tpt-syntaxis-bridge` | Lean 4 LSP/JSON-RPC interface |
| `tpt-syntaxis-core` | Orchestrator, Search Compass, algorithms |
| `tpt-syntaxis-forge` | Rust math FFI (SMT, linear algebra) |
| `tpt-syntaxis-extract` | Data pipeline, Mathlib extraction |
| `tpt-syntaxis-minimize` | Proof compression |
| `tpt-syntaxis-audit` | Axiom checking, significance filtering |
| `tpt-syntaxis-publish` | Mathlib PRs, arXiv, journal formatting |
| `tpt-syntaxis-dashboard` | Web review UI (axum + HTMX) |

## License

MIT OR Apache-2.0
