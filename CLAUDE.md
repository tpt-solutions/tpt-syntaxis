# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

TPT Syntaxis is an AI-optional mathematical discovery engine: a Rust workspace + a Lean 4 library, combining
symbolic/heuristic proof search with the Lean 4 kernel as the sole source of truth for correctness. AI (via
OpenRouter) can suggest tactics/conjectures but never writes trusted proof code — everything the AI proposes
must still pass the Lean kernel.

## Commands

Prerequisites: Rust 1.85+ (pinned in `rust-toolchain.toml`), Lean 4 v4.12+ via Elan (pinned in `lean-toolchain`),
`just` command runner, `OPENROUTER_API_KEY` for AI-backed modes.

```bash
just build          # lake build + cargo build --workspace
just build-rust      # cargo build --workspace only
just build-lean       # lake build only
just test            # cargo test --workspace
just test-lean        # lake env lean --run Main.lean
just clippy           # cargo clippy --workspace -- -D warnings
just fmt / just fmt-check
just run               # cargo run -p tpt-syntaxis-core --bin syntaxis
just dashboard          # cargo run -p tpt-syntaxis-dashboard --bin syntaxis-dashboard
just publish-dry-run
just clean              # cargo clean + lake clean
```

Single crate / single test:
```bash
cargo test -p tpt-syntaxis-minimize
cargo test -p tpt-syntaxis-audit --test audit_integration
cargo test -p tpt-syntaxis-core some_test_name -- --exact
```

Integration tests live under each crate's `tests/` directory (e.g. `crates/tpt-syntaxis-audit/tests/audit_integration.rs`,
`crates/tpt-syntaxis-core/tests/sorry_bounty_workflow.rs`).

Note: `tpt-syntaxis-core` has a `build.rs` that shells out to `lake build` before compiling Rust — a Lean/Elan
toolchain must be on `PATH` for `cargo build`/`cargo test` on that crate to succeed cleanly (it only emits a
`cargo:warning` on failure rather than hard-failing, but downstream FFI expectations may still break).

CI (`.github/workflows/ci.yml`) runs, in order: fmt check → clippy (`-D warnings`) → `cargo test --workspace` →
`lake build` + `lake env lean --run Main.lean` → publish dry-run (PRs only). Match this locally before pushing.

## Configuration

`config.toml` drives runtime behavior — discovery backend (`symbolic` | `ai` | `hybrid`), OpenRouter models,
search parameters (beam width, max branches, timeout), publish targets, and the dashboard host/port. AI mode
requires `OPENROUTER_API_KEY` in the environment (referenced as `${OPENROUTER_API_KEY}` in the config).

## Architecture

Pipeline: **Conjecture Generator (AI Compass) → Proof Search (symbolic + compass-guided) → Lean Kernel
Verification (absolute) → Minimize + Audit → Mathlib PR / Journal / arXiv publication**.

Three backend modes (`tpt-syntaxis-core::config::BackendMode`), selected via `config.toml` or CLI `--mode`:
- **Symbolic** — pure algorithmic search (BFS over simp lemmas, SAT/SMT), zero API cost.
- **AI** — LLM-driven tactic/conjecture generation via OpenRouter.
- **Hybrid** — AI `SearchCompass` guides MCTS; the symbolic engine still owns proof construction.

Regardless of mode, only the Lean kernel (invoked through `tpt-syntaxis-bridge`) determines whether a proof is
valid — this is a hard architectural rule, not just a convention (see `CONTRIBUTING.md`: "Lean kernel is the
sole source of truth for proof validity", "AI never writes proof code — only tactic suggestions or compass
metadata", "Human-in-the-loop gate before publication").

### Workspace crates and how they connect

- `tpt-syntaxis-bridge` — JSON-RPC/LSP interface to a spawned `lean` server process (`process.rs` spawns/manages
  it, `rpc.rs` is the JSON-RPC message layer, `state.rs` models `LeanTacticState`/`LeanGoal`/`LeanMessage`).
  Every other crate that needs kernel-verified state goes through here.
- `tpt-syntaxis-core` — the orchestrator. `orchestrator.rs::Orchestrator::run()` dispatches on `BackendMode` to
  `run_symbolic` / `run_ai` / `run_hybrid`; `search.rs` implements `BeamSearch`/`MctsSearch` over a
  `DiscoveryBackend` (`backend.rs`); `compass.rs::SearchCompass` wraps the OpenRouter client for AI-guided
  search; `parallel.rs::ParallelSearch` fans out search work; `openrouter.rs` is the raw OpenRouter HTTP client.
  Has a `build.rs` that runs `lake build` as a pre-step (see Commands note above).
- `tpt-syntaxis-forge` — native Rust math/FFI: `sat.rs` (SAT solver), `number_theory.rs`, `linalg.rs`, and
  `ffi.rs` exposing `#[no_mangle] extern "C"` entry points (e.g. `rust_sat_solve`) callable from Lean via C-FFI.
  Mirrored on the Lean side under `lean-src/TPT/FFI/`.
- `tpt-syntaxis-extract` — data pipeline for feeding search/AI: `mathlib_index.rs` + `vector_index.rs` (Mathlib
  theorem indexing/semantic search), `sorry_scanner.rs` (finds `sorry`s in Lean sources), `tree_sitter_lean.rs`
  (Lean parsing), `proof_trajectories.rs`, `jsonl.rs` (dataset I/O).
- `tpt-syntaxis-minimize` — proof compression (`minimize.rs::Minimizer`, `proof.rs::TacticProof`); reduces a
  found proof's tactic-step count while it must still verify.
- `tpt-syntaxis-audit` — axiom checking (`axiom_checker.rs`) and novelty/significance filtering
  (`significance.rs`) via `proof_audit.rs::Auditor`; gates whether a result is publish-worthy.
- `tpt-syntaxis-publish` — output formatting/submission: `mathlib_pr.rs`, `arxiv.rs`, `journal.rs`, and
  `sorry_bounty.rs::SorryBountyBoard` (tracks bounties for resolving Mathlib `sorry`s).
- `tpt-syntaxis-dashboard` — axum + HTMX web UI (`main.rs`, `handlers.rs`, `templates.rs`) for the
  human-in-the-loop review gate before anything gets published.
- `tpt-syntaxis-cli` — the `tpt` binary; thin command layer (`solve`, `search`, `minimize`, `audit`, `bounties`,
  `version`) over the other crates — a good reference for how the crates are meant to be composed.
- `tpt-syntaxis-coverage` — theorem/dependency coverage analysis (`analyzer.rs::CoverageAnalyzer`,
  `graph.rs::DependencyGraph`).
- `tpt-syntaxis-suggest` — tactic recommendation (`recommender.rs::Recommender`, `patterns.rs`), distinct from
  the AI compass — pattern/heuristic-based, not LLM-based.
- `tpt-syntaxis-viz` — proof tree visualization, ASCII and SVG renderers (`tree.rs`, `ascii.rs`, `svg.rs`).
- `tpt-syntaxis-profile` — tactic/proof performance profiling (`profiler.rs::Profiler`, `stats.rs`).
- `tpt-syntaxis-crossprove` — translates proofs/tactics to other provers (`translator.rs::CrossProver`,
  `tactics.rs::TacticTranslator`).

### Lean side

`lean-src/TPT/` mirrors the Rust FFI boundary: `FFI/Init.lean` and `FFI/Test.lean` declare the Lean-side
bindings to `tpt-syntaxis-forge`'s `extern "C"` functions; `Resolved/` and `Sandbox/` hold proved vs.
in-progress theorem files. `lakefile.lean` builds `lean-src` as the `TPTSyntaxis` package (root module `TPT`).
`Main.lean` is the entry point run by `just test-lean` / CI's Lean job.

## Code style (from CONTRIBUTING.md)

- `cargo fmt --all` and `cargo clippy --workspace -- -D warnings` are enforced in CI — run both before pushing.
- No comments unless the WHY is non-obvious.
- 100% Rust — no Python, no Node.js.
- crates.io publish order matters (dependency order): forge → extract → minimize → audit → bridge → core →
  publish (see `Justfile`'s `publish-dry-run` and `CONTRIBUTING.md`).
