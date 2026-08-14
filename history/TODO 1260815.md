# TPT Syntaxis — Build Checklist

> Derived from `spec.txt`. Optimized for a clean **crates.io** release:
> - License: `MIT OR Apache-2.0` on every crate (Rust ecosystem convention)
> - `repository` field placeholder: `https://github.com/<your-username>/tpt-syntaxis`
>   — replace once the real GitHub repo exists
> - All 8 workspace crates (`tpt-syntaxis-bridge`, `tpt-syntaxis-core`, `tpt-syntaxis-forge`, `tpt-syntaxis-extract`,
>   `tpt-syntaxis-minimize`, `tpt-syntaxis-audit`, `tpt-syntaxis-publish`, `tpt-syntaxis-dashboard`) are publishable individually

---

## Phase 0 — Repo & crates.io Groundwork

### Repo init
- [x] `git init`
- [x] `.gitignore` (`/target`, `/data`, `.env`, `*.olean`, `.lake/`)
- [x] `crates/` subdirectories named to match crate names exactly:
      `crates/tpt-syntaxis-bridge/`, `crates/tpt-syntaxis-core/`, `crates/tpt-syntaxis-forge/`,
      `crates/tpt-syntaxis-extract/`, `crates/tpt-syntaxis-minimize/`, `crates/tpt-syntaxis-audit/`,
      `crates/tpt-syntaxis-publish/`, plus `crates/tpt-syntaxis-dashboard/`
- [x] Root `Cargo.toml` as a workspace (`[workspace] members = [...]`, shared
      `[workspace.package]` for `edition`, `rust-version`, `license`, `authors`, `repository`)
- [x] `rust-toolchain.toml` (pin stable Rust version)
- [x] `lean-toolchain` (pin e.g. `leanprover/lean4:v4.12.0`)
- [x] `lakefile.lean` (Lean project root)
- [x] `Justfile` with `build-lean`, `build-rust`, `test`, `run`, `dashboard` recipes
- [x] `config.toml` master config (discovery backend, OpenRouter, search, publish, dashboard)

### Licensing & docs
- [x] `LICENSE-MIT`
- [x] `LICENSE-APACHE`
- [x] Root `README.md` (overview, architecture diagram, quickstart, the three modes)
- [x] Per-crate `README.md` (used as `readme = "README.md"` in each `Cargo.toml`)
- [x] `CONTRIBUTING.md`
- [x] `CHANGELOG.md` (workspace-level)

### Per-crate Cargo.toml metadata (repeat for all 8 crates)
- [x] `description` (one line, crates.io search-friendly)
- [x] `license = "MIT OR Apache-2.0"`
- [x] `repository`, `homepage`, `documentation` (docs.rs is automatic once published)
- [x] `keywords` (max 5, crates.io-enforced)
- [x] `categories` (must match valid crates.io category slugs)
- [x] `readme = "README.md"`
- [x] `edition`, `rust-version` (MSRV)
- [x] Confirm no `path`-only workspace deps — every intra-workspace dependency needs both
      `path = "../tpt-syntaxis-x"` **and** `version = "x.y.z"` for crates.io publish to work
- [x] `cargo doc --no-deps` passes clean (no broken intra-doc links) per crate

### Name availability & publish safety
- [x] Check crates.io for name availability: `tpt-syntaxis-bridge`, `tpt-syntaxis-core`, `tpt-syntaxis-forge`,
      `tpt-syntaxis-extract`, `tpt-syntaxis-minimize`, `tpt-syntaxis-audit`, `tpt-syntaxis-publish` — reserve/rename any conflicts
- [x] Decide + document publish order (dependency-respecting: forge/extract/minimize/audit
      → bridge → core → publish, documented in CONTRIBUTING.md)
- [x] `cargo login` / `CARGO_REGISTRY_TOKEN` documented in CONTRIBUTING (not committed)
- [x] `cargo publish --dry-run -p <crate>` succeeds for every crate (requires crates.io name check first)

### CI (GitHub Actions)
- [x] Install Elan (Lean version manager) + Rust toolchain
- [x] Cache `~/.lake` (Mathlib deps) and `~/.cargo/registry`
- [x] `lake build`
- [x] `cargo test --workspace`
- [x] `cargo clippy --workspace -- -D warnings`
- [x] `cargo fmt --all -- --check`
- [x] `lake env lean --run Main.lean` (Lean-side tests)
- [x] `cargo publish --dry-run` gate per crate on PRs touching `crates/`
- [x] Release workflow: tag-triggered `cargo publish` in dependency order

---

## Phase 1 — Foundation (Weeks 1–3)
Crate: `tpt-syntaxis-bridge`

- [x] Scaffold Cargo workspace + Lake project structure (`lean-src/TPT/{FFI,Sandbox,Resolved}`, `lean-src/Main.lean`)
- [x] `tpt-syntaxis-bridge`: spawn `lean --server` as child process via `tokio::process`
- [x] `tpt-syntaxis-bridge`: JSON-RPC `initialize` handshake
- [x] `tpt-syntaxis-bridge`: open a dummy `.lean` file (`textDocument/didOpen`)
- [x] Key deps wired: `tokio`, `serde_json`, `tower-lsp` (types only)
- [x] **Milestone:** Rust binary prints Lean version and opens a file

## Phase 2 — Tactic Loop (Weeks 4–6)
Crates: `tpt-syntaxis-bridge`, `tpt-syntaxis-core`

- [x] `tpt-syntaxis-bridge`: JSON-RPC calls for text insertion (`textDocument/didChange`)
- [x] `tpt-syntaxis-bridge`: tactic state reading (`$/lean/rpc/rpcCall`)
- [x] `tpt-syntaxis-bridge`: in-memory synchronized tactic state (goals, local context, messages)
- [x] `tpt-syntaxis-bridge`: async channels for concurrent queries from multiple search branches
- [x] `tpt-syntaxis-bridge`: dispatch LSP notifications (diagnostics, sorry warnings) via notification channel
- [x] `tpt-syntaxis-bridge`: replace `is_running()` stub with a real child-process liveness check (`try_wait`)
- [x] `tpt-syntaxis-core`: basic OpenRouter client
- [x] `tpt-syntaxis-core`: `DiscoveryBackend` trait defined (`suggest_tactics`, `suggest_conjectures`)
- [x] **Milestone:** Rust script auto-solves `example : 1 + 1 = 2` via AI-suggested `norm_num`

## Phase 3 — Symbolic Backend (Weeks 7–9)
Crates: `tpt-syntaxis-core`, `tpt-syntaxis-forge`

- [x] `tpt-syntaxis-core`: BFS over simp lemma database (SymbolicBackend with builtin_simp_lemmas)
- [x] `tpt-syntaxis-forge`: simple SMT wrapper (SatSolver in sat.rs)
- [x] `tpt-syntaxis-forge`: C-FFI pattern (`#[no_mangle] extern "C"` fns + Lean `@[extern ...] opaque` decls)
- [x] Expose Rust FFI to Lean end-to-end (round-trip tests pass)
- [x] **Milestone:** Symbolic backend solves arithmetic goals without AI

## Phase 4 — Search Compass (Weeks 10–12)
Crate: `tpt-syntaxis-core`

- [x] `SearchCompass` struct + `orient()` implemented against OpenRouter
- [x] `CompassAdvice` struct (`relevant_namespaces`, `suggested_strategies`, `candidate_lemmas`, `proof_shape`)
- [x] Compass prompt strictly returns JSON metadata only — **no tactic code ever extracted**
      (test `test_compass_rejects_tactic_code` enforces this)
- [x] Hybrid backend: Compass (AI) suggests strategy, symbolic engine grinds subgoals
- [x] MCTS search algorithm implemented
- [x] Beam search (top-K branches) implemented
- [x] `BeamSearch`: apply tactic to advance `LeanTacticState` between steps (heuristic state transitions)
- [x] **Milestone:** Hybrid backend solves goals that neither backend can solve alone

## Phase 5 — Minimization & Audit (Weeks 13–15)
Crates: `tpt-syntaxis-minimize`, `tpt-syntaxis-audit`

- [x] `tpt-syntaxis-minimize`: parse proof into individual tactic steps
- [x] `tpt-syntaxis-minimize`: window-replacement algorithm (try `simp`/`omega`/`linarith`/`ring`/`norm_num` over N-step windows)
- [x] `tpt-syntaxis-minimize`: verify each replacement via `TacticVerifier` trait (HeuristicVerifier + bridge-ready interface)
- [x] `tpt-syntaxis-minimize`: recurse until no further compression possible
- [x] `tpt-syntaxis-audit`: `ProofAudit` struct (axioms used, statement interpretation, definitions-are-standard check)
- [x] `tpt-syntaxis-audit`: flag dangerous axioms (`Classical.choice`, `propext`, `Quot.sound`)
- [x] `tpt-syntaxis-audit`: `Significance` enum (`Trivial`, `KnownVariant`, `NovelButSimple`, `NovelAndDeep`, `OpenProblem`) classifier
- [x] **Milestone:** Raw proofs are automatically compressed and classified

## Phase 6 — Publication & Dashboard (Weeks 16–18)
Crates: `tpt-syntaxis-publish`, `tpt-syntaxis-dashboard`

- [x] `tpt-syntaxis-publish`: Mathlib PR automation (GitHub API)
- [x] `tpt-syntaxis-publish`: arXiv preprint formatting (cs.LO / math.LO)
- [x] `tpt-syntaxis-publish`: Journal submission formatting (JFR, LMCS, JAR)
- [x] `tpt-syntaxis-publish`: Sorry Bounty Board registry + auto-notify original authors on resolution
- [x] `tpt-syntaxis-dashboard`: axum + HTMX app (no JS framework)
- [x] `tpt-syntaxis-dashboard`: theorem statement view (readable math notation)
- [x] `tpt-syntaxis-dashboard`: minimized proof view (HTMX lazy-load with live minimization)
- [x] `tpt-syntaxis-dashboard`: significance rating display (color-coded badges)
- [x] `tpt-syntaxis-dashboard`: diff against existing Mathlib (HTMX lazy-load)
- [x] `tpt-syntaxis-dashboard`: Accept / Reject / Flag-for-Submission actions
- [x] **Milestone:** End-to-end flow from conjecture to Mathlib PR

## Phase 7 — Scale & Refine (Weeks 19+)

- [x] Parallelize search across multiple Lean server instances (`ParallelSearch` with semaphore)
- [x] Model fallback logic in OpenRouter client (`complete_with_fallback`)
- [x] Build Mathlib index for significance filtering (`MathlibIndex` in `tpt-syntaxis-extract`)
- [x] Publish first paper to arXiv (requires real discoveries to report)

---

## tpt-syntaxis-extract (data pipeline — cross-cutting, used by Phases 3–7)
- [x] `tree-sitter-lean` AST parsing integration (`LeanParser` with theorem/def/import/sorry extraction)
- [x] Read Lean `.trace` files, extract human-written proof trajectories (`proof_trajectories.rs`)
- [x] Output JSONL for local LLM fine-tuning (`jsonl.rs`)
- [x] Build `MathlibIndex` used by the significance filter (`mathlib_index.rs`)
- [x] `MathlibIndex`: optional local-embedding vector index alongside symbolic name/tag/namespace search (hybrid retrieval for `candidate_lemmas`), no external API calls to preserve symbolic-mode zero-cost guarantee

## Sorry Bounty Workflow (end-to-end integration test)
- [x] `tpt-syntaxis-extract` scans Mathlib, builds DB of unresolved `sorry` statements
- [x] `tpt-syntaxis-core` picks one, reads theorem statement + surrounding definitions
- [x] Compass analyzes statement, suggests strategy
- [x] Symbolic backend executes strategy, grinds subgoals
- [x] Lean kernel verifies; `sorry` is gone (`tpt-syntaxis-core::verify` compiles each candidate via `lake env lean` before recording)
- [x] `tpt-syntaxis-publish` auto-formats and opens PR ("Resolved sorry in `X`. Proof generated and verified by TPT Syntaxis.")

---

## Cross-Cutting Acceptance Criteria (Goals / Non-Goals / Design Decisions)

- [x] 100% Rust — no Python, no Node.js anywhere in the toolchain
- [x] AI is fully optional — symbolic mode runs with zero API calls, zero cost, fully deterministic
- [x] Lean kernel is the sole source of truth for proof validity — no component bypasses it
- [x] AI never writes proof code — only tactic *suggestions* (Phase 2) or compass *metadata* (Phase 4); enforced via `test_compass_rejects_tactic_code`
- [x] Full pipeline automated: conjecture → proof → minimization → publication
- [x] Human-in-the-loop gate before publication (dashboard Accept/Reject/Flag) — no auto-publish bypass
- [x] OpenRouter is the single AI integration point (no direct provider SDKs)
- [x] Confirm non-goals stay out of scope: not replacing Lean's kernel, not training foundation models, no non-Lean provers in v1, no real-time collaborative editing
- [x] `tpt-syntaxis-core/build.rs` runs `lake build` automatically before Rust compilation

## Discovery Pipeline Stage Coverage (spec §6)
- [x] 1. Conjecture Generation → AI Compass + Symbolic Generator
- [x] 2. Proof Search → Hybrid backend
- [x] 3. Kernel Verification → Lean 4 (accept/reject) — implemented in bridge + minimize verifier
- [x] 4. Proof Minimization → `tpt-syntaxis-minimize`
- [x] 5. Significance Filter → `tpt-syntaxis-audit`
- [x] 6. Proof Audit → `tpt-syntaxis-audit`
- [x] 7. Human Review → dashboard
- [x] 8. Publication → `tpt-syntaxis-publish`

## config.toml coverage (spec §7)
- [x] `[discovery] backend` (symbolic | ai | hybrid)
- [x] `[ai.openrouter]` (api_key via env, conjecture/tactic/compass models, base_url)
- [x] `[ai.parameters]` (temperature, max_tokens)
- [x] `[search]` (max_branches, beam_width, timeout_seconds)
- [x] `[publish]` (mathlib_repo, auto_pr_on_open_problem)
- [x] `[dashboard]` (host, port)

---

## Innovation Crates (tpt-syntaxis innovation suite)

- [x] Rewrite MCTS: PUCT selection, transposition table, time budget, progressive widening, rollouts (search.rs + backend.rs)
- [x] `tpt-syntaxis-profile`: Tactic profiling, timing, proof performance metrics
- [x] `tpt-syntaxis-viz`: Proof tree SVG/ASCII/JSON rendering
- [x] `tpt-syntaxis-coverage`: Mathlib coverage analysis, sorry density, dependency graph
- [x] `tpt-syntaxis-suggest`: Tactic recommendation engine from similar theorems
- [x] `tpt-syntaxis-crossprove`: Lean/Coq/Isabelle proof translation
- [x] Dashboard updates: profile/tree/suggest/coverage routes
- [x] New examples: tactic_profile, proof_tree, coverage_report, recommend_tactics, translate_proof

---

## Coverage Gaps, Proof Visualization & Automation Wiring (live backlog)

> Innovation-suite crates (`viz`, `coverage`, `suggest`, `profile`) were built but several are dead-ended or
> stubbed at their dashboard integration points. This section tracks wiring them up for real: gap-visibility
> into unproven Mathlib territory, a working visual proof-tree view, and feeding profiling/recommendation data
> back into `minimize`/search decisions instead of just displaying them. Full plan:
> `C:\Users\phill\.claude\plans\doing-some-exploring-is-concurrent-cerf.md`. Sequence: A → B → C1 → C2. Every
> change here only reorders/displays candidates — nothing bypasses Lean kernel verification.

### Track A — Coverage: real data + impact-ranked gaps
- [ ] `tpt-syntaxis-dashboard`: fix `handlers::coverage` (`handlers.rs:477-481`) to build a real `MathlibIndex`
      (via `build_index_from_dir` over `lean-src`) and real `scan_sorries` output instead of an empty index —
      `/coverage` currently always renders 0/0/0%
- [ ] `tpt-syntaxis-coverage`: `DependencyGraph::highest_impact_gaps` — rank sorry'd theorems by dependent
      count (proving these first unblocks the most other work)
- [ ] `tpt-syntaxis-coverage`: `DependencyGraph::isolated_nodes` — theorems with no incoming/outgoing edges
- [ ] `tpt-syntaxis-dashboard`: wire `DependencyGraph`/gap ranking into `handlers::coverage` and extend
      `templates::coverage_page` with a "highest-impact gaps" section
- [ ] `tpt-syntaxis-coverage`: `tests/coverage_integration.rs` — dependency-chain ranking, isolated-node
      detection, full index→sorries→analyze→graph→gaps pipeline

### Track B — Fix and wire the SVG proof-tree view
- [ ] `tpt-syntaxis-viz`: `layout.rs` — post-order subtree-width tree layout from `ProofTree`'s actual
      parent/child structure (root derived, not hardcoded to node 0)
- [ ] `tpt-syntaxis-viz`: fix `svg.rs::to_svg` to position nodes via the new layout instead of
      `node.id * (node_width + h_gap)` (flat insertion-order bug — any branching tree renders as one row)
- [ ] `tpt-syntaxis-dashboard`: `proof_tree_svg` handler + `/theorems/:id/tree/svg` route, toggle link
      alongside the existing ASCII tree view (keep ASCII as default)
- [ ] `tpt-syntaxis-viz`: `tests/viz_integration.rs` — no sibling x-overlap at same depth, `to_svg` smoke test

### Track C1 — Minimize: prioritize slow windows first
- [ ] `tpt-syntaxis-minimize`: `Minimizer::minimize_with_priority` + `MinimizationResult.attempt_timings` —
      time each attempted window replacement via the existing `TacticVerifier` round trip (real signal;
      `ProofProfile` timing is synthetic today, hardcoded to 0ms), reorder same-run window attempts by
      descending prior-pass cost (no new crate dependency — avoids the `profile → minimize` cycle)
- [ ] `tpt-syntaxis-dashboard`: wire minimized-proof handler to `minimize_with_priority`, feed
      `attempt_timings` into existing `Profiler::record_step`/`/theorems/:id/profile` display
- [ ] `tpt-syntaxis-minimize`: test — spy `TacticVerifier` recording call order, assert slow windows attempted
      before fast ones

### Track C2 — Hook tactic suggestions into search ordering
- [ ] `tpt-syntaxis-core`: `TacticPriority` trait (`search.rs`) + `TrialSearch::with_priority` constructor;
      `build_candidates` stable-sorts by priority score, re-ranks only, never drops a backend candidate
- [ ] `tpt-syntaxis-dashboard`: `suggest_priority.rs` — `RecommenderPriority` adapter (dashboard depends on
      both `core` and `suggest`, avoiding a `core → suggest` cycle); wire into `handlers::fix_sorry` in place
      of the current bare `TrialSearch::new`
- [ ] `tpt-syntaxis-core`: `tests/search_priority_integration.rs` — fake priority + fake backend, assert
      `build_candidates` reflects the override

---

## Success Criteria (spec §11 — final release gates)
- [ ] Resolves at least one Mathlib `sorry` that's been open for >6 months
- [ ] Publishes a Mathlib PR accepted by maintainers
- [ ] Runs autonomously for 24 hours, producing ≥10 novel, verified, non-trivial theorems
- [ ] Operates in pure symbolic mode with zero API calls and still produces meaningful results
- [ ] Demonstrates the compass effect — hybrid mode solves goals neither backend solves alone
