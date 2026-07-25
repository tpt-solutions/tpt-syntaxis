# TPT Syntaxis — Build Checklist

> Derived from `spec.txt`. Optimized for a clean **crates.io** release:
> - License: `MIT OR Apache-2.0` on every crate (Rust ecosystem convention)
> - `repository` field placeholder: `https://github.com/<your-username>/tpt-syntaxis`
>   — replace once the real GitHub repo exists
> - All 7 workspace crates (`tpt-syntaxis-bridge`, `tpt-syntaxis-core`, `tpt-syntaxis-forge`, `tpt-syntaxis-extract`,
>   `tpt-syntaxis-minimize`, `tpt-syntaxis-audit`, `tpt-syntaxis-publish`) are published individually to crates.io

---

## Phase 0 — Repo & crates.io Groundwork

### Repo init
- [ ] `git init`
- [ ] `.gitignore` (`/target`, `/data`, `.env`, `*.olean`, `.lake/`)
- [ ] `crates/` subdirectories named to match crate names exactly:
      `crates/tpt-syntaxis-bridge/`, `crates/tpt-syntaxis-core/`, `crates/tpt-syntaxis-forge/`,
      `crates/tpt-syntaxis-extract/`, `crates/tpt-syntaxis-minimize/`, `crates/tpt-syntaxis-audit/`,
      `crates/tpt-syntaxis-publish/`, plus `tpt-syntaxis-dashboard/` at the repo root
- [ ] Root `Cargo.toml` as a workspace (`[workspace] members = [...]`, shared
      `[workspace.package]` for `edition`, `rust-version`, `license`, `authors`, `repository`)
- [ ] `rust-toolchain.toml` (pin stable Rust version)
- [ ] `lean-toolchain` (pin e.g. `leanprover/lean4:v4.12.0`)
- [ ] `lakefile.lean` (Lean project root)
- [ ] `Justfile` with `build-lean`, `build-rust`, `test`, `run`, `tpt-syntaxis-dashboard` recipes
- [ ] `config.toml` master config (discovery backend, OpenRouter, search, publish, dashboard)

### Licensing & docs
- [ ] `LICENSE-MIT`
- [ ] `LICENSE-APACHE`
- [ ] Root `README.md` (overview, architecture diagram, quickstart, the three modes)
- [ ] Per-crate `README.md` (used as `readme = "README.md"` in each `Cargo.toml`)
- [ ] `CONTRIBUTING.md`
- [ ] `CHANGELOG.md` per crate (or workspace-level, per convention chosen)

### Per-crate Cargo.toml metadata (repeat for all 7 crates)
- [ ] `description` (one line, crates.io search-friendly)
- [ ] `license = "MIT OR Apache-2.0"`
- [ ] `repository`, `homepage`, `documentation` (docs.rs is automatic once published)
- [ ] `keywords` (max 5, crates.io-enforced)
- [ ] `categories` (must match valid crates.io category slugs)
- [ ] `readme = "README.md"`
- [ ] `edition`, `rust-version` (MSRV)
- [ ] Confirm no `path`-only workspace deps — every intra-workspace dependency needs both
      `path = "../tpt-syntaxis-x"` **and** `version = "x.y.z"` for crates.io publish to work
- [ ] `cargo doc --no-deps` passes clean (no broken intra-doc links) per crate

### Name availability & publish safety
- [ ] Check crates.io for name availability: `tpt-syntaxis-bridge`, `tpt-syntaxis-core`, `tpt-syntaxis-forge`,
      `tpt-syntaxis-extract`, `tpt-syntaxis-minimize`, `tpt-syntaxis-audit`, `tpt-syntaxis-publish` — reserve/rename any conflicts
- [ ] Decide + document publish order (dependency-respecting: forge/extract/minimize/audit
      → bridge → core → publish, or whatever the actual dep graph requires)
- [ ] `cargo login` / `CARGO_REGISTRY_TOKEN` documented in CONTRIBUTING (not committed)
- [ ] `cargo publish --dry-run -p <crate>` succeeds for every crate

### CI (GitHub Actions)
- [ ] Install Elan (Lean version manager) + Rust toolchain
- [ ] Cache `~/.lake` (Mathlib deps) and `~/.cargo/registry`
- [ ] `lake build`
- [ ] `cargo test --workspace`
- [ ] `cargo clippy --workspace -- -D warnings`
- [ ] `cargo fmt --all -- --check`
- [ ] `lake env lean --run Main.lean` (Lean-side tests)
- [ ] `cargo publish --dry-run` gate per crate on PRs touching `crates/`
- [ ] Release workflow: tag-triggered `cargo publish` in dependency order

---

## Phase 1 — Foundation (Weeks 1–3)
Crate: `tpt-syntaxis-bridge`

- [ ] Scaffold Cargo workspace + Lake project structure (`lean-src/TPT/{FFI,Sandbox,Resolved}`, `lean-src/Main.lean`)
- [ ] `tpt-syntaxis-bridge`: spawn `lean --server` as child process via `tokio::process`
- [ ] `tpt-syntaxis-bridge`: JSON-RPC `initialize` handshake
- [ ] `tpt-syntaxis-bridge`: open a dummy `.lean` file (`textDocument/didOpen`)
- [ ] Key deps wired: `tokio`, `serde_json`, `tower-lsp` (types only)
- [ ] **Milestone:** Rust binary prints Lean version and opens a file

## Phase 2 — Tactic Loop (Weeks 4–6)
Crates: `tpt-syntaxis-bridge`, `tpt-syntaxis-core`

- [ ] `tpt-syntaxis-bridge`: JSON-RPC calls for text insertion (`textDocument/didChange`)
- [ ] `tpt-syntaxis-bridge`: tactic state reading (`$/lean/rpc/rpcCall`)
- [ ] `tpt-syntaxis-bridge`: in-memory synchronized tactic state (goals, local context, messages)
- [ ] `tpt-syntaxis-bridge`: async channels for concurrent queries from multiple search branches
- [ ] `tpt-syntaxis-bridge`: dispatch LSP notifications (diagnostics, sorry warnings) instead of discarding them
- [ ] `tpt-syntaxis-bridge`: replace `is_running()` stub with a real child-process liveness check
- [ ] `tpt-syntaxis-core`: basic OpenRouter client
- [ ] `tpt-syntaxis-core`: `DiscoveryBackend` trait defined (`suggest_tactics`, `suggest_conjectures`)
- [ ] **Milestone:** Rust script auto-solves `example : 1 + 1 = 2` via AI-suggested `norm_num`

## Phase 3 — Symbolic Backend (Weeks 7–9)
Crates: `tpt-syntaxis-core`, `tpt-syntaxis-forge`

- [ ] `tpt-syntaxis-core`: BFS over simp lemma database
- [ ] `tpt-syntaxis-forge`: simple SMT wrapper (`cadical` or `z3`)
- [ ] `tpt-syntaxis-forge`: C-FFI pattern (`#[no_mangle] extern "C"` fns + Lean `@[extern ...] opaque` decls)
- [ ] Expose Rust FFI to Lean end-to-end (round-trip a call)
- [ ] **Milestone:** Symbolic backend solves arithmetic goals without AI

## Phase 4 — Search Compass (Weeks 10–12)
Crate: `tpt-syntaxis-core`

- [ ] `SearchCompass` struct + `orient()` implemented against OpenRouter
- [ ] `CompassAdvice` struct (`relevant_namespaces`, `suggested_strategies`, `candidate_lemmas`, `proof_shape`)
- [ ] Compass prompt strictly returns JSON metadata only — **no tactic code ever extracted**
      (acceptance criterion, not just a comment — add a test that rejects non-JSON/tactic-shaped output)
- [ ] Hybrid backend: Compass (AI) suggests strategy, symbolic engine grinds subgoals
- [ ] MCTS search algorithm implemented
- [ ] Beam search (top-K branches) implemented
- [ ] `BeamSearch`: apply tactic to advance `LeanTacticState` between steps (currently a no-op clone)
- [ ] **Milestone:** Hybrid backend solves goals that neither backend can solve alone

## Phase 5 — Minimization & Audit (Weeks 13–15)
Crates: `tpt-syntaxis-minimize`, `tpt-syntaxis-audit`

- [ ] `tpt-syntaxis-minimize`: parse proof into individual tactic steps
- [ ] `tpt-syntaxis-minimize`: window-replacement algorithm (try `simp`/`omega`/`linarith`/`ring`/`norm_num` over N-step windows)
- [ ] `tpt-syntaxis-minimize`: verify each replacement via `tpt-syntaxis-bridge`
- [ ] `tpt-syntaxis-minimize`: recurse until no further compression possible
- [ ] `tpt-syntaxis-audit`: `ProofAudit` struct (axioms used, statement interpretation, definitions-are-standard check)
- [ ] `tpt-syntaxis-audit`: flag dangerous axioms (`Classical.choice`, `propext`, `Quot.sound`)
- [ ] `tpt-syntaxis-audit`: `Significance` enum (`Trivial`, `KnownVariant`, `NovelButSimple`, `NovelAndDeep`, `OpenProblem`) classifier
- [ ] **Milestone:** Raw proofs are automatically compressed and classified

## Phase 6 — Publication & Dashboard (Weeks 16–18)
Crates: `tpt-syntaxis-publish`, `tpt-syntaxis-dashboard`

- [ ] `tpt-syntaxis-publish`: Mathlib PR automation (GitHub API)
- [ ] `tpt-syntaxis-publish`: arXiv preprint formatting (cs.LO / math.LO)
- [ ] `tpt-syntaxis-publish`: Journal submission formatting (JFR, LMCS, JAR)
- [ ] `tpt-syntaxis-publish`: Sorry Bounty Board registry + auto-notify original authors on resolution
- [ ] `tpt-syntaxis-dashboard`: axum + HTMX app (no JS framework)
- [ ] `tpt-syntaxis-dashboard`: theorem statement view (readable math notation)
- [ ] `tpt-syntaxis-dashboard`: minimized proof view
- [ ] `tpt-syntaxis-dashboard`: significance rating display
- [ ] `tpt-syntaxis-dashboard`: diff against existing Mathlib
- [ ] `tpt-syntaxis-dashboard`: Accept / Reject / Flag-for-Submission actions
- [ ] **Milestone:** End-to-end flow from conjecture to Mathlib PR

## Phase 7 — Scale & Refine (Weeks 19+)

- [ ] Parallelize search across multiple Lean server instances
- [ ] Model fallback logic in OpenRouter client
- [ ] Build Mathlib index for significance filtering (`tpt-syntaxis-extract`)
- [ ] Publish first paper to arXiv

---

## tpt-syntaxis-extract (data pipeline — cross-cutting, used by Phases 3–7)
- [ ] `tree-sitter-lean` AST parsing integration
- [ ] Read Lean `.trace` files, extract human-written proof trajectories
- [ ] Output JSONL for local LLM fine-tuning
- [ ] Build `MathlibIndex` used by the significance filter
- [ ] `MathlibIndex`: optional local-embedding vector index alongside symbolic name/tag/namespace search (hybrid retrieval for `candidate_lemmas`), no external API calls to preserve symbolic-mode zero-cost guarantee

## Sorry Bounty Workflow (end-to-end integration test)
- [ ] `tpt-syntaxis-extract` scans Mathlib, builds DB of unresolved `sorry` statements
- [ ] `tpt-syntaxis-core` picks one, reads theorem statement + surrounding definitions
- [ ] Compass analyzes statement, suggests strategy
- [ ] Symbolic backend executes strategy, grinds subgoals
- [ ] Lean kernel verifies; `sorry` is gone
- [ ] `tpt-syntaxis-publish` auto-formats and opens PR ("Resolved sorry in `X`. Proof generated and verified by TPT Syntaxis.")

---

## Cross-Cutting Acceptance Criteria (Goals / Non-Goals / Design Decisions)

- [ ] 100% Rust — no Python, no Node.js anywhere in the toolchain
- [ ] AI is fully optional — symbolic mode runs with zero API calls, zero cost, fully deterministic
- [ ] Lean kernel is the sole source of truth for proof validity — no component bypasses it
- [ ] AI never writes proof code — only tactic *suggestions* (Phase 2) or compass *metadata* (Phase 4); enforce via parsing/tests, not convention
- [ ] Full pipeline automated: conjecture → proof → minimization → publication
- [ ] Human-in-the-loop gate before publication (dashboard Accept/Reject/Flag) — no auto-publish bypass
- [ ] OpenRouter is the single AI integration point (no direct provider SDKs)
- [ ] Confirm non-goals stay out of scope: not replacing Lean's kernel, not training foundation models, no non-Lean provers in v1, no real-time collaborative editing
- [ ] `tpt-syntaxis-core/build.rs` runs `lake build` automatically before Rust compilation

## Discovery Pipeline Stage Coverage (spec §6)
- [ ] 1. Conjecture Generation → AI Compass + Symbolic Generator
- [ ] 2. Proof Search → Hybrid backend
- [ ] 3. Kernel Verification → Lean 4 (accept/reject)
- [ ] 4. Proof Minimization → `tpt-syntaxis-minimize`
- [ ] 5. Significance Filter → `tpt-syntaxis-audit`
- [ ] 6. Proof Audit → `tpt-syntaxis-audit`
- [ ] 7. Human Review → dashboard
- [ ] 8. Publication → `tpt-syntaxis-publish`

## config.toml coverage (spec §7)
- [ ] `[discovery] backend` (symbolic | ai | hybrid)
- [ ] `[ai.openrouter]` (api_key via env, conjecture/tactic/compass models, base_url)
- [ ] `[ai.parameters]` (temperature, max_tokens)
- [ ] `[search]` (max_branches, beam_width, timeout_seconds)
- [ ] `[publish]` (mathlib_repo, auto_pr_on_open_problem)
- [ ] `[dashboard]` (host, port)

---

## Success Criteria (spec §11 — final release gates)
- [ ] Resolves at least one Mathlib `sorry` that's been open for >6 months
- [ ] Publishes a Mathlib PR accepted by maintainers
- [ ] Runs autonomously for 24 hours, producing ≥10 novel, verified, non-trivial theorems
- [ ] Operates in pure symbolic mode with zero API calls and still produces meaningful results
- [ ] Demonstrates the compass effect — hybrid mode solves goals neither backend solves alone
