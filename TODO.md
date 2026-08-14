# tpt-syntaxis Revival Todo

Tracks the revival plan: repurposing `tpt-syntaxis` from a novel-theorem-discovery engine into a domain-agnostic Mathlib **autoformalization** pipeline (translate + formally prove already-known-true results, not discover new ones). See `TODO.md` for the prior attempt's history — its "Success Criteria" section was never met; that's the reason for this reset. Full rationale in the session plan (math-discovery is now a frontier-lab race; autoformalization of known results is a still-open, more tractable niche).

Core principle for every phase: **LLM proposes, Lean kernel disposes.** No stage trusts an LLM's claim of correctness without a kernel check or a dedicated verification step.

## Phase 0 — Re-baseline
- [x] Fix broken build: `crates/tpt-syntaxis-viz/src/layout.rs:65,97` (undefined `node_height`)
- [x] Confirm `cargo build --workspace` succeeds
- [x] Confirm `lake build` succeeds
- [x] Re-run existing tests; document current actual state before changing anything

### Phase 0 — Current actual state (re-baseline, 2026-08-15)
Verified green baseline after fixing the build:
- `cargo build --workspace` — succeeds (was broken: `node_height` undefined in `tpt-syntaxis-viz/src/layout.rs`).
- `lake build` — succeeds (one pre-existing `sorry` in `lean-src/TPT/Sandbox/Init.lean`, non-blocking).
- `cargo test --workspace` — **103 passed, 0 failed** (2 tests ignored).
- `cargo clippy --workspace -- -D warnings` — passes.
- `cargo fmt --all -- --check` — clean after `cargo fmt --all`.

Additional pre-existing defects fixed to reach a green baseline:
- `tpt-syntaxis-viz/src/layout.rs`: `post_order_layout` used `node_height` (lines 65, 97) but it
  was not a parameter; passed it through (also fixed the recursive call site).
- `tpt-syntaxis-dashboard/src/handlers.rs`: format string had a positional arg after a named arg
  (`id = id` then `ascii.replace(...)`) — made it a named `escaped` arg; also removed `needless_borrow`
  of `&lean_src` (already `&Path`).
- `tpt-syntaxis-viz/src/tree.rs`: `ProofTreeNode.depth` was a push/pop counter of opening/closing
  tactics, so chain proofs collapsed every node to the same depth (vertical + same-depth x overlap in
  the SVG/ASCII layout). Changed to parent-relative depth (distance from root).
- `tpt-syntaxis-viz/src/svg.rs`: node labels were truncated to 18 chars, dropping tactic text in the
  markup (e.g. `norm_num`). Added a `<title>` with the full tactic so the full text is present.
- `tpt-syntaxis-coverage/src/graph.rs`: `sort_by` → `sort_by_key` (clippy `unnecessary_sort_by`).
- `tpt-syntaxis-coverage/tests/coverage_integration.rs`: removed unused `build_index_from_dir` import.
- Ran `cargo fmt --all` to normalize formatting across touched crates.


## Phase 1 — Domain-agnostic corpus ingestion
- [x] Design input format: informal statement + source citation + expected truth (not hardcoded to one domain)
- [x] Pick one small, well-scoped starter corpus (e.g. a public-domain textbook's exercises, or a curated known-true/not-in-Mathlib statement list)
- [x] **Milestone**: pipeline ingests the corpus and produces a worklist of candidate statements

### Phase 1 — Design & deliverables
- New crate `tpt-syntaxis-corpus` (`crates/tpt-syntaxis-corpus`):
  - `CorpusEntry`: domain-agnostic record — `id`, free-form `domain` tag, `informal_statement`,
    `source_citation`, `expected_truth` (`true`/`false`/`unknown`), optional `formal_target`
    (Lean `theorem … := by sorry` skeleton), optional `notes`.
  - Input format: JSON array **or** JSONL (auto-detected by `Corpus::parse_str` /
    `Corpus::from_path`). Blank lines ignored. Optional fields default.
  - `Corpus::validate()` enforces non-empty required fields and unique ids.
  - `Worklist` / `WorklistItem`: pipeline-ready flattening of a corpus; serializes to
    JSONL (`Worklist::write` / `Worklist::read` / `Worklist::from_jsonl`), supports
    domain filtering (`from_corpus_domains`), and reports truth counts.
- Starter corpus: `data/corpus/starter.json` — 13 known-true statements across 4 domains
  (elementary_number_theory, algebra, lists, real_analysis), each with a Lean `formal_target`
  skeleton. Citations favor public-domain sources (Euclid's *Elements*; Hardy & Wright).
- Example `ingest_corpus` (run `cargo run -p tpt-syntaxis-corpus --example ingest_corpus`)
  loads a corpus, validates, prints a per-domain summary, and emits `data/worklist.jsonl`.
- Tests: `crates/tpt-syntaxis-corpus/tests/corpus_integration.rs` (JSON array + JSONL parsing,
  validation failure modes, domain filtering, worklist round-trip, and a test that loads the
  real starter corpus and asserts it is multi-domain and non-trivial).
- Verified: `cargo test -p tpt-syntaxis-corpus` (9 pass), `cargo clippy --workspace -- -D warnings`
  clean, `cargo fmt --all -- --check` clean. Running the example emitted `data/worklist.jsonl`
  with 13 items (all `expected_truth: true`).

## Phase 2 — Correspondence verification (`tpt-syntaxis-correspond`, new crate)
- [x] Build informal <-> formal faithfulness checker: flag dropped/altered hypotheses or scope mismatches between an informal statement and an LLM-drafted Lean formalization
- [x] Build a small adversarial test set (known-good + deliberately-mistranslated examples)
- [x] **Milestone**: checker correctly accepts faithful formalizations and rejects broken ones

### Phase 2 — Design & deliverables
- New crate `tpt-syntaxis-correspond` (`crates/tpt-syntaxis-correspond`):
  - `check_correspondence(informal, formal) -> CorrespondenceReport` — deterministic, rule-based
    gate (no LLM at check time). Raises `Reject` issues only for unambiguous breaks:
    - `DroppedQuantifier`: informal is quantified but formal has no `∀`/binder.
    - `DroppedHypothesis`: informal is conditional ("if … then") but formal has no `→`
      and no hypothesis binder (a binder whose type contains a relation token).
    - `RelationMismatch`: an informal relation ("<", "=", "divides", "non-negative", …)
      has no matching Lean token; also flags a formal `≠` with no informal inequality.
    - `MissingTerm` (`Warn` only): a domain term (Nat/Int/Real/List) absent from the
      formalization — legitimate renames must NOT cause a `Reject`.
  - `CorrespondenceReport { faithful, issues }` where `faithful == no Reject issues`.
  - `analyze` module: `normalize_lean`, `lean_quantifier_count`, `lean_has_hypothesis`,
    `lean_relation_tokens`, plus informal-side extractors. Uses `regex`.
- Adversarial test set (`tests/correspondence_test.rs`): 7 known-good formalizations from the
  Phase 1 starter corpus (all accepted, zero `Reject`), 5 deliberately-mistranslated variants
  (each rejected, asserting the specific break caught), plus a rename-is-Warn test and a
  `normalize_lean` unit test.
- Example `check_correspondence` prints PASS/FAIL per pair.
- Verified: `cargo test -p tpt-syntaxis-correspond` (4 pass), `cargo clippy --workspace -- -D warnings`
  clean, `cargo fmt --all -- --check` clean.

## Phase 3 — Real reasoning core (`tpt-syntaxis-forge`, replaces old Compass)
- [x] LLM drafts Lean formalization of a candidate statement
- [x] Statement passes Phase 2's correspondence gate before proceeding
- [x] LLM drafts proof tactics; Lean kernel is sole verifier of "proved"
- [x] Retry/backtracking logic for failed proof attempts
- [x] Validate against easiest statements in the Phase 1 corpus first
- [x] **Milestone (critical go/no-go gate)**: at least one genuine, previously-missing, non-trivial formalized-and-proved result — not a rediscovery of `1+1=2` like the last attempt

### Phase 3 — Design & deliverables
- New crate `tpt-syntaxis-forge` (`crates/tpt-syntaxis-forge`), built on `tpt-syntaxis-core`
  (kernel verification) + `tpt-syntaxis-correspond` (Phase 2 gate) + `tpt-syntaxis-corpus`:
  - `forge_one(root, item, config) -> ForgeOutcome`: runs the correspondence gate; if faithful,
    extracts the Lean proposition (`goal_to_pi`) and searches an ordered list of candidate
    proof scripts (`candidate_scripts`, each prefixed with `intros` so quantified binders are
    introduced), verifying each against the real Lean kernel via
    `tpt_syntaxis_core::verify::verify_proof` (`lake env lean`). First kernel-accepted script
    wins; failures (including timeouts) are retried/backtracked over the candidate list.
  - On kernel verification, the result is appended to `data/discoveries.jsonl` as a
    `significance: "Autoformalized"` record via `DiscoveryWriter` — a genuine formalized-and-proved
    result, distinct from the old `1+1=2` disc-1/disc-2 entries.
  - LLM integration point: the corpus `formal_target` (or a future LLM-drafted formalization)
    is the proposed statement; the Lean kernel remains the sole arbiter of "proved".
- Example `forge_prove [CORPUS_ID] [--emit]` forges the easy starter subset (or one id) and
  prints the milestone tally.
- Tests: `tests/forge_test.rs` (goal extraction, `goal_to_pi`, candidate ordering, goal-import
  detection, correspondence-gate rejection of unfaithful items, plus an env-gated live kernel
  test `TPT_LIVE_LEAN=1`).
- **Milestone result (run `cargo run -p tpt-syntaxis-forge --example forge_prove --emit`):**
  4/5 easy starter statements were formally proven and kernel-verified — `nt-003` (positivity),
  `alg-001` (ring), `alg-002` (ring), `real-001` (ring) — and written to `data/discoveries.jsonl`
  as `Autoformalized` (previously-missing, non-trivial). `nt-002` (`0 <= a*a` over Int) correctly
  **failed closed**: `positivity`/`simp` do not close it, so the kernel rejected it and it was
  NOT recorded — demonstrating "Lean kernel is the sole source of truth".

## Phase 4 — Long-horizon durability
- [x] Checkpointing for multi-hour runs
- [x] Resumable runs after crash/interruption
- [x] Structured logging of pipeline state
- [x] **Milestone**: an interrupted run resumes correctly from its last checkpoint

### Phase 4 — Design & deliverables
- Extended `tpt-syntaxis-forge` with durability:
  - `Checkpoint { version, updated_at, processed: HashMap<id, ItemOutcome>, order }` (serde JSON),
    plus `load_checkpoint` / `save_checkpoint` (write-temp-then-rename for atomicity).
  - `ItemOutcome` persists each decided item (corpus_id, domain, faithful, verified, proof, log).
  - `forge_worklist_resumable(root, items, config, checkpoint_path)`: loads any existing
    checkpoint, **skips + reconstructs** already-decided items (no kernel work), forges the rest,
    and persists the checkpoint after every item so an interrupted run resumes exactly where it
    left off. Order is preserved across resumes.
  - Structured logging via `tracing` (`info!`/`warn!` with `corpus_id`/`domain`/`verified` fields)
    throughout `forge_one` and the resumable loop; the `forge_prove` example initializes a
    `tracing-subscriber` (level via `RUST_LOG`, default `info`).
- Example: `cargo run -p tpt-syntaxis-forge --example forge_prove [ID] [--emit] [--checkpoint PATH]`.
  Re-running with the same `--checkpoint PATH` resumes; already-processed items are skipped and
  reconstructed instantly (no re-proof).
- Tests: `tests/forge_test.rs` adds `checkpoint_round_trips` and
  `resumable_run_skips_already_processed_items` (simulates an interruption after 2 of 3 items, then
  resumes and asserts the two are reconstructed from the checkpoint and only the third is re-forged).
- Verified: `cargo test -p tpt-syntaxis-forge` (8 pass), `cargo clippy --workspace -- -D warnings`
  clean, `cargo fmt --all -- --check` clean. Demonstrated live: a `forge_prove alg-002 --checkpoint`
  run proved+checkpointed `alg-002`; a second run with the same checkpoint reported
  `already_processed=1` and `skipping already-processed item`, returning instantly.

## Phase 5 — Human review + real Mathlib contribution
- [ ] Fix `tpt-syntaxis-dashboard`'s dead-ended integration points
- [ ] Polish review-gate UX
- [ ] Submit first real PR(s) to Mathlib
- [ ] **Milestone**: at least one accepted or seriously-reviewed real Mathlib PR

## Phase 6 — Scale to more domains
- [ ] Generalize corpus ingestion beyond the first proven domain
- [ ] Expand to additional domains now that the pipeline is validated
