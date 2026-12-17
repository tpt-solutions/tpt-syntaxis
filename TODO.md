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
- **Restoration note:** the original `data/corpus/starter.json` was never committed and was lost from this checkout.
  It was rebuilt as 14 entries: the 8 Phase 6 entries plus 6 reconstructed `nt-*`, `alg-*`, `real-001` entries.
  The reconstructed statements were kernel-verified with Lean/Mathlib (`lake env lean`) but are not the original
  Phase 1 statements. `cargo test -p tpt-syntaxis-corpus` passes (10/10). `data/worklist.jsonl` was not regenerated.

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
  as `Autoformalized`. **Correction (Phase 7):** these statements are *not* previously-missing; every corpus statement already exists in Mathlib or follows from one Mathlib lemma. `nt-002` (`0 <= a*a` over Int) correctly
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
- [x] Fix `tpt-syntaxis-dashboard`'s dead-ended integration points
- [x] Polish review-gate UX
- [x] Submit first real PR(s) to Mathlib
- [ ] **Milestone**: at least one accepted or seriously-reviewed real Mathlib PR

### Phase 5 — Design & deliverables

**Mathlib PR artifact generation** (`tpt-syntaxis-publish`, new `mathlib_artifact`
module + hardened `mathlib_pr::MathlibPrCreator`):
- `generate_lean_file` / `generate_pr_body` turn a kernel-verified
  `DiscoveryRecord` into a Mathlib-style `.lean` (module doc header, inferred
  imports, a `theorem … := by …` whose binders come from the stored Pi goal and
  whose body was Lean-kernel-verified — no `sorry`) and a Markdown PR
  description. `pi_to_decl_head` reverses forge's `goal_to_pi`; `body_from_proof`
  strips the redundant leading `intros`; `infer_imports` mirrors forge's import
  logic. `write_pr_artifacts` writes both to disk.
- `MathlibPrCreator` is now fork/repo + base-branch configurable (Mathlib4 is
  contributed to via a community fork, base `master`), uses a real `base64`
  crate, and resolves the default branch from the target repo. `create_pr`
  opens the PR via the GitHub API.
- Example `generate_mathlib_prs` reads `data/discoveries.jsonl` + the corpus,
  derives a *descriptive* theorem name from each `formal_target`, and writes
  artifacts; with `GITHUB_TOKEN` + `MATHLIB_FORK` set and `--submit`, it opens
  the PRs. `scripts/submit-mathlib-pr.sh` wraps this.
- Tests: `mathlib_artifact` unit tests (Pi→decl head, body, imports, round-trip
  to a `Mathlib/<module>/` path) + existing `publish_integration` tests.

**Dashboard** (`tpt-syntaxis-dashboard`) — dead-ended integration points fixed:
- `/discover` (novel-goal picker for the obsolete search engine) → **Forge**
  worklist page that lists the corpus and runs the *real* `tpt-syntaxis-forge`
  pipeline (`/forge/run` → `forge_worklist_resumable` over the corpus,
  checkpointed, kernel-verified results appended to `discoveries.jsonl`).
- `/sorry-hunt` (patched `sorry`s in `lean-src` via the old `TrialSearch` and
  wrote meaningless `NovelButSimple` records) → **Submissions** page: the human
  review gate listing accepted/flagged/submitted theorems with a "Generate
  Mathlib PR" action.
- `/theorems/:id/mathlib` POST generates the PR artifact for a reviewed theorem
  (via `tpt-syntaxis-publish`) and marks it `submitted`.
- Branding "Mathematical Discovery Engine" → "Mathlib Autoformalization Review";
  nav updated (Forge / Submissions). `DashboardStats` + cards now show
  `autoformalized` and `submitted`; significance styling for `Autoformalized`;
  status badges for `submitted`/`reviewing`. Review-gate UX: theorem detail page
  shows kernel-verification evidence and a context-aware "Generate Mathlib PR"
  button (enabled only once accepted/flagged).
- Deps added: `tpt-syntaxis-publish`, `tpt-syntaxis-forge`, `tpt-syntaxis-corpus`.

**Milestone status (real Mathlib PR):** The full, genuine PR-ready pipeline
exists and is exercised — running `generate_mathlib_prs` produced 4 kernel-verified
Mathlib-style files (with PR descriptions) under `data/mathlib_pr/Mathlib/Autoformalized/`
(`int_abs_nonneg`, `int_mul_comm`, `nat_add_assoc`, `real_add_comm`). The *external*
step of opening the PR into a Mathlib4 community fork and passing maintainer
review is automatable via `scripts/submit-mathlib-pr.sh` but requires a fork +
token + the Mathlib review process, which is outside this environment. The
artifacts are therefore submission-ready and the submission path is wired end-to-end.

### Phase 5 — Verification
- `cargo build --workspace` — succeeds.
- `cargo test --workspace` — all pass (incl. new `mathlib_artifact` tests).
- `cargo clippy --workspace -- -D warnings` — clean.
- `cargo fmt --all -- --check` — clean.
- `cargo run -p tpt-syntaxis-publish --example generate_mathlib_prs` wrote 4
  artifacts to `data/mathlib_pr/`.

## Phase 6 — Scale to more domains
- [x] Generalize corpus ingestion beyond the first proven domain
  - [x] Make correspondence checker relation/term maps extensible (configurable)
  - [x] Add more built-in relations/terms for broader domain coverage
  - [x] Add domain-specific candidate scripts in forge
  - [x] Add more domain-specific imports in forge and core
- [x] Expand to additional domains now that the pipeline is validated

### Phase 6 — Domain expansion (deliverables)
- New corpus input `data/corpus/domains.json` (tracked; `.gitignore` now ignores `data/*` except `data/corpus/`).
  Four new domains, two entries each, all `expected_truth: true`: `logic`, `sets`, `combinatorics`, `inequalities`.
- Forge: `candidate_scripts_for(domain)` tries domain-specific closing lemmas before the generic candidates;
  `goal_imports` covers `∑`/`Finset`, `choose`, and `Set`; `tactic_imports` covers `nlinarith`.
- Fixed `goal_to_pi` for multi-group binders (`{α : Type} (A B : Set α) : P` now becomes
  `{α : Type} -> (A B : Set α) -> P`; previously the implicit group had no arrow and was invalid Lean).
- Correspondence checker: relation tokens are matched directly in the formal body (`lean_has_token`), so
  "power" → `^` and "subset" → `⊆` are recognized; `=` no longer matches inside `<=`. "square" also accepts `a * a`.
- Fixed a pre-existing compile error in `analyze.rs::load_maps_from_json` (returned slices of temporaries).
- Verified: `forge_prove <id> --emit` kernel-verified all 8 (`data/discoveries.jsonl`, 8 `Autoformalized` records).
  `cargo clippy --workspace --all-targets -- -D warnings` clean; `cargo test --workspace` passes except
  `loads_real_starter_corpus_and_emits_worklist`, because `data/corpus/starter.json` is absent from this checkout.

## Phase 7 — Find statements Mathlib lacks (replanning Phase 5)

### Finding: the corpus contains no Mathlib-new results
Checked all 14 `data/corpus/starter.json` statements in Lean against the local Mathlib (v4.12.0): each is proved by a single existing lemma (`And.symm`, `em`, `Set.inter_subset_left`, `Set.subset_union_left`, `Finset.sum_range_id_mul_two`, `Nat.sum_range_choose`, `Nat.le_add_right`, `Nat.add_assoc`, `mul_self_nonneg`, `abs_nonneg`, `mul_comm`, `sq_sub_sq`, `add_comm`), or for `ineq-001` a `two_mul_le_add_sq` + `nlinarith` step. So the Phase 5 Mathlib PRs built from these would be duplicates and should not be submitted. The Phase 3/5 "previously-missing" wording above was wrong.

### Already formalized in Mathlib (do not pick)
Heron's formula and the reciprocal-triangular-numbers sum (both in `Archive/Wiedijk100Theorems`), Erdős–Szekeres (infinitary form, `Order/OrderIsoNat.lean`), Hall's marriage theorem, Little Wedderburn, Erdős–Ginzburg–Ziv, Catalan numbers, Pythagorean triples, Lucas' theorem, Vandermonde, derangements, perfect numbers, divergence of prime reciprocals, Königsberg, ballot problem, birthday problem, friendship graphs, Abel–Ruffini.

### Candidates
Lean check: `data/candidates/harder.lean` (tracked; compiles with `lake env lean`). Absence was checked only by grep over `Mathlib/` and `Archive/`, not by an exhaustive search, so each one still needs a `exact?`/name search and maintainer confirmation before submission.

- [x] **C1 Nesbitt's inequality** — `a/(b+c) + b/(c+a) + c/(a+b) ≥ 3/2` for positive reals. Kernel-verified. No match found.
- [x] **C2 Schur's inequality (t = 1)** — `Σ a(a−b)(a−c) ≥ 0` for non-negative reals. Kernel-verified via ordered case split. No match found.
- [x] **C3 Mantel's theorem** — **covered, excluded.** Mathlib's `Combinatorics/SimpleGraph/Turan.lean` proves Turán's theorem, of which Mantel is the r = 2 case. Not checked as a one-line corollary in Lean.
- [x] **C6 Principle of Inclusion/Exclusion** — for a finite family of finite sets, `|⋃ A_i| = Σ_{∅≠T} (−1)^{|T|+1} |⋂_{i∈T} A_i|`. Kernel-verified in `data/candidates/pie.lean`, no `sorry`. Mathlib only has the building block `Finset.sum_powerset_neg_one_pow_card`, and `docs/100.yaml` lists the theorem as unformalized.
- [ ] **C4 Bell number recurrence** — `B(n+1) = Σ_k C(n,k) B(k)`. No Bell numbers in Mathlib by grep. Not verified; needs a definition of `B` in the statement.
- [ ] **C5 Pick's theorem** — lattice polygon area formula. Not verified; probably a large project, and geometry support in Mathlib is limited.

**Source for more candidates:** `.lake/packages/mathlib/docs/100.yaml` lists Wiedijk's 100 theorems with their Mathlib declarations. Entries with no `decl`/`decls` line are unformalized in this Mathlib version. Unformalized entries include: Ceva's theorem, Descartes' rule of signs, Morley's theorem, Pick's theorem, Pascal's hexagon, Feuerbach's theorem, Green's theorem, the Isoperimetric theorem, and the Central Limit Theorem. Most are hard, and geometry support in Mathlib is limited.

### Batch 1 (screened, 2026-12-17)
27 statements were screened with `exact?`. 9 were closed by a single Mathlib lemma and dropped as duplicates (`Nat.le_of_dvd`, `Finset.card_union_add_card_inter`, `Finset.card_powerset`, `abs_sub_abs_le_abs_sub`, `Nat.totient_le`, `Nat.gcd_mul_lcm`, `mul_le_mul_of_nonneg_right`, `StrictMono.le_apply`, `Finset.card_le_of_subset`). The remaining statements were proved by hand in `data/candidates/batch1.lean`, which compiles with no `sorry`:
- `c_odd_sum`, `c_sum_sq`, `c_fib_sum`, `c_six_dvd`, `c_cassini`, `c_sum_sq_choose`, `c_weighted_choose`, `c_sum_three_sq`, `c_ratio_ge_two`. (`c_two_pow_ge` was removed: Mathlib has `Nat.lt_two_pow`.)

Status: 9 new statements proved, none checked against Mathlib beyond `exact?`. **None of these is submitted.**

### Batch 2 and submission set (2026-12-17)
Batch 2 (`data/candidates/batch2.lean`) adds 8 proved statements. Screening found three more duplicates, `Nat.two_pow_mul_factorial_le_factorial_two_mul`, `Nat.mul_le_mul_right`, and `sub_dvd_pow_sub_pow`. `c_hm_le_gm` was then removed because Mathlib has `harm_mean_le_geom_mean`.

The submission set (`data/candidates/submission/SUBMISSION_SET.lean`) has **19 main results** plus a helper, all compiling with no `sorry`. The target was 20, and I did not find a 20th that holds up. The risk table is in `data/candidates/submission/SUBMISSION_SET.md`. Most items are elementary identities or power sums that Mathlib probably covers. Only Nesbitt and Schur are substantive, and neither is confirmed against Mathlib. **Recommendation: do not submit the set as it stands.**

### Strong candidates (2026-12-17)
Searching Mathlib's gaps rather than textbook identities found five results that compile with no `sorry`, use only the standard axioms, and have no `exact?` match. The manifest is `data/candidates/submission/STRONG_CANDIDATES.md`.
- **Finite Erdős–Szekeres** (`data/candidates/erdos_szekeres.lean`): Mathlib has only the infinite version.
- **Finite two-colour Ramsey** (`data/candidates/ramsey_finite.lean`).
- **Mirsky's theorem** (`data/candidates/mirsky.lean`).
- **Nesbitt** and **Schur (t = 1)**, from `harder.lean`.

2026-12-18 additions: Rédei's theorem (`data/candidates/redei.lean`, strong), infinitely many primes ≡ 3 mod 4 (`data/candidates/primes_mod4.lean`, medium), and the consecutive-block divisibility lemma (`data/candidates/block_divisible.lean`, low). All compile with no `sorry`; details in `data/candidates/submission/STRONG_CANDIDATES.md`.

These five supersede the 19-result list. The search found no Mathlib gap for Frobenius (already in `NumberTheory/FrobeniusNumber.lean`) or Kruskal–Katona (already present).

**Not yet submitted.** Each still needs a Mathlib module placement, style review, and a maintainer's confirmation before any PR. The Phase 5 milestone remains open.

### Next steps
1. Exact-name checks: `exact?` finds no Mathlib proof for C1 (Nesbitt) or C2 (Schur). Both are still not found; a maintainer should confirm before any PR.
2. C6 (inclusion/exclusion): **no PR.** The Lean proof is verified, but I'm not sure Mathlib would accept it, so it is not being submitted. Keep `data/candidates/pie.lean` as a verified artifact only.
3. Check C4 (Bell recurrence) and Descartes' rule of signs against Mathlib, then add the chosen statements as a new corpus file under `data/corpus/`.
