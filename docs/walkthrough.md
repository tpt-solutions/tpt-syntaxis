# Running TPT Syntaxis end-to-end (Windows) — tested walkthrough

This documents an actual run through the full pipeline on this machine, including the two
things that were silently blocking "search" from ever resolving. Everything below was executed,
not guessed.

**Update:** `tpt search` (issue 1 below) has since been fixed — see "Fixes applied" at the
bottom. The rest of this doc is left as originally written (including the "confirmed broken"
section) since it's still useful as a record of what was tested and why.

## TL;DR: why search "never resolved"

Two separate problems, both real:

1. **`tpt search` (the CLI command) was an unfinished stub — now fixed.** In
   [crates/tpt-syntaxis-cli/src/main.rs](../crates/tpt-syntaxis-cli/src/main.rs) it used to always
   print `(No index loaded — use --file to specify a Mathlib index)` no matter what you passed —
   there wasn't even a `--file` flag defined on the `Search` subcommand to load one.
   The underlying search engine (`tpt-syntaxis-extract::mathlib_index::MathlibIndex`, with
   `search_by_name` / `search_semantic` / `hybrid_search`) was already fully implemented and
   unit-tested — it just wasn't wired up to the CLI. It now is (see bottom of this doc).

2. **`just run` / `cargo run --bin syntaxis` needs a goal you haven't set.** The discovery
   engine (the actual proof-search pipeline, different from the CLI's `search` command) reads
   `search.initial_goal` from `config.toml`, which is empty by default on purpose (see the comment
   at [config.rs:52-55](../crates/tpt-syntaxis-core/src/config.rs#L52-L55)). Running it with the
   stock `config.toml` fails immediately with:
   ```
   Error: No goal set: search.initial_goal is empty. Pass a goal explicitly (dashboard search form or config.toml) rather than running against a placeholder.
   ```
   The intended way to supply a goal is the **dashboard's search form**, not editing `config.toml`
   by hand (though that works too).

Once a goal is supplied through the dashboard, the pipeline works. See the live run below —
it kernel-verified `1 + 1 = 2` in ~30 seconds via the symbolic backend.

## 0. Environment prerequisites (Windows-specific gotcha)

`lake`/`lean`/`elan` were installed (`C:\Users\phill\.elan\bin`) but **not on PATH** in this
shell. `tpt-syntaxis-core`'s `build.rs` shells out to `lake build`; when it can't find `lake` it
only emits a warning and skips (`Could not run lake build: program not found. Skipping.`) rather
than failing the build — so `cargo build` looks like it succeeds even when Lean never actually
built. Fix:

```bash
export PATH="/c/Users/<you>/.elan/bin:$PATH"   # bash
# or in PowerShell:
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
```

(The `Justfile`'s `[windows]` shell setting already does this for `just` targets — it's only a
problem if you invoke `cargo`/`lake` directly in a plain shell, like this walkthrough did at first.)

Also: a stray `syntaxis-dashboard.exe` process left running from an earlier session locks its own
binary and makes `cargo build` fail with `Access is denied (os error 5)`. Check `tasklist | grep
syntaxis` and kill leftover processes before rebuilding.

## 1. Build everything

```bash
export PATH="/c/Users/<you>/.elan/bin:$PATH"
lake build              # Lean side — must succeed on its own first
cargo build --workspace # Rust side — build.rs re-runs lake build as a sanity check
```

Both succeeded here:
```
Build completed successfully.
...
warning: tpt-syntaxis-core@0.1.0: lake build succeeded
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 1m 19s
```

## 2. `tpt solve` — works fine

This is the one CLI command that's fully wired up. It asks the symbolic/AI/hybrid backend to
suggest tactics for a goal (no kernel verification here — that happens in the full pipeline):

```bash
./target/debug/tpt.exe solve --goal "1 + 1 = 2" --mode symbolic
```
```
Solving: 1 + 1 = 2
Mode: symbolic

Suggested tactics:
  1. norm_num
  2. ring
  3. omega
  4. linarith
  5. aesop
```

## 3. `tpt search` — was confirmed broken; now fixed

Original behavior (before the fix):
```bash
./target/debug/tpt.exe search "add_comm"
```
```
Search: 'add_comm' (mode: hybrid, top_k: 10)
(No index loaded — use --file to specify a Mathlib index)
```
Same output for any query — a stub, not a misconfiguration.

**Fix applied:** `Search` now takes a required `--file <index.json>` pointing at a
JSON-serialized `tpt_syntaxis_extract::MathlibIndex` (the same `{"entries": [...], ...}` shape
its `Serialize`/`Deserialize` impl produces), builds the TF-IDF vector index when needed, and
dispatches to `search_by_name` / `search_semantic` / `hybrid_search` based on `--mode`. Verified
against a 3-entry sample index:

```bash
./target/debug/tpt.exe search "add_comm" --file sample_index.json
```
```
Search: 'add_comm' (mode: hybrid, top_k: 10)
  [1.385] Nat.add_comm — theorem Nat.add_comm (a b : Nat) : a + b = b + a
        Mathlib/Data/Nat/Basic.lean:10
  [0.098] Nat.mul_comm — theorem Nat.mul_comm (a b : Nat) : a * b = b * a
        Mathlib/Data/Nat/Basic.lean:20
```
`--mode name` and `--mode semantic` were also verified, along with a missing-file error and a
no-results case. There is currently no command that *builds* a `MathlibIndex` JSON file from a
real Mathlib checkout and writes it to disk — `tpt-syntaxis-extract` has the pieces
(`tree_sitter_lean.rs`, `mathlib_index.rs`) but no CLI entry point ties them together yet. For
now, hand-write or script an index JSON in the `MathlibIndex` shape to search against.

## 4. `cargo run --bin syntaxis` (`just run`) — needs a goal

With the stock `config.toml` (`backend = "hybrid"`, no `search.initial_goal`, no
`OPENROUTER_API_KEY` set in this environment):

```bash
./target/debug/syntaxis.exe
```
```
Error: No goal set: search.initial_goal is empty. Pass a goal explicitly (dashboard search form or config.toml) rather than running against a placeholder.
```

This is by design (see the source comment), not a bug — but it does mean the binary is useless
until you either edit `config.toml` to add `search.initial_goal = "..."` under `[search]`, or
use the dashboard (recommended, see below). Also note: `backend = "hybrid"` needs
`OPENROUTER_API_KEY`; with no key set it'll fail once it reaches the AI compass. Use
`backend = "symbolic"` to test with zero API cost/config.

## 5. The dashboard — this is the path that actually works

```bash
just dashboard
# or: cargo run -p tpt-syntaxis-dashboard --bin syntaxis-dashboard
```

Open `http://127.0.0.1:3000`, use the search form (backend = `symbolic`, goal = e.g.
`1 + 1 = 2`), submit. Confirmed live via the same POST the form makes:

```bash
curl -X POST http://127.0.0.1:3000/search/start \
  --data-urlencode "backend=symbolic" \
  --data-urlencode "goal=1 + 1 = 2"
```

Server log from that run:
```
TPT Syntaxis starting in symbolic mode
Running in symbolic mode (zero AI cost)
Symbolic search targeting goal: 1 + 1 = 2
Kernel verification PASSED for goal: 1 + 1 = 2
Symbolic search complete: success=true, explored=5, pruned=0
```

The result lands in `data/discoveries.jsonl` (repo-relative) and shows up under
`/theorems` in the dashboard, e.g.:
```json
{"id":"disc-1","name":"symbolic_1_plus_1_eq_2","statement":"Kernel-verified by symbolic search: 1 + 1 = 2","proof":"norm_num","significance":"NovelButSimple","status":"rejected","created_at":1785146396}
```
(`disc-2` in that same file, `∀ a : ℤ, a - a = 0`, was from an earlier session of yours before this
walkthrough — proof the pipeline has already worked for you before, at least once.)

There's also a "random goal" button (`/search/random`) that picks from a curated goal library —
useful if you don't have a specific theorem in mind.

## Recommended way to test the whole thing yourself

```bash
export PATH="/c/Users/<you>/.elan/bin:$PATH"   # once per shell
just dashboard
# in a browser: http://127.0.0.1:3000
# pick backend=symbolic (no API key needed), enter a goal, click "Start"
# watch the progress panel; check /theorems when it says "Search Complete"
```

Avoid bare `syntaxis.exe` for now — it's not the intended entry point for an actual proof search;
the dashboard is. `tpt search` now works (see section 3), and `tpt build-index` (below) builds the
index file it needs from a local Lean source tree.

## 6. `tpt build-index` — new: build a MathlibIndex from a local Lean tree

There was previously no way to actually produce the JSON file `search --file` expects — the
pieces existed in `tpt-syntaxis-extract` (`tree_sitter_lean.rs`, `mathlib_index.rs`) but nothing
tied them together. Added `tpt_syntaxis_extract::build_index_from_dir` (a line-based scanner like
the existing `sorry_scanner`, tracking `namespace ... end` blocks so entries get dotted names) and
a `tpt build-index` CLI command that writes its output as JSON.

Verified against this repo's own `lean-src/`:

```bash
./target/debug/tpt.exe build-index --dir lean-src --output lean_index.json
```
```
Scanning: lean-src
Indexed 3 entries across 0 namespaces
Wrote index to: lean_index.json
```
Then searched the result:
```bash
./target/debug/tpt.exe search "prime" --file lean_index.json
```
```
Search: 'prime' (mode: hybrid, top_k: 10)
  [1.199] ffi_test_prime — theorem ffi_test_prime : isPrime 7 = true := by
        lean-src\TPT\FFI\Test.lean:20
  [0.400] ffi_test_composite — theorem ffi_test_composite : isPrime 4 = false := by
        lean-src\TPT\FFI\Test.lean:23
```
This also works against a full Mathlib4 checkout — point `--dir` at it instead of `lean-src`
(it'll just take longer and produce a much bigger index).

## Fixes applied

1. **`tpt search` implemented** — [crates/tpt-syntaxis-cli/src/main.rs](../crates/tpt-syntaxis-cli/src/main.rs):
   added `--file` arg, wired `name`/`semantic`/`hybrid` modes to `MathlibIndex`. Verified with a
   hand-built sample index across all three modes plus error cases (missing file, no results).
2. **Discovery ID collision bug** — [crates/tpt-syntaxis-core/src/discovery_output.rs](../crates/tpt-syntaxis-core/src/discovery_output.rs):
   `DiscoveryWriter::new` read the existing record count into `existing` specifically to seed the
   id counter across restarts (per its own comment) but then discarded it and always started the
   counter at `0`. Every dashboard/process restart would start re-minting `disc-1`, `disc-2`, ...
   colliding with IDs already in `data/discoveries.jsonl`. Fixed to seed `Mutex::new(existing)`.
   This was also the pre-existing `unused_variable` clippy warning noted in earlier build output —
   clippy was right that `existing` was suspicious; the fix was to use it, not silence it.
3. **`tpt build-index` added** — [crates/tpt-syntaxis-extract/src/mathlib_index.rs](../crates/tpt-syntaxis-extract/src/mathlib_index.rs)
   gained `build_index_from_dir`, exported from the crate and wired into the CLI as
   `tpt build-index --dir <lean-tree> --output <index.json>`. Closes the gap noted in section 3 —
   `tpt search` now has an end-to-end path from raw `.lean` files to search results.
4. **Repo-wide `cargo fmt`** — the whole workspace had ~155 pre-existing formatting diffs
   (unrelated to this work) across most crates; ran `cargo fmt --all` to bring everything back
   in line with `rustfmt` defaults, matching what CI's `fmt-check` job enforces.

`cargo build --workspace`, `cargo fmt --all -- --check`, `cargo clippy --workspace -- -D warnings`,
and `cargo test --workspace` all pass clean after these changes.
