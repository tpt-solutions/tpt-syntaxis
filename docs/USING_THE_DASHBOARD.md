# Using the Dashboard: A Practical Walkthrough

This is the "how do I actually use this thing" guide. `README.md` covers the
high-level pitch and architecture; this doc is the step-by-step path from a
fresh checkout to seeing real, kernel-verified results in the dashboard, plus
a troubleshooting checklist for the failure modes that actually happen in
practice.

## 1. One-time environment check

Before anything else, open a **new** terminal (not one that was already open
before you installed Rust/Lean/just) and confirm all four tools resolve:

```bash
cargo --version
just --version
lake --version
lean --version
```

If `lake`/`lean` don't resolve: Elan installs them to `~/.elan/bin`
(`C:\Users\<you>\.elan\bin` on Windows). That directory has to be on your
`PATH`. This is the single most common cause of "the dashboard runs but I
never get any results" — see [Troubleshooting](#troubleshooting) below for
why.

## 2. Build

```bash
just build
```

First build fetches Mathlib and its prebuilt `.olean` cache
(`lake exe cache get`) — several GB, can take a while. Subsequent builds are
incremental.

## 3. Recommended first run

Use symbolic mode for your first run — it costs nothing and has no external
dependency (no `OPENROUTER_API_KEY` needed):

```bash
just dashboard
```

Open `http://127.0.0.1:3000`. Use the search box, the 🎲 **Surprise Me**
button, or the **Discover Goals** (`/discover`) category cards to pick a goal
and start a search.

**Don't rely on bare `just run` as your first step** — it only searches
whatever static goal is in `config.toml`'s `[search] initial_goal`, it has no
way to take a goal as a CLI argument, and if that field is ever emptied out
again it will fail immediately with "No goal set." The dashboard's search
form always sets the goal explicitly before running, so it doesn't have this
problem.

## 4. What "results" actually look like today

Set your expectations correctly: the **symbolic** backend is a heuristic beam
search over simp-lemma matches plus a handful of power tactics (`norm_num`,
`simp`, `ring`, `omega`, `linarith`). It can only close goals that those
tactics can already prove more or less directly — things like
`1 + 1 = 2` or `∀ a, a - a = 0`. It will not produce deep, novel theorems on
its own.

If you want more ambitious conjectures and proof strategies, you need
**hybrid** mode with a real OpenRouter API key (see [§6](#6-enabling-hybridai-mode)).
Until that's configured, "a couple of trivial norm_num-provable facts" *is*
the correct, working output of symbolic mode — not a bug.

## 5. Reading the dashboard

- `/theorems` and the home page list intentionally **hide** anything with
  `status == "rejected"` — rejected items aren't gone, they're just filtered
  out of the list view. You can still open one directly at
  `/theorems/:id` if you know its id.
- **Accept** — mark as verified and ready for submission.
- **Reject** — discard (not significant enough, wrong, etc.) — hides it from
  listings per above.
- **Flag for Submission** — queue for Mathlib PR / arXiv / journal.

## 6. Enabling hybrid/AI mode

1. Get an API key from [openrouter.ai](https://openrouter.ai).
2. Set it either as an environment variable (`OPENROUTER_API_KEY`) before
   starting the dashboard, or via the dashboard's own `/settings` page
   (which also lets you browse the live OpenRouter model catalog and pick
   specific models per role — conjecture/tactic/compass).
3. Set `backend = "hybrid"` (or `"ai"`) in `config.toml`'s `[discovery]`
   section, or switch it from the dashboard.

## Troubleshooting

**Search finishes but produces 0 new discoveries.** Every candidate proof the
search engine finds is compiled against the real Lean kernel
(`lake env lean`) before it's ever recorded — that's the whole point of this
project (see `CONTRIBUTING.md`: the kernel is the sole source of truth). If
that step can't run or the proof doesn't actually check, the candidate is
silently discarded — no error surfaces in the dashboard UI itself. Check
`data/progress.json` and the terminal/log output the dashboard was started
from for one of:
- `"Kernel verification could not run"` — `lake`/`lean` isn't on `PATH` for
  the dashboard's process, or the Lean project hasn't been built
  (`just build-lean`). Fix your `PATH` (see [§1](#1-one-time-environment-check))
  and restart the dashboard from a fresh terminal — `PATH` changes don't
  apply to already-running processes.
- `"Kernel verification FAILED"` — the heuristic search claimed success but
  the proof didn't actually check. This is expected occasionally; it's the
  system working as designed (rejecting a false positive), not a bug.

**`just run` errors with "No goal set".** `search.initial_goal` in
`config.toml` is empty and there's no CLI flag to supply one for that
command. Either set `initial_goal` in `config.toml`, or just use the
dashboard's search form instead, which always sets a goal explicitly.

**`tpt search` errors about a missing/required file.** `tpt search` requires
a `--file <mathlib_index.json>` pointing at a `MathlibIndex` JSON. Generate
one first with `tpt build-index --dir lean-src --output mathlib_index.json`.

**Hybrid/AI search errors out immediately.** Confirm `OPENROUTER_API_KEY` is
set and valid, and that `config.toml`'s `[ai.openrouter]` model ids are ones
your OpenRouter account can actually call.

## CLI reference

| Command | Purpose | Key args |
|---|---|---|
| `tpt solve` | Print suggested tactics for a goal (heuristic only — not kernel-verified) | `--goal <string>`, `--mode symbolic\|ai\|hybrid` |
| `tpt search` | Name/semantic/hybrid search over a prebuilt Mathlib index | `<query>`, `--mode name\|semantic\|hybrid`, `--top-k`, `--file <index.json>` (required) |
| `tpt build-index` | Scan a directory of `.lean` files and write a `MathlibIndex` JSON for `tpt search --file` | `--dir <dir>`, `--output` (default `mathlib_index.json`) |
| `tpt minimize` | Compress a proof's tactic-step count | `--file <proof.lean>` |
| `tpt audit` | Run axiom/significance checks on a named theorem | `<name>`, `--axioms "a,b,c"`, `--sorry-resolution` |
| `tpt bounties` | List/manage the sorry-bounty board | `--file` (default `bounties.json`) |
| `tpt version` | Print crate version + license | — |
