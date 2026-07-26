# tpt-syntaxis-cli

Command-line interface for TPT Syntaxis — the `tpt` binary.

## Overview

`tpt-syntaxis-cli` provides a unified command-line interface to all TPT Syntaxis capabilities: solving theorems, searching Mathlib, minimizing proofs, auditing safety, and managing sorry bounties.

## Installation

```bash
cargo install tpt-syntaxis-cli
```

## Commands

### `tpt solve` — Solve a theorem goal

```bash
tpt solve --goal "1 + 1 = 2" --mode symbolic
tpt solve --goal "a + b = b + a" --mode hybrid
```

Modes: `symbolic` (zero cost), `ai` (OpenRouter), `hybrid` (compass + symbolic)

### `tpt search` — Search a Mathlib index

```bash
tpt search "commutativity" --mode hybrid --top-k 5
```

Modes: `name` (exact), `semantic` (TF-IDF), `hybrid` (combined)

### `tpt minimize` — Minimize a proof

```bash
tpt minimize --file proof.lean
```

### `tpt audit` — Audit a proof for safety

```bash
tpt audit "add_zero" --axioms "Nat.add_zero" --sorry-resolution
```

### `tpt bounties` — Manage sorry bounties

```bash
tpt bounties --file bounties.json
```

### `tpt version` — Show version

```bash
tpt version
```

## License

MIT OR Apache-2.0
