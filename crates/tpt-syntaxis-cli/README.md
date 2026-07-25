# tpt-syntaxis-cli

Command-line interface for TPT Syntaxis mathematical discovery engine.

## Installation

```bash
cargo install tpt-syntaxis-cli
```

## Usage

```bash
# Solve a theorem
tpt solve --goal "1 + 1 = 2" --mode symbolic

# Search a Mathlib index
tpt search "commutativity" --mode hybrid --top-k 5

# Minimize a proof
tpt minimize --file proof.lean

# Audit a proof
tpt audit "add_zero" --axioms "Nat.add_zero" --sorry-resolution

# Check sorry bounties
tpt bounties --file bounties.json

# Show version
tpt version
```

## License

MIT OR Apache-2.0
