# Contributing to TPT Syntaxis

Thank you for your interest in contributing!

## Prerequisites

- Rust 1.82+ (pinned via `rust-toolchain.toml`)
- Lean 4 v4.12+ (managed via Elan, pinned via `lean-toolchain`)
- [Just](https://github.com/casey/just) command runner
- `OPENROUTER_API_KEY` environment variable for AI mode

## Development Setup

```bash
# Install Rust toolchain
rustup toolchain install 1.82.0

# Install Lean via Elan
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh

# Install Just
cargo install just

# Build everything
just build

# Run tests
just test
```

## Publishing

### crates.io

1. Set your `CARGO_REGISTRY_TOKEN`:
   ```bash
   cargo login <your-token>
   ```

2. Publish in dependency order:
   ```bash
   just publish-dry-run    # verify first
   cargo publish -p tpt-syntaxis-forge
   cargo publish -p tpt-syntaxis-extract
   cargo publish -p tpt-syntaxis-minimize
   cargo publish -p tpt-syntaxis-audit
   cargo publish -p tpt-syntaxis-bridge
   cargo publish -p tpt-syntaxis-core
   cargo publish -p tpt-syntaxis-publish
   ```

### GitHub Releases

Tag-triggered CI workflow handles automated publishing. See `.github/workflows/release.yml`.

## Code Style

- `cargo fmt --all` (enforced in CI)
- `cargo clippy --workspace -- -D warnings` (enforced in CI)
- No comments unless the WHY is non-obvious
- 100% Rust — no Python, no Node.js

## Architecture Principles

- Lean kernel is the sole source of truth for proof validity
- AI is optional and never trusted for correctness
- AI never writes proof code — only tactic suggestions or compass metadata
- Human-in-the-loop gate before publication

## License

By contributing, you agree that your contributions will be licensed under the same dual MIT/Apache-2.0 license.
