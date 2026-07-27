# TPT Syntaxis — Build Commands

[windows]
set shell := ["pwsh", "-NoProfile", "-Command", "$env:PATH = \"$env:USERPROFILE\\.elan\\bin;$env:PATH\";"]

[unix]
set shell := ["sh", "-c"]

# Show available commands
help:
    @just --list

# Build Rust workspace (Lean requires Elan — run `just build-lean` separately)
build: build-rust

# Build Lean project only (requires Elan + lake on PATH)
build-lean:
    lake build

# Build Rust workspace only
build-rust:
    cargo build --workspace

# Run all Rust tests
test:
    cargo test --workspace

# Run Lean tests
test-lean:
    lake env lean --run lean-src/Main.lean

# Run clippy with warnings as errors
clippy:
    cargo clippy --workspace -- -D warnings

# Format all code
fmt:
    cargo fmt --all

# Check formatting without modifying
fmt-check:
    cargo fmt --all -- --check

# Run the discovery engine
run:
    cargo run -p tpt-syntaxis-core --bin syntaxis

# Start the review dashboard
dashboard:
    cargo run -p tpt-syntaxis-dashboard --bin syntaxis-dashboard

# Install the CLI globally
install-cli:
    cargo install --path crates/tpt-syntaxis-cli

# Verify crates.io publishing
publish-dry-run:
    cargo publish --dry-run -p tpt-syntaxis-forge
    cargo publish --dry-run -p tpt-syntaxis-extract
    cargo publish --dry-run -p tpt-syntaxis-crossprove
    cargo publish --dry-run -p tpt-syntaxis-minimize
    cargo publish --dry-run -p tpt-syntaxis-audit
    cargo publish --dry-run -p tpt-syntaxis-bridge
    cargo publish --dry-run -p tpt-syntaxis-profile
    cargo publish --dry-run -p tpt-syntaxis-viz
    cargo publish --dry-run -p tpt-syntaxis-coverage
    cargo publish --dry-run -p tpt-syntaxis-suggest
    cargo publish --dry-run -p tpt-syntaxis-core
    cargo publish --dry-run -p tpt-syntaxis-publish
    cargo publish --dry-run -p tpt-syntaxis-dashboard
    cargo publish --dry-run -p tpt-syntaxis-cli

# Clean build artifacts
clean:
    cargo clean
    lake clean
