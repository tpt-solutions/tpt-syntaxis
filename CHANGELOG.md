# Changelog

All notable changes to TPT Syntaxis will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - 2026-07-25

### Added
- Initial workspace scaffold with 8 crates
- `tpt-syntaxis-bridge`: Lean 4 LSP/JSON-RPC bridge
- `tpt-syntaxis-core`: Orchestrator, Search Compass, search algorithms
- `tpt-syntaxis-forge`: SMT/math FFI for Lean 4
- `tpt-syntaxis-extract`: Data pipeline and Mathlib extraction
- `tpt-syntaxis-minimize`: Proof compression
- `tpt-syntaxis-audit`: Axiom checking and significance filtering
- `tpt-syntaxis-publish`: Publication pipeline
- `tpt-syntaxis-dashboard`: Web review UI (axum + HTMX)
- Lean 4 FFI declarations
- CI/CD with GitHub Actions
- `config.toml` master configuration
