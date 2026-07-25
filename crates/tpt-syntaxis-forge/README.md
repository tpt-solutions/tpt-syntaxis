# tpt-syntaxis-forge

High-performance Rust math FFI for Lean 4.

Provides SAT/SMT solving, linear algebra, number theory, and graph algorithms exposed to Lean via C-FFI. Built for the TPT Syntaxis proof engine.

## FFI Functions

- `rust_sat_solve` / `rust_sat_check` — SAT/SMT solver interface
- `rust_is_prime` — Primality testing
- `rust_factorize` — Integer factorization

## License

MIT OR Apache-2.0
