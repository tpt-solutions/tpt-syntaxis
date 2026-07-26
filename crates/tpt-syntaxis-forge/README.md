# tpt-syntaxis-forge

High-performance Rust math FFI for Lean 4 — SAT/SMT solving, number theory, and linear algebra.

## Overview

`tpt-syntaxis-forge` provides mathematical algorithms implemented in pure Rust, exposed to Lean 4 via C-FFI. This enables the formal verification engine to call high-performance solvers without leaving the trusted kernel boundary.

## Modules

### SAT Solver (`sat.rs`)
- DPLL-based satisfiability solver
- Unit propagation and conflict detection
- Returns `Satisfiable(assignments)` | `Unsatisfiable` | `Unknown`

### Number Theory (`number_theory.rs`)
- `is_prime(n)` — Optimized trial division primality test
- `factorize(n)` — Integer factorization
- `gcd(a, b)` — Greatest common divisor
- `extended_gcd(a, b)` — Extended GCD returning (g, x, y) such that ax + by = g
- `mod_pow(base, exp, m)` — Modular exponentiation

### Linear Algebra (`linalg.rs`)
- `Matrix` struct with multiply, transpose, determinant
- `solve_linear_system(a, b)` — Gaussian elimination solver
- Determinant computation via cofactor expansion

### C-FFI (`ffi.rs`)
- `rust_sat_solve` / `rust_sat_check` — SAT solver entry points
- `rust_is_prime` — Primality testing
- `rust_factorize` — Factorization (returns allocated string)
- `rust_free_string` — Memory deallocation for FFI-allocated strings

## Lean Integration

```lean
-- Lean-side declarations (lean-src/TPT/FFI/Init.lean)
@[extern "rust_sat_solve"]
opaque satSolve : ByteArray → Int

@[extern "rust_is_prime"]
opaque isPrime : Int → Bool
```

## Quick Start

```rust
use tpt_syntaxis_forge::{is_prime, factorize, SatSolver};

// Number theory
assert!(is_prime(97));
assert_eq!(factorize(12), vec![2, 2, 3]);

// SAT solving
let mut solver = SatSolver::new();
solver.add_clause(vec![literal("x", false)]);
let result = solver.solve();
```

## Safety

All FFI functions use `#[no_mangle] extern "C"` with documented preconditions. The `rust_free_string` function properly reconstructs and drops the Vec allocated by `rust_factorize`.

## License

MIT OR Apache-2.0
