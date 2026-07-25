/-
  TPT Syntaxis — FFI Declarations
  Lean-side opaque declarations that bind to Rust FFI functions.
  Each Rust function is exposed via `@[extern "..."]`.
-/

-- SMT solver interface
@[extern "rust_sat_solve"]
opaque satSolve (formula : @& ByteArray) : Int

-- SMT check (satisfiable or not)
@[extern "rust_sat_check"]
opaque satCheck (formula : @& ByteArray) : Int

-- Number theory: primality test
@[extern "rust_is_prime"]
opaque isPrime (n : @& Int) : Bool

-- Number theory: factorization
@[extern "rust_factorize"]
opaque factorize (n : @& Int) : String
