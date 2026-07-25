/-
  TPT Syntaxis — FFI Integration Test
  Tests the round-trip between Lean and Rust FFI functions.
  Run with: lake env lean --run Main.lean
-/

import TPT.FFI

#eval isPrime 2    -- should be true
#eval isPrime 7    -- should be true
#eval isPrime 4    -- should be false
#eval isPrime 1    -- should be false

#eval factorize 12  -- should be "2 2 3"
#eval factorize 100 -- should be "2 2 5 5"

#eval isPrime 97   -- should be true

-- Test that FFI functions are callable from Lean
theorem ffi_test_prime : isPrime 7 = true := by
  rfl

theorem ffi_test_composite : isPrime 4 = false := by
  rfl
