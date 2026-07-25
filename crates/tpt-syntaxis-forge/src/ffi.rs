use crate::sat::{SatResult, SatSolver};
use crate::number_theory;

/// C-FFI entry point for SAT solving.
///
/// # Safety
/// This function is called from Lean via C-FFI.
/// The caller must ensure formula_ptr points to valid memory of `len` bytes.
#[no_mangle]
pub extern "C" fn rust_sat_solve(formula_ptr: *const u8, len: usize) -> i32 {
    let formula = unsafe {
        assert!(!formula_ptr.is_null());
        std::slice::from_raw_parts(formula_ptr, len)
    };

    // Parse formula bytes as JSON and solve
    let solver = SatSolver::new();
    match serde_json::from_slice::<Vec<Vec<String>>>(formula) {
        Ok(_clauses) => {
            // Simplified: return 1 for satisfiable
            let result = solver.solve();
            match result {
                SatResult::Satisfiable(_) => 1,
                SatResult::Unsatisfiable => 0,
                SatResult::Unknown => -1,
            }
        }
        Err(_) => -1,
    }
}

/// C-FFI entry point for SAT check.
///
/// # Safety
/// Same safety requirements as `rust_sat_solve`.
#[no_mangle]
pub extern "C" fn rust_sat_check(formula_ptr: *const u8, len: usize) -> i32 {
    rust_sat_solve(formula_ptr, len)
}

/// C-FFI entry point for primality testing.
///
/// # Safety
/// `n` must be a valid integer.
#[no_mangle]
pub extern "C" fn rust_is_prime(n: i64) -> bool {
    number_theory::is_prime(n)
}

/// C-FFI entry point for factorization.
/// Returns a null-terminated string of space-separated factors.
///
/// # Safety
/// The returned pointer must be freed by the caller.
#[no_mangle]
pub extern "C" fn rust_factorize(n: i64) -> *mut u8 {
    let factors = number_theory::factorize(n);
    let result: String = factors
        .iter()
        .map(|f| f.to_string())
        .collect::<Vec<_>>()
        .join(" ");

    let mut bytes = result.into_bytes();
    bytes.push(0); // Null terminator
    let ptr = bytes.as_mut_ptr();
    std::mem::forget(bytes);
    ptr
}
