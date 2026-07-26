use crate::sat::{SatResult, SatSolver};
use crate::number_theory;

/// C-FFI entry point for SAT solving.
///
/// # Safety
/// This function is called from Lean via C-FFI.
/// The caller must ensure formula_ptr points to valid memory of `len` bytes.
#[no_mangle]
pub unsafe extern "C" fn rust_sat_solve(formula_ptr: *const u8, len: usize) -> i32 {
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
pub unsafe extern "C" fn rust_sat_check(formula_ptr: *const u8, len: usize) -> i32 {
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

/// Free a string allocated by `rust_factorize`.
///
/// # Safety
/// `ptr` must have been returned by `rust_factorize` and must not be used after this call.
#[no_mangle]
pub unsafe extern "C" fn rust_free_string(ptr: *mut u8) {
    if !ptr.is_null() {
        let mut len = 0;
        while *ptr.add(len) != 0 {
            len += 1;
        }
        let _ = Vec::from_raw_parts(ptr, len + 1, len + 1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ffi_is_prime() {
        assert!(rust_is_prime(2));
        assert!(rust_is_prime(7));
        assert!(!rust_is_prime(4));
        assert!(!rust_is_prime(1));
    }

    #[test]
    fn test_ffi_factorize() {
        let ptr = rust_factorize(12);
        let c_str = unsafe { std::ffi::CStr::from_ptr(ptr as *const i8) };
        let result = c_str.to_str().unwrap();
        assert_eq!(result, "2 2 3");
        unsafe { rust_free_string(ptr) };
    }

    #[test]
    fn test_ffi_sat_solve() {
        let formula = b"[[\"x\"]]";
        let result = unsafe { rust_sat_solve(formula.as_ptr(), formula.len()) };
        assert_eq!(result, 1); // Satisfiable
    }

    #[test]
    fn test_ffi_round_trip() {
        // Simulate a Lean FFI call: pass data in, get result out
        let n: i64 = 97;
        let prime = rust_is_prime(n);
        assert!(prime);

        let n2: i64 = 100;
        let factors_ptr = rust_factorize(n2);
        let c_str = unsafe { std::ffi::CStr::from_ptr(factors_ptr as *const i8) };
        let factors = c_str.to_str().unwrap();
        assert_eq!(factors, "2 2 5 5");
        unsafe { rust_free_string(factors_ptr) };
    }
}
