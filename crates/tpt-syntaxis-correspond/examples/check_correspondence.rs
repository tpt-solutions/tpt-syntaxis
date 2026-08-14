use tpt_syntaxis_correspond::check_correspondence;

/// Demonstrate the faithfulness gate on a few built-in pairs.
///
/// Usage: cargo run -p tpt-syntaxis-correspond --example check_correspondence
fn main() {
    let pairs: Vec<(&str, &str, bool)> = vec![
        (
            "For every natural number n, n is strictly less than 2 to the power n.",
            "theorem nat_lt_pow_two (n : Nat) : n < 2 ^ n := by sorry",
            true,
        ),
        (
            "For all integers a, b, and c, if a divides b and a divides c, then a divides b plus c.",
            "theorem int_dvd_add {a b c : Int} (h1 : a ∣ b) (h2 : a ∣ c) : a ∣ (b + c) := by sorry",
            true,
        ),
        // Broken: relation altered from < to =.
        (
            "For every natural number n, n is strictly less than 2 to the power n.",
            "theorem bad (n : Nat) : n = 2 ^ n := by sorry",
            false,
        ),
        // Broken: conditional hypothesis dropped.
        (
            "For all integers a and b, if a is positive then a times b is positive.",
            "theorem bad (a b : Int) : 0 < a * b := by sorry",
            false,
        ),
    ];

    for (inform, formal, expect_faithful) in pairs {
        let report = check_correspondence(inform, formal);
        let ok = report.faithful == expect_faithful;
        println!(
            "[{}] faithful={} (expected {}) — {} issues",
            if ok { "PASS" } else { "FAIL" },
            report.faithful,
            expect_faithful,
            report.issues.len()
        );
        for issue in &report.issues {
            println!(
                "    - [{:?}/{:?}] {}",
                issue.kind, issue.severity, issue.message
            );
        }
    }
}
