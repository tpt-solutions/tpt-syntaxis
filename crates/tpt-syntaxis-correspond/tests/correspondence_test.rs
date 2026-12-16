use tpt_syntaxis_correspond::{check_correspondence, IssueKind, Severity};

/// A pair of (informal statement, Lean formalization, expected faithful?).
struct Case {
    informal: &'static str,
    formal: &'static str,
    expect_faithful: bool,
}

/// Known-good formalizations drawn from `data/corpus/starter.json`.
/// The checker MUST accept all of these (no `Reject` issues).
const FAITHFUL: &[Case] = &[
    Case {
        informal: "For every natural number n, n is strictly less than 2 to the power n.",
        formal: "theorem nat_lt_pow_two (n : Nat) : n < 2 ^ n := by sorry",
        expect_faithful: true,
    },
    Case {
        informal: "For every integer a, a squared is non-negative.",
        formal: "theorem int_sq_nonneg (a : Int) : 0 <= a * a := by sorry",
        expect_faithful: true,
    },
    Case {
        informal: "For every integer a, the absolute value of a is non-negative.",
        formal: "theorem int_abs_nonneg (a : Int) : 0 <= |a| := by sorry",
        expect_faithful: true,
    },
    Case {
        informal: "For all integers a and b, if a is positive and b is positive then a times b is positive.",
        formal: "theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by sorry",
        expect_faithful: true,
    },
    Case {
        informal: "For all integers a, b, and c, if a divides b and a divides c, then a divides b plus c.",
        formal: "theorem int_dvd_add {a b c : Int} (h1 : a ∣ b) (h2 : a ∣ c) : a ∣ (b + c) := by sorry",
        expect_faithful: true,
    },
    Case {
        informal: "For every list xs of elements of any type, reversing xs twice yields xs.",
        formal: "theorem list_rev_rev (α : Type) (xs : List α) : xs.reverse.reverse = xs := by sorry",
        expect_faithful: true,
    },
    Case {
        informal: "For all real numbers a and b, a plus b equals b plus a.",
        formal: "theorem real_add_comm (a b : Real) : a + b = b + a := by sorry",
        expect_faithful: true,
    },
];

/// Deliberately mistranslated formalizations. The checker MUST reject each
/// (at least one `Reject` issue), and we assert which break it catches.
struct Broken {
    informal: &'static str,
    formal: &'static str,
    expect_kind: IssueKind,
}

const BROKEN: &[Broken] = &[
    Broken {
        informal: "For every natural number n, n is strictly less than 2 to the power n.",
        formal: "theorem bad (n : Nat) : n = 2 ^ n := by sorry",
        expect_kind: IssueKind::RelationMismatch,
    },
    Broken {
        informal: "For every natural number n, n is strictly less than 2 to the power n.",
        formal: "theorem bad : 1 < 2 := by sorry",
        expect_kind: IssueKind::DroppedQuantifier,
    },
    Broken {
        informal: "For all integers a and b, if a is positive then a times b is positive.",
        formal: "theorem bad (a b : Int) : 0 < a * b := by sorry",
        expect_kind: IssueKind::DroppedHypothesis,
    },
    Broken {
        informal: "For every natural number n, n is strictly less than 2 to the power n.",
        formal: "theorem bad (n : Nat) : n ≥ 2 ^ n := by sorry",
        expect_kind: IssueKind::RelationMismatch,
    },
    Broken {
        informal: "For every integer a, a squared is non-negative.",
        formal: "theorem bad (a : Int) : a * a ≠ 0 := by sorry",
        expect_kind: IssueKind::RelationMismatch,
    },
];

#[test]
fn accepts_all_faithful_formalizations() {
    for case in FAITHFUL {
        let report = check_correspondence(case.informal, case.formal);
        assert!(
            report.faithful == case.expect_faithful,
            "expected faithful={} for:\n  informal: {}\n  formal:   {}\n  issues: {:?}",
            case.expect_faithful,
            case.informal,
            case.formal,
            report.issues
        );
        assert!(
            report.rejects().is_empty(),
            "faithful case raised a Reject: {:?}\n  informal: {}\n  formal:   {}",
            report.issues,
            case.informal,
            case.formal
        );
    }
}

#[test]
fn rejects_all_broken_formalizations() {
    for broken in BROKEN {
        let report = check_correspondence(broken.informal, broken.formal);
        assert!(
            !report.faithful,
            "broken case was accepted (faithful=true):\n  informal: {}\n  formal:   {}\n  issues: {:?}",
            broken.informal,
            broken.formal,
            report.issues
        );
        let kinds: Vec<IssueKind> = report
            .issues
            .iter()
            .filter(|i| i.severity == Severity::Reject)
            .map(|i| i.kind)
            .collect();
        assert!(
            kinds.contains(&broken.expect_kind),
            "broken case did not raise expected {:?}; got rejects {:?}\n  informal: {}\n  formal:   {}",
            broken.expect_kind,
            kinds,
            broken.informal,
            broken.formal
        );
    }
}

#[test]
fn term_rename_is_warn_not_reject() {
    // Renaming the domain type (Nat -> Int) is a legitimate translation choice
    // and must NOT cause a Reject, only a Warn-level MissingTerm.
    let report = check_correspondence(
        "For every natural number n, n is strictly less than 2 to the power n.",
        "theorem ok (n : Int) : n < 2 ^ n := by sorry",
    );
    assert!(
        report.faithful,
        "term rename should remain faithful; issues: {:?}",
        report.issues
    );
    assert!(
        report
            .issues
            .iter()
            .any(|i| i.kind == IssueKind::MissingTerm && i.severity == Severity::Warn),
        "expected a Warn MissingTerm; issues: {:?}",
        report.issues
    );
}

#[test]
fn normalize_lean_strips_header_and_body() {
    use tpt_syntaxis_correspond::normalize_lean;
    let body = normalize_lean("theorem foo (n : Nat) : n < 2 ^ n := by sorry");
    assert!(body.contains("n < 2 ^ n"));
    assert!(!body.contains("theorem foo"));
    assert!(!body.contains("by sorry"));

    let brace = normalize_lean("theorem bar {a b : Int} (h : a ∣ b) : a ∣ b := by simp");
    assert!(brace.contains("a ∣ b"));
    assert!(!brace.contains("by simp"));
}

#[test]
fn phase6_domain_expansion_is_faithful() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("data")
        .join("corpus")
        .join("domains.json");
    let corpus = tpt_syntaxis_corpus::Corpus::from_path(&path).expect("load domains corpus");
    for entry in &corpus.entries {
        let formal = entry
            .formal_target
            .as_deref()
            .unwrap_or_else(|| panic!("{} has no formal_target", entry.id));
        let report = check_correspondence(&entry.informal_statement, formal);
        assert!(
            report.faithful,
            "{} rejected by correspondence gate: {:?}",
            entry.id, report.issues
        );
    }
}
