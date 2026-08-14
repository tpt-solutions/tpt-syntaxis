use crate::analyze::*;
use crate::report::{FaithfulnessIssue, IssueKind, Severity};

/// Check whether a Lean `formal` statement is a faithful formalization of an
/// `informal` statement.
///
/// The checker is deliberately conservative: it only raises `Reject`-severity
/// issues for clear, unambiguous faithfulness breaks (a quantifier, conditional
/// hypothesis, or relation that is missing or altered). Ambiguous signals
/// (a domain term that may have been legitimately renamed) are `Warn`-only.
pub fn check_correspondence(informal: &str, formal: &str) -> crate::report::CorrespondenceReport {
    let mut issues = Vec::new();

    let body = normalize_lean(formal);

    // 1. Quantifier correspondence.
    if informal_quantifier_count(informal) > 0 && lean_quantifier_count(&body) == 0 {
        issues.push(FaithfulnessIssue {
            kind: IssueKind::DroppedQuantifier,
            severity: Severity::Reject,
            message: "informal statement is quantified but the formalization has no binders/∀"
                .to_string(),
        });
    }

    // 2. Conditional hypothesis correspondence.
    if informal_has_condition(informal) && !lean_has_hypothesis(&body) {
        issues.push(FaithfulnessIssue {
            kind: IssueKind::DroppedHypothesis,
            severity: Severity::Reject,
            message:
                "informal statement is conditional but formalization has no hypothesis/implication"
                    .to_string(),
        });
    }

    // 3. Relation preservation. Each relation named in the informal text must be
    //    represented by at least one of its expected Lean tokens.
    let lean_tokens = lean_relation_tokens(&body);
    for (phrase, expected) in informal_relations(informal) {
        // "non-negative" / "positive" are inequality relations anchored at 0, so
        // also require the literal "0 <=" / "0 <=" / "0 <" context (not merely
        // any inequality).
        let present = match phrase.as_str() {
            "non-negative" => body.contains("0 <=") || body.contains("0 ≤"),
            "positive" => body.contains("0 <"),
            _ => expected
                .iter()
                .any(|tok| lean_tokens.iter().any(|t| t == tok)),
        };
        if !present {
            issues.push(FaithfulnessIssue {
                kind: IssueKind::RelationMismatch,
                severity: Severity::Reject,
                message: format!(
                    "informal relation \"{}\" not found in formalization (expected one of {:?})",
                    phrase, expected
                ),
            });
        }
    }

    // 4. Inequality/equality sanity: a formal `≠` with no informal "not equal"
    //    is a likely scope alteration.
    if body.contains('≠')
        && !informal.to_lowercase().contains("not equal")
        && !informal.to_lowercase().contains("unequal")
        && !informal.to_lowercase().contains("different")
    {
        issues.push(FaithfulnessIssue {
            kind: IssueKind::RelationMismatch,
            severity: Severity::Reject,
            message: "formalization uses ≠ but informal statement does not assert inequality"
                .to_string(),
        });
    }

    // 5. Domain-term coverage (Warn only).
    for (phrase, expected) in informal_terms(informal) {
        let present = expected.iter().any(|tok| body.contains(tok.as_str()));
        if !present {
            issues.push(FaithfulnessIssue {
                kind: IssueKind::MissingTerm,
                severity: Severity::Warn,
                message: format!(
                    "informal term \"{}\" has no representation in formalization (expected {:?})",
                    phrase, expected
                ),
            });
        }
    }

    let faithful = issues.iter().all(|i| i.severity != Severity::Reject);
    crate::report::CorrespondenceReport { faithful, issues }
}
