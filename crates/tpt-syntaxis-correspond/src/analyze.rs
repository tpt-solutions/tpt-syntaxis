//! Lightweight, dependency-free (only `regex`) text analysis used by the
//! correspondence checker.
//!
//! These heuristics deliberately trade completeness for precision: a faithful
//! formalization must never be flagged `Reject`, while a clearly broken one
//! (dropped quantifier, altered relation, dropped conditional) must be.

use regex::Regex;

/// Map natural-language relation phrases to the Lean token that must appear in
/// the formalization for it to be faithful.
const RELATION_MAP: &[(&str, &[&str])] = &[
    ("less than or equal", &["<=", "≤"]),
    ("greater than or equal", &[">=", "≥"]),
    ("strictly less than", &["<"]),
    ("strictly greater than", &[">"]),
    ("less than", &["<"]),
    ("greater than", &[">"]),
    ("at most", &["<=", "≤"]),
    ("at least", &[">=", "≥"]),
    ("non-negative", &["<="]),
    ("positive", &["<"]),
    ("equals", &["="]),
    ("equal to", &["="]),
    ("is equal to", &["="]),
    ("divides", &["∣", "dvd"]),
];

/// Map natural-language domain terms to the Lean identifier that should appear.
const TERM_MAP: &[(&str, &[&str])] = &[
    ("natural number", &["Nat"]),
    ("naturals", &["Nat"]),
    ("integer", &["Int"]),
    ("integers", &["Int"]),
    ("real number", &["Real"]),
    ("reals", &["Real"]),
    ("list", &["List"]),
];

fn quant_re() -> Regex {
    Regex::new(
        r"(?i)\b(for every|for all|for any|for each|every|each|any|given|let \w+ be|let \w+ is)\b",
    )
    .unwrap()
}
fn cond_re() -> Regex {
    Regex::new(r"(?i)\b(if|assuming|when|provided|given that|suppose|whenever)\b").unwrap()
}
fn binder_re() -> Regex {
    // Matches a binder group in (), {}, or []: `name : Type`.
    Regex::new(r"[\(\[\{]([^():\[\]{}]+:[^():\[\]{}]+)[\)\]\}]").unwrap()
}
fn relation_token_re() -> Regex {
    Regex::new(r"(<=|≥|>=|≤|<|>|=|≠|∣)").unwrap()
}

/// Count quantifier cues in an informal statement.
pub fn informal_quantifier_count(text: &str) -> usize {
    quant_re().find_iter(text).count()
}

/// Whether the informal statement asserts a conditional ("if … then …").
pub fn informal_has_condition(text: &str) -> bool {
    cond_re().is_match(text)
}

/// Relations present in the informal statement, each as the set of Lean tokens
/// that would faithfully represent it.
pub fn informal_relations(text: &str) -> Vec<(String, Vec<String>)> {
    let lower = text.to_lowercase();
    let mut out = Vec::new();
    for (phrase, tokens) in RELATION_MAP {
        if lower.contains(phrase) {
            out.push((
                phrase.to_string(),
                tokens.iter().map(|s| s.to_string()).collect(),
            ));
        }
    }
    out
}

/// Domain terms present in the informal statement, mapped to expected Lean tokens.
pub fn informal_terms(text: &str) -> Vec<(String, Vec<String>)> {
    let lower = text.to_lowercase();
    let mut out = Vec::new();
    for (phrase, tokens) in TERM_MAP {
        if lower.contains(phrase) {
            out.push((
                phrase.to_string(),
                tokens.iter().map(|s| s.to_string()).collect(),
            ));
        }
    }
    out
}

/// Reduce a Lean theorem declaration to its proposition body, dropping the
/// `theorem name` prefix and everything from `:=` onward.
///
/// Returns the header (`theorem name (binders) : proposition`) with the
/// `theorem`/`lemma` keyword and theorem name removed, so downstream analysis
/// can count binders and relation tokens without being confused by the leading
/// keyword.
pub fn normalize_lean(formal: &str) -> String {
    let s = formal.trim();
    let header = if let Some(idx) = s.find(":= ") {
        &s[..idx]
    } else {
        s
    };
    let header = header.trim();

    let after_kw = header
        .strip_prefix("theorem")
        .or_else(|| header.strip_prefix("lemma"))
        .unwrap_or(header);

    // Drop the theorem name (first whitespace-delimited token) if a keyword was
    // stripped. Remaining text is `(binders) : proposition`.
    let after_name = if after_kw != header {
        let trimmed = after_kw.trim_start();
        trimmed
            .split_once(char::is_whitespace)
            .map(|(_, rest)| rest.trim().to_string())
            .unwrap_or_default()
    } else {
        after_kw.to_string()
    };
    after_name
}

/// Number of explicit quantifier markers in a normalized Lean body:
/// binder groups `(x : T)` plus standalone `∀`/`forall` not already captured by
/// a binder group.
pub fn lean_quantifier_count(body: &str) -> usize {
    let binders = binder_re().find_iter(body).count();
    let standalone_forall = body.matches('∀').count() + body.matches("forall").count();
    binders + standalone_forall.saturating_sub(binders)
}

/// Whether the formal body contains an implication (`→`) or a hypothesis binder
/// (a binder whose type contains a relation/connective, i.e. a proposition).
pub fn lean_has_hypothesis(body: &str) -> bool {
    if body.contains('→') {
        return true;
    }
    for cap in binder_re().captures_iter(body) {
        let group = cap.get(1).map(|m| m.as_str()).unwrap_or("");
        if relation_token_re().is_match(group) {
            return true;
        }
    }
    false
}

/// All relation tokens present in a normalized Lean body.
pub fn lean_relation_tokens(body: &str) -> Vec<String> {
    relation_token_re()
        .find_iter(body)
        .map(|m| m.as_str().to_string())
        .collect()
}

/// Whether `needle` (a Lean token, possibly multi-char like "≤") appears in `hay`.
pub fn lean_contains_token(hay: &str, needle: &str) -> bool {
    hay.contains(needle)
}
