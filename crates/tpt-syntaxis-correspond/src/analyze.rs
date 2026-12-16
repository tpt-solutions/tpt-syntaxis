//! Lightweight, dependency-free (only `regex`) text analysis used by the
//! correspondence checker.
//!
//! These heuristics deliberately trade completeness for precision: a faithful
//! formalization must never be flagged `Reject`, while a clearly broken one
//! (dropped quantifier, altered relation, dropped conditional) must be.
//!
//! The relation and term maps can be extended at runtime via
//! [`extend_relation_map`] and [`extend_term_map`], allowing downstream
//! crates or configuration files to add domain-specific phrases without
//! modifying this crate.

use regex::Regex;
use std::collections::HashMap;
use std::sync::{LazyLock, RwLock};

/// Map natural-language relation phrases to the Lean token that must appear in
/// the formalization for it to be faithful.
const BUILTIN_RELATION_MAP: &[(&str, &[&str])] = &[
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
    ("congruent", &["≡", "Congruent"]),
    ("coprime", &["Nat.Coprime", "Int.gcd"]),
    ("prime", &["Nat.Prime", "Int.prime"]),
    ("factor", &["∣", "dvd"]),
    ("multiple", &["∣", "dvd"]),
    // A square may be written as a power or as a product of the base with itself.
    ("square", &["^ 2", "pow_two", "*"]),
    ("cube", &["^ 3", "pow_three"]),
    ("power", &["^", "pow"]),
    ("root", &["Real.sqrt", "Nat.sqrt"]),
    ("absolute value", &["abs", "|", "Int.abs", "Nat.abs"]),
    ("modulo", &["%", "mod", "Nat.mod", "Int.emod"]),
    ("remainder", &["%", "mod", "Nat.mod", "Int.emod"]),
    ("factorial", &["Nat.factorial", "factorial"]),
    ("binomial", &["Nat.choose", "choose"]),
    ("permutation", &["perm", "Equiv"]),
    ("combination", &["choose", "Nat.choose"]),
];

/// Map natural-language domain terms to the Lean identifier that should appear.
const BUILTIN_TERM_MAP: &[(&str, &[&str])] = &[
    ("natural number", &["Nat"]),
    ("naturals", &["Nat"]),
    ("integer", &["Int"]),
    ("integers", &["Int"]),
    ("real number", &["Real"]),
    ("reals", &["Real"]),
    ("list", &["List"]),
    ("sequence", &["List", "Seq"]),
    ("set", &["Set", "Finset"]),
    ("function", &["Function", "→"]),
    ("map", &["Map", "Function"]),
    ("group", &["Group", "AddGroup", "MulGroup"]),
    ("ring", &["Ring", "Semiring"]),
    ("field", &["Field", "DivisionRing"]),
    ("vector space", &["Module", "VectorSpace"]),
    ("matrix", &["Matrix"]),
    ("polynomial", &["Polynomial"]),
    ("ideal", &["Ideal"]),
    ("topology", &["TopologicalSpace", "Topology"]),
    ("metric space", &["MetricSpace", "Dist"]),
    ("normed space", &["NormedSpace", "Norm"]),
    ("inner product", &["InnerProductSpace", "⟪", "⟫"]),
    ("derivative", &["deriv", "HasDerivAt"]),
    ("integral", &["integral", "intervalIntegral"]),
    ("limit", &["Filter.Tendsto", "tendsto"]),
    ("continuity", &["Continuous", "ContinuousAt"]),
    ("differentiability", &["Differentiable", "HasDerivAt"]),
    ("series", &["Summable", "TSum"]),
    ("sum", &["∑", "Finset.sum"]),
    ("product", &["∏", "Finset.prod"]),
    ("union", &["∪", "Set.union", "Finset.union"]),
    ("intersection", &["∩", "Set.inter", "Finset.inter"]),
    ("subset", &["⊆", "Set.Subset"]),
    ("superset", &["⊇", "Set.Subset"]),
    ("cardinality", &["Finset.card", "Set.Infinite", "Cardinal"]),
    ("finite", &["Finset", "Set.Finite"]),
    ("infinite", &["Set.Infinite", "Infinite"]),
    ("countable", &["Countable", "Encodable"]),
    ("order", &["Preorder", "PartialOrder", "LinearOrder"]),
    ("lattice", &["Lattice", "Sup", "Inf"]),
    ("boolean algebra", &["Bool", "BooleanAlgebra"]),
    ("probability", &["Probability", "MeasureTheory"]),
    ("expectation", &["Expectation", "Integral"]),
    ("variance", &["Variance"]),
    ("random variable", &["RandomVariable", "MeasureTheory"]),
];

// Thread-safe, lazily-initialized maps that can be extended at runtime.
static RELATION_MAP: LazyLock<RwLock<HashMap<String, Vec<String>>>> = LazyLock::new(|| {
    let mut map = HashMap::new();
    for (phrase, tokens) in BUILTIN_RELATION_MAP {
        map.insert(
            phrase.to_string(),
            tokens.iter().map(|s| s.to_string()).collect(),
        );
    }
    RwLock::new(map)
});

static TERM_MAP: LazyLock<RwLock<HashMap<String, Vec<String>>>> = LazyLock::new(|| {
    let mut map = HashMap::new();
    for (phrase, tokens) in BUILTIN_TERM_MAP {
        map.insert(
            phrase.to_string(),
            tokens.iter().map(|s| s.to_string()).collect(),
        );
    }
    RwLock::new(map)
});

/// Extend the relation map with additional phrase → Lean token mappings.
/// This is idempotent: duplicate phrases are overwritten with the new tokens.
pub fn extend_relation_map(extra: &[(&str, &[&str])]) {
    let mut map = RELATION_MAP.write().unwrap();
    for (phrase, tokens) in extra {
        map.insert(
            phrase.to_string(),
            tokens.iter().map(|s| s.to_string()).collect(),
        );
    }
}

/// Extend the term map with additional phrase → Lean token mappings.
/// This is idempotent: duplicate phrases are overwritten with the new tokens.
pub fn extend_term_map(extra: &[(&str, &[&str])]) {
    let mut map = TERM_MAP.write().unwrap();
    for (phrase, tokens) in extra {
        map.insert(
            phrase.to_string(),
            tokens.iter().map(|s| s.to_string()).collect(),
        );
    }
}

/// Load relation/term maps from a JSON configuration file.
/// The file should contain two objects: `relations` and `terms`, each mapping
/// phrases to arrays of expected Lean tokens.
pub fn load_maps_from_json(path: &std::path::Path) -> anyhow::Result<()> {
    let content = std::fs::read_to_string(path)?;
    let config: serde_json::Value = serde_json::from_str(&content)?;

    if let Some(relations) = config.get("relations").and_then(|v| v.as_object()) {
        insert_owned(&RELATION_MAP, relations);
    }
    if let Some(terms) = config.get("terms").and_then(|v| v.as_object()) {
        insert_owned(&TERM_MAP, terms);
    }
    Ok(())
}

fn insert_owned(
    target: &RwLock<HashMap<String, Vec<String>>>,
    entries: &serde_json::Map<String, serde_json::Value>,
) {
    let mut map = target.write().unwrap();
    for (phrase, tokens) in entries {
        let tokens = tokens
            .as_array()
            .map(|arr| {
                arr.iter()
                    .filter_map(|x| x.as_str())
                    .map(String::from)
                    .collect()
            })
            .unwrap_or_default();
        map.insert(phrase.clone(), tokens);
    }
}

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
    let map = RELATION_MAP.read().unwrap();
    let mut out = Vec::new();
    for (phrase, tokens) in map.iter() {
        if lower.contains(phrase) {
            out.push((phrase.clone(), tokens.clone()));
        }
    }
    out
}

/// Domain terms present in the informal statement, mapped to expected Lean tokens.
pub fn informal_terms(text: &str) -> Vec<(String, Vec<String>)> {
    let lower = text.to_lowercase();
    let map = TERM_MAP.read().unwrap();
    let mut out = Vec::new();
    for (phrase, tokens) in map.iter() {
        if lower.contains(phrase) {
            out.push((phrase.clone(), tokens.clone()));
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
    let header = if let Some(idx) = s.find(":=") {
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

/// Whether the Lean token `tok` appears in `body` as an operator of its own.
///
/// Plain substring matching would let `=` match inside `<=` or `:=` and `<`
/// match inside `<=`, so those operators are checked against their neighbours.
pub fn lean_has_token(body: &str, tok: &str) -> bool {
    body.match_indices(tok).any(|(i, _)| {
        let before = body[..i].chars().last();
        let after = body[i + tok.len()..].chars().next();
        match tok {
            "=" => !matches!(before, Some('<' | '>' | ':' | '!' | '=')) && after != Some('='),
            "<" | ">" => after != Some('='),
            _ => true,
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn relation_map_can_be_extended() {
        extend_relation_map(&[("custom relation", &["Custom"])]);

        let _lower = "this has a custom relation in it".to_lowercase();
        let map = RELATION_MAP.read().unwrap();
        assert!(map.contains_key("custom relation"));
        assert_eq!(map.get("custom relation").unwrap(), &["Custom".to_string()]);
    }

    #[test]
    fn term_map_can_be_extended() {
        extend_term_map(&[("custom term", &["CustomTerm"])]);

        let _lower = "this has a custom term in it".to_lowercase();
        let map = TERM_MAP.read().unwrap();
        assert!(map.contains_key("custom term"));
        assert_eq!(map.get("custom term").unwrap(), &["CustomTerm".to_string()]);
    }

    #[test]
    fn informal_relations_finds_extended() {
        extend_relation_map(&[("is divisible by", &["∣", "dvd"])]);
        let relations = informal_relations("a is divisible by b");
        assert!(relations.iter().any(|(p, _)| p == "is divisible by"));
    }

    #[test]
    fn informal_terms_finds_extended() {
        extend_term_map(&[("custom type", &["CustomType"])]);
        let terms = informal_terms("for every custom type x");
        assert!(terms.iter().any(|(p, _)| p == "custom type"));
    }
}
