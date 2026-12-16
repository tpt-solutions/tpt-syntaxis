//! Informal <-> formal faithfulness checking for Mathlib autoformalization.
//!
//! The Lean kernel is the sole arbiter of *proof* correctness, but it says
//! nothing about whether a formalized statement actually means what the informal
//! source claimed. `tpt-syntaxis-correspond` flags the classic faithfulness
//! breaks an LLM-drafted formalization can introduce: dropped or altered
//! quantifiers, dropped conditional hypotheses, and altered relations/scope.
//!
//! The checker is deterministic and rule-based, so it can run as a hard gate
//! before any proof attempt (Phase 3) without calling an LLM.

pub mod analyze;
pub mod checker;
pub mod report;

pub use analyze::{
    informal_has_condition, informal_quantifier_count, informal_relations, informal_terms,
    lean_contains_token, lean_has_hypothesis, lean_has_token, lean_quantifier_count,
    lean_relation_tokens, normalize_lean,
};
pub use checker::check_correspondence;
pub use report::{CorrespondenceReport, FaithfulnessIssue, IssueKind, Severity};
