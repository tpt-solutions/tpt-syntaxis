use serde::{Deserialize, Serialize};

/// Category of a faithfulness violation between an informal statement and a
/// Lean formalization.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum IssueKind {
    /// A quantifier present in the informal text is missing from the formalization.
    DroppedQuantifier,
    /// A conditional/"if" hypothesis in the informal text is missing from the formalization.
    DroppedHypothesis,
    /// The relation (equals / less-than / divides / ...) was altered or dropped.
    RelationMismatch,
    /// A domain term from the informal text has no representation in the formalization.
    MissingTerm,
    /// The formalization asserts a hypothesis the informal statement did not imply.
    ExtraHypothesis,
}

/// How severely an issue breaks faithfulness.
///
/// `Reject` issues mean the formalization is *not* faithful and must be sent
/// back for re-drafting. `Warn` issues are suspicious but may be legitimate
/// translation choices (e.g. renaming a term).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Severity {
    Warn,
    Reject,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FaithfulnessIssue {
    pub kind: IssueKind,
    pub severity: Severity,
    pub message: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CorrespondenceReport {
    pub faithful: bool,
    pub issues: Vec<FaithfulnessIssue>,
}

impl CorrespondenceReport {
    /// True when no `Reject`-severity issue was raised.
    pub fn is_faithful(&self) -> bool {
        self.issues.iter().all(|i| i.severity != Severity::Reject)
    }

    pub fn rejects(&self) -> Vec<&FaithfulnessIssue> {
        self.issues
            .iter()
            .filter(|i| i.severity == Severity::Reject)
            .collect()
    }
}
