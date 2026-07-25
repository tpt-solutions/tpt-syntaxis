use serde::{Deserialize, Serialize};

use crate::axiom_checker::{AxiomChecker, AxiomReport};
use crate::significance::{Significance, SignificanceClassifier};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofAudit {
    pub theorem_name: String,
    pub statement: String,
    pub proof_text: String,
    pub axiom_report: AxiomReport,
    pub significance: Significance,
    pub definitions_are_standard: bool,
    pub is_kernel_verified: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AuditResult {
    pub passed: bool,
    pub audit: ProofAudit,
    pub issues: Vec<String>,
}

pub struct Auditor {
    axiom_checker: AxiomChecker,
    significance_classifier: SignificanceClassifier,
    standard_definitions: Vec<String>,
}

impl Auditor {
    pub fn new() -> Self {
        Self {
            axiom_checker: AxiomChecker::new(),
            significance_classifier: SignificanceClassifier::new(),
            standard_definitions: standard_mathlib_definitions(),
        }
    }

    pub fn audit(
        &self,
        theorem_name: &str,
        statement: &str,
        proof_text: &str,
        axioms: &[String],
        proof_steps: usize,
        is_sorry_resolution: bool,
        is_kernel_verified: bool,
    ) -> AuditResult {
        let axiom_report = self.axiom_checker.check(axioms);

        let uses_deep = self.significance_classifier.uses_deep_strategy(
            &proof_text
                .lines()
                .map(|l| l.trim().to_string())
                .collect::<Vec<String>>(),
        );

        let significance = self.significance_classifier.classify(
            proof_steps,
            is_sorry_resolution,
            uses_deep,
            false, // is_known_variant - would need Mathlib index lookup
        );

        let definitions_are_standard = self.check_definitions(statement);

        let mut issues = Vec::new();

        if !axiom_report.dangerous_axioms.is_empty() {
            issues.push(format!(
                "Uses dangerous axioms: {}",
                axiom_report.dangerous_axioms.join(", ")
            ));
        }

        if !definitions_are_standard {
            issues.push("Uses non-standard definitions".to_string());
        }

        if !is_kernel_verified {
            issues.push("Not verified by Lean kernel".to_string());
        }

        let audit = ProofAudit {
            theorem_name: theorem_name.to_string(),
            statement: statement.to_string(),
            proof_text: proof_text.to_string(),
            axiom_report,
            significance,
            definitions_are_standard,
            is_kernel_verified,
        };

        AuditResult {
            passed: issues.is_empty() && is_kernel_verified,
            audit,
            issues,
        }
    }

    fn check_definitions(&self, statement: &str) -> bool {
        let words: Vec<&str> = statement.split_whitespace().collect();
        words.iter().all(|w| {
            self.standard_definitions.iter().any(|d| d == w)
                || w.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.' || c == '\'' || c == ':' || c == '(' || c == ')' || c == '+' || c == '-' || c == '*' || c == '=' || c == ',' || c == ';' || c == '→' || c == '↔' || c == '≤' || c == '≥' || c == '⊓' || c == '⊔')
        })
    }
}

fn standard_mathlib_definitions() -> Vec<String> {
    vec![
        "Nat".to_string(),
        "Int".to_string(),
        "Real".to_string(),
        "Fin".to_string(),
        "List".to_string(),
        "Vec".to_string(),
        "Option".to_string(),
        "Prod".to_string(),
        "Sum".to_string(),
        "Bool".to_string(),
        "Prop".to_string(),
        "Type".to_string(),
        "Sort".to_string(),
        "decide".to_string(),
        "sorry".to_string(),
        "True".to_string(),
        "False".to_string(),
        "And".to_string(),
        "Or".to_string(),
        "Not".to_string(),
        "Iff".to_string(),
        "Eq".to_string(),
        "HEq".to_string(),
        "Exists".to_string(),
        "forall".to_string(),
        "fun".to_string(),
        "theorem".to_string(),
        "lemma".to_string(),
        "def".to_string(),
        "by".to_string(),
        "have".to_string(),
        "let".to_string(),
        "exact".to_string(),
        "apply".to_string(),
        "intro".to_string(),
        "cases".to_string(),
        "induction".to_string(),
        "constructor".to_string(),
        "simp".to_string(),
        "rw".to_string(),
        "simp_rw".to_string(),
        "norm_num".to_string(),
        "ring".to_string(),
        "omega".to_string(),
        "linarith".to_string(),
        "aesop".to_string(),
        "trivial".to_string(),
        "done".to_string(),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_audit_passes() {
        let auditor = Auditor::new();
        let result = auditor.audit(
            "add_zero",
            "theorem add_zero (a : Nat) : a + 0 = a",
            "simp [Nat.add_zero]",
            &["Nat.add_zero".to_string()],
            1,
            false,
            true,
        );
        assert!(result.passed);
        assert_eq!(result.issues.len(), 0);
    }

    #[test]
    fn test_audit_fails_on_unsafe() {
        let auditor = Auditor::new();
        let result = auditor.audit(
            "test",
            "theorem test : True",
            "sorry",
            &["sorry".to_string()],
            1,
            false,
            true,
        );
        assert!(!result.passed);
        assert!(!result.issues.is_empty());
    }
}
