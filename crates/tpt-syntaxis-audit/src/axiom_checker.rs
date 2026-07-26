use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AxiomReport {
    pub axioms_used: Vec<String>,
    pub dangerous_axioms: Vec<String>,
    pub is_constructive: bool,
    pub warnings: Vec<String>,
}

pub struct AxiomChecker {
    dangerous: Vec<String>,
}

impl Default for AxiomChecker {
    fn default() -> Self {
        Self::new()
    }
}

impl AxiomChecker {
    pub fn new() -> Self {
        Self {
            dangerous: vec![
                "Classical.choice".to_string(),
                "propext".to_string(),
                "Quot.sound".to_string(),
                "sorry".to_string(),
            ],
        }
    }

    pub fn check(&self, axioms: &[String]) -> AxiomReport {
        let dangerous: Vec<String> = axioms
            .iter()
            .filter(|a| self.dangerous.contains(a))
            .cloned()
            .collect();

        let is_constructive = dangerous.is_empty()
            && !axioms.iter().any(|a| a.contains("Classical"));

        let mut warnings = Vec::new();
        for axiom in &dangerous {
            warnings.push(match axiom.as_str() {
                "Classical.choice" => {
                    "Non-constructive axiom used (Axiom of Choice)".to_string()
                }
                "propext" => {
                    "Propositional extensionality used — may not hold in HoTT".to_string()
                }
                "Quot.sound" => {
                    "Quotient soundness used — may have computational implications".to_string()
                }
                "sorry" => {
                    "Proof contains sorry — NOT VERIFIED by Lean kernel".to_string()
                }
                _ => format!("Unknown dangerous axiom: {}", axiom),
            });
        }

        AxiomReport {
            axioms_used: axioms.to_vec(),
            dangerous_axioms: dangerous,
            is_constructive,
            warnings,
        }
    }

    pub fn is_safe(&self, axioms: &[String]) -> bool {
        let report = self.check(axioms);
        report.dangerous_axioms.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_safe_proof() {
        let checker = AxiomChecker::new();
        let report = checker.check(&["Nat.add_comm".to_string(), "Nat.mul_comm".to_string()]);
        assert!(report.is_constructive);
        assert!(report.dangerous_axioms.is_empty());
    }

    #[test]
    fn test_unsafe_proof() {
        let checker = AxiomChecker::new();
        let report = checker.check(&[
            "Classical.choice".to_string(),
            "sorry".to_string(),
        ]);
        assert!(!report.is_constructive);
        assert_eq!(report.dangerous_axioms.len(), 2);
        assert_eq!(report.warnings.len(), 2);
    }
}
