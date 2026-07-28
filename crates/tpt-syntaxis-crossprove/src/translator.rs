use crate::tactics::TacticTranslator;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum Prover {
    Lean4,
    Coq,
    Isabelle,
}

impl std::fmt::Display for Prover {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Prover::Lean4 => write!(f, "Lean 4"),
            Prover::Coq => write!(f, "Coq"),
            Prover::Isabelle => write!(f, "Isabelle"),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TranslationResult {
    pub source: Prover,
    pub target: Prover,
    pub translated_code: String,
    pub confidence: f64,
    pub warnings: Vec<String>,
}

pub struct CrossProver {
    translator: TacticTranslator,
}

impl Default for CrossProver {
    fn default() -> Self {
        Self::new()
    }
}

impl CrossProver {
    pub fn new() -> Self {
        Self {
            translator: TacticTranslator::new(),
        }
    }

    pub fn translate(&self, code: &str, from: &Prover, to: &Prover) -> TranslationResult {
        if from == to {
            return TranslationResult {
                source: from.clone(),
                target: to.clone(),
                translated_code: code.to_string(),
                confidence: 1.0,
                warnings: vec![],
            };
        }

        match (from, to) {
            (Prover::Lean4, Prover::Coq) => self.lean_to_coq(code),
            (Prover::Lean4, Prover::Isabelle) => self.lean_to_isabelle(code),
            (Prover::Coq, Prover::Lean4) => self.coq_to_lean(code),
            (Prover::Coq, Prover::Isabelle) => self.coq_to_isabelle(code),
            (Prover::Isabelle, Prover::Lean4) => self.isabelle_to_lean(code),
            (Prover::Isabelle, Prover::Coq) => self.isabelle_to_coq(code),
            _ => unreachable!("same-prover case handled above"),
        }
    }

    fn lean_to_coq(&self, code: &str) -> TranslationResult {
        let mut translated = String::new();
        let mut warnings = Vec::new();
        let mut confidence = 0.8;

        for line in code.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("theorem ") {
                let rest = trimmed.strip_prefix("theorem ").unwrap_or(trimmed);
                translated.push_str(&format!("Theorem {}.\n", rest.replace(":=", ":\n  ")));
            } else if trimmed.starts_with("lemma ") {
                let rest = trimmed.strip_prefix("lemma ").unwrap_or(trimmed);
                translated.push_str(&format!("Lemma {}.\n", rest.replace(":=", ":\n  ")));
            } else {
                // Translate tactics
                let coq_tactic = self.translator.lean_tactic_to_coq(trimmed);
                translated.push_str(&format!("  {}\n", coq_tactic));
            }
        }

        if translated.contains("sorry") || translated.contains("admit") {
            warnings.push("Contains sorry/admit — not fully proven".to_string());
            confidence *= 0.5;
        }

        TranslationResult {
            source: Prover::Lean4,
            target: Prover::Coq,
            translated_code: translated,
            confidence,
            warnings,
        }
    }

    fn lean_to_isabelle(&self, code: &str) -> TranslationResult {
        let mut translated = String::new();
        let warnings = Vec::new();
        let confidence = 0.7;

        for line in code.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("theorem ") {
                let rest = trimmed.strip_prefix("theorem ").unwrap_or(trimmed);
                translated.push_str(&format!("theorem {}.\n", rest));
            } else {
                let isa_tactic = self.translator.lean_tactic_to_isabelle(trimmed);
                translated.push_str(&format!("  apply ({}).\n", isa_tactic));
            }
        }

        TranslationResult {
            source: Prover::Lean4,
            target: Prover::Isabelle,
            translated_code: translated,
            confidence,
            warnings,
        }
    }

    fn coq_to_lean(&self, code: &str) -> TranslationResult {
        let mut translated = String::new();
        let warnings = Vec::new();

        for line in code.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("Theorem ") || trimmed.starts_with("Lemma ") {
                let keyword = if trimmed.starts_with("Theorem") {
                    "theorem"
                } else {
                    "lemma"
                };
                let rest = trimmed
                    .split_whitespace()
                    .skip(1)
                    .collect::<Vec<&str>>()
                    .join(" ");
                translated.push_str(&format!("{} {}\n", keyword, rest));
            } else {
                let lean_tactic = self.translator.coq_tactic_to_lean(trimmed);
                translated.push_str(&format!("  {}\n", lean_tactic));
            }
        }

        TranslationResult {
            source: Prover::Coq,
            target: Prover::Lean4,
            translated_code: translated,
            confidence: 0.75,
            warnings,
        }
    }

    fn coq_to_isabelle(&self, code: &str) -> TranslationResult {
        TranslationResult {
            source: Prover::Coq,
            target: Prover::Isabelle,
            translated_code: format!("(* Translated from Coq *)\n{}", code),
            confidence: 0.5,
            warnings: vec!["Direct Coq→Isabelle translation is approximate".to_string()],
        }
    }

    fn isabelle_to_lean(&self, code: &str) -> TranslationResult {
        TranslationResult {
            source: Prover::Isabelle,
            target: Prover::Lean4,
            translated_code: format!("-- Translated from Isabelle\n{}", code),
            confidence: 0.6,
            warnings: vec!["Direct Isabelle→Lean translation is approximate".to_string()],
        }
    }

    fn isabelle_to_coq(&self, code: &str) -> TranslationResult {
        TranslationResult {
            source: Prover::Isabelle,
            target: Prover::Coq,
            translated_code: format!("(* Translated from Isabelle *)\n{}", code),
            confidence: 0.5,
            warnings: vec!["Direct Isabelle→Coq translation is approximate".to_string()],
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lean_to_coq() {
        let crossprover = CrossProver::new();
        let result = crossprover.translate(
            "theorem add_comm (a b : Nat) : a + b = b + a := by\n  simp [Nat.add_comm]",
            &Prover::Lean4,
            &Prover::Coq,
        );
        assert_eq!(result.source, Prover::Lean4);
        assert_eq!(result.target, Prover::Coq);
        assert!(result.translated_code.contains("Theorem"));
        assert!(result.confidence > 0.0);
    }

    #[test]
    fn test_same_prover() {
        let crossprover = CrossProver::new();
        let result = crossprover.translate("theorem x : True", &Prover::Lean4, &Prover::Lean4);
        assert_eq!(result.confidence, 1.0);
        assert!(result.warnings.is_empty());
    }

    #[test]
    fn test_sorry_detected() {
        let crossprover = CrossProver::new();
        let result =
            crossprover.translate("theorem x : True := sorry", &Prover::Lean4, &Prover::Coq);
        assert!(result.warnings.iter().any(|w| w.contains("sorry")));
        assert!(result.confidence < 0.8);
    }
}
