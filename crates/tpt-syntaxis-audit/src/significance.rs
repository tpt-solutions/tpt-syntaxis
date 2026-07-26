use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum Significance {
    Trivial,
    KnownVariant,
    NovelButSimple,
    NovelAndDeep,
    OpenProblem,
}

impl std::fmt::Display for Significance {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Trivial => write!(f, "Trivial"),
            Self::KnownVariant => write!(f, "Known Variant"),
            Self::NovelButSimple => write!(f, "Novel But Simple"),
            Self::NovelAndDeep => write!(f, "Novel And Deep"),
            Self::OpenProblem => write!(f, "Open Problem"),
        }
    }
}

pub struct SignificanceClassifier {
    trivial_threshold: usize,
    deep_indicators: Vec<String>,
}

impl Default for SignificanceClassifier {
    fn default() -> Self {
        Self::new()
    }
}

impl SignificanceClassifier {
    pub fn new() -> Self {
        Self {
            trivial_threshold: 2,
            deep_indicators: vec![
                "induction".to_string(),
                "cases".to_string(),
                "constructor".to_string(),
                "split".to_string(),
                "omega".to_string(),
                "linarith".to_string(),
            ],
        }
    }

    pub fn classify(
        &self,
        proof_steps: usize,
        is_sorry_resolution: bool,
        uses_deep_strategy: bool,
        is_known_variant: bool,
    ) -> Significance {
        if is_sorry_resolution {
            return Significance::OpenProblem;
        }

        if proof_steps <= self.trivial_threshold {
            return Significance::Trivial;
        }

        if is_known_variant {
            return Significance::KnownVariant;
        }

        if uses_deep_strategy && proof_steps > 5 {
            return Significance::NovelAndDeep;
        }

        Significance::NovelButSimple
    }

    pub fn uses_deep_strategy(&self, tactics: &[String]) -> bool {
        tactics
            .iter()
            .any(|t| self.deep_indicators.iter().any(|d| t.contains(d)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_classify_open_problem() {
        let classifier = SignificanceClassifier::new();
        let sig = classifier.classify(10, true, true, false);
        assert_eq!(sig, Significance::OpenProblem);
    }

    #[test]
    fn test_classify_trivial() {
        let classifier = SignificanceClassifier::new();
        let sig = classifier.classify(1, false, false, false);
        assert_eq!(sig, Significance::Trivial);
    }

    #[test]
    fn test_classify_deep() {
        let classifier = SignificanceClassifier::new();
        let sig = classifier.classify(10, false, true, false);
        assert_eq!(sig, Significance::NovelAndDeep);
    }

    #[test]
    fn test_uses_deep_strategy() {
        let classifier = SignificanceClassifier::new();
        assert!(classifier.uses_deep_strategy(&["induction a".to_string()]));
        assert!(!classifier.uses_deep_strategy(&["simp".to_string(), "done".to_string()]));
    }
}
