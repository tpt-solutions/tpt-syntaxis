use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TacticProof {
    pub theorem_name: String,
    pub statement: String,
    pub steps: Vec<TacticStep>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TacticStep {
    pub tactic: String,
    pub line_number: usize,
    pub is_opening: bool,
}

impl TacticProof {
    pub fn parse(lean_code: &str) -> Self {
        let lines: Vec<&str> = lean_code.lines().collect();
        let mut steps = Vec::new();
        let mut theorem_name = String::new();
        let mut statement = String::new();

        for (idx, line) in lines.iter().enumerate() {
            let trimmed = line.trim();

            if trimmed.starts_with("theorem ") || trimmed.starts_with("lemma ") {
                theorem_name = trimmed
                    .split_whitespace()
                    .nth(1)
                    .unwrap_or("unknown")
                    .split(|c: char| c.is_whitespace() || c == ':')
                    .next()
                    .unwrap_or("unknown")
                    .to_string();
                statement = trimmed.to_string();
            } else if !trimmed.is_empty()
                && !trimmed.starts_with("--")
                && !trimmed.starts_with("by")
                && !trimmed.starts_with("theorem")
                && !trimmed.starts_with("lemma")
                && !trimmed.starts_with("where")
            {
                let is_opening = is_opening_tactic(trimmed);
                steps.push(TacticStep {
                    tactic: trimmed.to_string(),
                    line_number: idx + 1,
                    is_opening,
                });
            }
        }

        Self {
            theorem_name,
            statement,
            steps,
        }
    }

    pub fn step_count(&self) -> usize {
        self.steps.len()
    }

    pub fn tactic_list(&self) -> Vec<&str> {
        self.steps.iter().map(|s| s.tactic.as_str()).collect()
    }

    pub fn to_lean(&self) -> String {
        let mut result = format!("{} := by\n", self.statement);
        for step in &self.steps {
            result.push_str(&format!("  {}\n", step.tactic));
        }
        result
    }
}

fn is_opening_tactic(tactic: &str) -> bool {
    matches!(
        tactic,
        "intro"
            | "cases"
            | "induction"
            | "constructor"
            | "apply"
            | "exact"
            | "have"
            | "let"
            | "rcases"
            | "obtain"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse() {
        let code = r#"theorem add_zero (a : Nat) : a + 0 = a := by
  simp [Nat.add_zero]
  done"#;
        let proof = TacticProof::parse(code);
        assert_eq!(proof.theorem_name, "add_zero");
        assert_eq!(proof.steps.len(), 2);
        assert_eq!(proof.steps[0].tactic, "simp [Nat.add_zero]");
    }

    #[test]
    fn test_to_lean() {
        let proof = TacticProof {
            theorem_name: "test".to_string(),
            statement: "theorem test : 1 + 1 = 2".to_string(),
            steps: vec![TacticStep {
                tactic: "norm_num".to_string(),
                line_number: 1,
                is_opening: false,
            }],
        };
        let lean = proof.to_lean();
        assert!(lean.contains("norm_num"));
    }
}
