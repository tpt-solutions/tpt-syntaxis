pub struct GoalPattern {
    pub has_arithmetic: bool,
    pub has_ordering: bool,
    pub has_equality: bool,
    pub has_algebraic_structure: bool,
    pub has_list_operations: bool,
    pub has_logic: bool,
}

impl GoalPattern {
    pub fn analyze(goal: &str) -> Self {
        let lower = goal.to_lowercase();
        Self {
            has_arithmetic: lower.contains('+')
                || lower.contains('*')
                || lower.contains('-')
                || lower.contains('/')
                || lower.contains('%'),
            has_ordering: lower.contains('≤')
                || lower.contains('≥')
                || lower.contains('<')
                || lower.contains('>')
                || lower.contains("<=")
                || lower.contains(">="),
            has_equality: lower.contains('=') && !lower.contains('≠'),
            has_algebraic_structure: lower.contains("group")
                || lower.contains("ring")
                || lower.contains("field")
                || lower.contains("monoid")
                || lower.contains("semiring"),
            has_list_operations: lower.contains("list")
                || lower.contains("array")
                || lower.contains("vec")
                || lower.contains("map")
                || lower.contains("filter"),
            has_logic: lower.contains("and")
                || lower.contains("or")
                || lower.contains("not")
                || lower.contains("implies")
                || lower.contains("iff")
                || lower.contains('∃')
                || lower.contains('∀')
                || lower.contains('→')
                || lower.contains("not"),
        }
    }

    pub fn suggested_tactics(&self) -> Vec<(String, f64)> {
        let mut tactics = Vec::new();

        if self.has_arithmetic {
            tactics.push(("norm_num".to_string(), 0.9));
            tactics.push(("ring".to_string(), 0.8));
        }
        if self.has_ordering {
            tactics.push(("omega".to_string(), 0.85));
            tactics.push(("linarith".to_string(), 0.8));
        }
        if self.has_equality {
            tactics.push(("simp".to_string(), 0.7));
            tactics.push(("refl".to_string(), 0.6));
        }
        if self.has_algebraic_structure {
            tactics.push(("simp".to_string(), 0.75));
            tactics.push(("ring".to_string(), 0.7));
        }
        if self.has_list_operations {
            tactics.push(("simp".to_string(), 0.8));
            tactics.push(("induction".to_string(), 0.6));
        }
        if self.has_logic {
            tactics.push(("constructor".to_string(), 0.7));
            tactics.push(("intro".to_string(), 0.65));
        }

        // Fallback
        if tactics.is_empty() {
            tactics.push(("aesop".to_string(), 0.5));
            tactics.push(("simp".to_string(), 0.5));
        }

        tactics.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));
        tactics
    }

    pub fn description(&self) -> String {
        let mut parts = Vec::new();
        if self.has_arithmetic {
            parts.push("arithmetic");
        }
        if self.has_ordering {
            parts.push("ordering");
        }
        if self.has_equality {
            parts.push("equality");
        }
        if self.has_algebraic_structure {
            parts.push("algebraic");
        }
        if self.has_list_operations {
            parts.push("list");
        }
        if self.has_logic {
            parts.push("logic");
        }

        if parts.is_empty() {
            "general".to_string()
        } else {
            parts.join(", ")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_arithmetic_pattern() {
        let pattern = GoalPattern::analyze("a + b = b + a");
        assert!(pattern.has_arithmetic);
        assert!(pattern.has_equality);
        assert!(!pattern.has_ordering);

        let tactics = pattern.suggested_tactics();
        assert!(tactics.iter().any(|(t, _)| t == "norm_num"));
    }

    #[test]
    fn test_ordering_pattern() {
        let pattern = GoalPattern::analyze("a ≤ b → b ≥ a");
        assert!(pattern.has_ordering);
        assert!(pattern.has_logic);

        let tactics = pattern.suggested_tactics();
        assert!(tactics.iter().any(|(t, _)| t == "omega"));
    }
}
