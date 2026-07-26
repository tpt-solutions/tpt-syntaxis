pub struct TacticTranslator;

impl Default for TacticTranslator {
    fn default() -> Self {
        Self::new()
    }
}

impl TacticTranslator {
    pub fn new() -> Self {
        Self
    }

    pub fn lean_tactic_to_coq(&self, tactic: &str) -> String {
        match tactic {
            "simp" | "simp [...]" => "simpl".to_string(),
            "norm_num" => "lia".to_string(),
            "ring" => "ring".to_string(),
            "omega" => "lia".to_string(),
            "linarith" => "lia".to_string(),
            "aesop" => "auto".to_string(),
            "trivial" => "auto".to_string(),
            "constructor" => "split".to_string(),
            "intro" => "intros".to_string(),
            "exact" => "exact".to_string(),
            "apply" => "apply".to_string(),
            "rw" => "rewrite".to_string(),
            "sorry" => "admit".to_string(),
            "done" => "Qed.".to_string(),
            _ => format!("(* untranslated: {} *)", tactic),
        }
    }

    pub fn lean_tactic_to_isabelle(&self, tactic: &str) -> String {
        match tactic {
            "simp" | "simp [...]" => "simp".to_string(),
            "norm_num" => "arith".to_string(),
            "ring" => "algebra".to_string(),
            "omega" => "arith".to_string(),
            "linarith" => "arith".to_string(),
            "aesop" => "auto".to_string(),
            "trivial" => "rule_tac TrueI".to_string(),
            "constructor" => "rule_tac conjI".to_string(),
            "intro" => "rule impI".to_string(),
            "exact" => "assumption".to_string(),
            "apply" => "rule".to_string(),
            "rw" => "subst".to_string(),
            "sorry" => "sorry".to_string(),
            "done" => "done".to_string(),
            _ => format!("(* untranslated: {} *)", tactic),
        }
    }

    pub fn coq_tactic_to_lean(&self, tactic: &str) -> String {
        match tactic {
            "simpl" => "simp".to_string(),
            "lia" => "omega".to_string(),
            "ring" => "ring".to_string(),
            "auto" => "aesop".to_string(),
            "intros" => "intro".to_string(),
            "split" => "constructor".to_string(),
            "exact" => "exact".to_string(),
            "apply" => "apply".to_string(),
            "rewrite" => "rw".to_string(),
            "admit" => "sorry".to_string(),
            "Qed." => "done".to_string(),
            _ => format!("/* untranslated: {} */", tactic),
        }
    }

    pub fn isabelle_tactic_to_lean(&self, tactic: &str) -> String {
        match tactic {
            "simp" => "simp".to_string(),
            "arith" => "omega".to_string(),
            "algebra" => "ring".to_string(),
            "auto" => "aesop".to_string(),
            "assumption" => "exact".to_string(),
            "rule" => "apply".to_string(),
            "subst" => "rw".to_string(),
            "sorry" => "sorry".to_string(),
            "done" => "done".to_string(),
            _ => format!("/* untranslated: {} */", tactic),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lean_to_coq_tactics() {
        let t = TacticTranslator::new();
        assert_eq!(t.lean_tactic_to_coq("norm_num"), "lia");
        assert_eq!(t.lean_tactic_to_coq("simp"), "simpl");
        assert_eq!(t.lean_tactic_to_coq("sorry"), "admit");
        assert_eq!(t.lean_tactic_to_coq("ring"), "ring");
    }

    #[test]
    fn test_lean_to_isabelle_tactics() {
        let t = TacticTranslator::new();
        assert_eq!(t.lean_tactic_to_isabelle("norm_num"), "arith");
        assert_eq!(t.lean_tactic_to_isabelle("simp"), "simp");
        assert_eq!(t.lean_tactic_to_isabelle("sorry"), "sorry");
    }

    #[test]
    fn test_coq_to_lean_tactics() {
        let t = TacticTranslator::new();
        assert_eq!(t.coq_tactic_to_lean("lia"), "omega");
        assert_eq!(t.coq_tactic_to_lean("simpl"), "simp");
        assert_eq!(t.coq_tactic_to_lean("admit"), "sorry");
    }
}
