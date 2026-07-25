use async_trait::async_trait;
use tpt_syntaxis_bridge::LeanTacticState;

use crate::config::BackendMode;

#[derive(Debug, Clone)]
pub enum BackendType {
    Symbolic,
    Ai,
    Hybrid,
}

#[async_trait]
pub trait DiscoveryBackend: Send + Sync {
    async fn suggest_tactics(
        &self,
        state: &LeanTacticState,
        n: usize,
    ) -> anyhow::Result<Vec<String>>;

    async fn suggest_conjectures(&self, context: &str) -> anyhow::Result<Vec<String>> {
        let _ = context;
        Ok(vec![])
    }

    fn backend_type(&self) -> BackendType;
}

pub fn backend_from_mode(mode: &BackendMode) -> Box<dyn DiscoveryBackend> {
    match mode {
        BackendMode::Symbolic => Box::new(SymbolicBackend::new()),
        BackendMode::Ai => Box::new(AiBackendPlaceholder),
        BackendMode::Hybrid => Box::new(HybridBackend::new()),
    }
}

// ── Symbolic Backend ──

pub struct SymbolicBackend {
    simp_lemmas: Vec<String>,
}

impl SymbolicBackend {
    pub fn new() -> Self {
        Self {
            simp_lemmas: builtin_simp_lemmas(),
        }
    }

    pub fn suggest_from_simp(&self, state: &LeanTacticState, n: usize) -> Vec<String> {
        let mut suggestions = Vec::new();
        for goal in &state.goals {
            let target = goal.target.to_lowercase();
            for lemma in &self.simp_lemmas {
                if target.contains(&lemma.to_lowercase())
                    || target.contains(&simp_lemma_trigger(lemma))
                {
                    suggestions.push(format!("simp [{}]", lemma));
                }
            }
        }
        // Fallback power tactics
        let power = ["norm_num", "ring", "omega", "linarith", "aesop"];
        for tactic in power {
            if suggestions.len() >= n {
                break;
            }
            if !suggestions.contains(&tactic.to_string()) {
                suggestions.push(tactic.to_string());
            }
        }
        suggestions.truncate(n);
        suggestions
    }
}

#[async_trait]
impl DiscoveryBackend for SymbolicBackend {
    async fn suggest_tactics(
        &self,
        state: &LeanTacticState,
        n: usize,
    ) -> anyhow::Result<Vec<String>> {
        Ok(self.suggest_from_simp(state, n))
    }

    fn backend_type(&self) -> BackendType {
        BackendType::Symbolic
    }
}

// ── AI Backend Placeholder ──

pub struct AiBackendPlaceholder;

#[async_trait]
impl DiscoveryBackend for AiBackendPlaceholder {
    async fn suggest_tactics(
        &self,
        _state: &LeanTacticState,
        _n: usize,
    ) -> anyhow::Result<Vec<String>> {
        Ok(vec!["sorry".to_string()])
    }

    fn backend_type(&self) -> BackendType {
        BackendType::Ai
    }
}

// ── Hybrid Backend ──

pub struct HybridBackend {
    symbolic: SymbolicBackend,
}

impl HybridBackend {
    pub fn new() -> Self {
        Self {
            symbolic: SymbolicBackend::new(),
        }
    }
}

#[async_trait]
impl DiscoveryBackend for HybridBackend {
    async fn suggest_tactics(
        &self,
        state: &LeanTacticState,
        n: usize,
    ) -> anyhow::Result<Vec<String>> {
        let mut suggestions = self.symbolic.suggest_from_simp(state, n);
        // In full implementation, compass suggestions would be prepended
        // For now, symbolic provides the core suggestions
        suggestions.truncate(n);
        Ok(suggestions)
    }

    async fn suggest_conjectures(&self, context: &str) -> anyhow::Result<Vec<String>> {
        // Placeholder: in full impl, uses SearchCompass
        let _ = context;
        Ok(vec![])
    }

    fn backend_type(&self) -> BackendType {
        BackendType::Hybrid
    }
}

fn builtin_simp_lemmas() -> Vec<String> {
    vec![
        "add_comm".to_string(),
        "add_assoc".to_string(),
        "mul_comm".to_string(),
        "mul_assoc".to_string(),
        "mul_zero".to_string(),
        "mul_one".to_string(),
        "add_zero".to_string(),
        "add_one".to_string(),
        "sub_self".to_string(),
        "div_self".to_string(),
        "neg_neg".to_string(),
        "Nat.add_comm".to_string(),
        "Nat.mul_comm".to_string(),
        "Nat.add_assoc".to_string(),
        "Nat.mul_assoc".to_string(),
        "Int.add_comm".to_string(),
        "Int.mul_comm".to_string(),
        "List.length_nil".to_string(),
        "List.length_cons".to_string(),
        "Option.isNone".to_string(),
        "Option.isSome".to_string(),
        "Bool.decide_eq_true_eq".to_string(),
        "decide".to_string(),
    ]
}

fn simp_lemma_trigger(lemma: &str) -> &str {
    match lemma {
        s if s.contains("comm") => "commut",
        s if s.contains("assoc") => "associ",
        s if s.contains("zero") => "zero",
        s if s.contains("one") => "one",
        s if s.contains("neg") => "neg",
        _ => "",
    }
}
