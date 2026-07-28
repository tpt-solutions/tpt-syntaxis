use async_trait::async_trait;
use tpt_syntaxis_bridge::LeanTacticState;

use crate::config::BackendMode;

#[derive(Debug, Clone)]
pub enum BackendType {
    Symbolic,
    Ai,
    Hybrid,
}

/// Result of evaluating a tactic state: value + tactic priors.
#[derive(Debug, Clone)]
pub struct StateEvaluation {
    /// Heuristic value in [0, 1] — probability of solving from this state
    pub value: f64,
    /// (tactic, prior_probability) pairs sorted by descending prior
    pub policy: Vec<(String, f64)>,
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

    /// Heuristic value estimation for a state [0, 1].
    /// Default: 1.0 if goals empty, 0.0 otherwise.
    fn estimate_value(&self, state: &LeanTacticState) -> f64 {
        if state.is_goals_empty() {
            1.0
        } else {
            0.0
        }
    }

    /// Weighted tactic suggestions with prior probabilities for PUCT.
    /// Default: uniform priors from `suggest_tactics`.
    async fn suggest_tactics_weighted(
        &self,
        state: &LeanTacticState,
        n: usize,
    ) -> anyhow::Result<Vec<(String, f64)>> {
        let tactics = self.suggest_tactics(state, n).await?;
        let prior = if tactics.is_empty() {
            0.0
        } else {
            1.0 / tactics.len() as f64
        };
        Ok(tactics.into_iter().map(|t| (t, prior)).collect())
    }

    /// Fast hash for transposition detection. Default: hash of sorted goal targets.
    fn state_hash(&self, state: &LeanTacticState) -> u64 {
        use std::collections::hash_map::DefaultHasher;
        use std::hash::{Hash, Hasher};
        let mut hasher = DefaultHasher::new();
        let mut targets: Vec<&str> = state.goals.iter().map(|g| g.target.as_str()).collect();
        targets.sort();
        for t in targets {
            t.hash(&mut hasher);
        }
        hasher.finish()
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

impl Default for SymbolicBackend {
    fn default() -> Self {
        Self::new()
    }
}

impl SymbolicBackend {
    pub fn new() -> Self {
        Self {
            simp_lemmas: builtin_simp_lemmas(),
        }
    }

    pub fn suggest_from_simp(&self, state: &LeanTacticState, n: usize) -> Vec<String> {
        let mut suggestions = Vec::new();

        // A goal still headed by `∀`/`∃` is a Pi type, not yet the bare
        // equality/inequality that `ring`/`omega`/`norm_num`/`linarith`
        // expect — those tactics error on a Pi-typed goal rather than
        // stripping the binder themselves. `intro` must be tried first, or
        // every quantified goal in the curated library would be structurally
        // unclosable regardless of which closing tactic follows it.
        if state
            .goals
            .iter()
            .any(|g| g.target.trim_start().starts_with('∀'))
        {
            suggestions.push("intro".to_string());
        }

        for goal in &state.goals {
            let target = goal.target.to_lowercase();
            for lemma in &self.simp_lemmas {
                let trigger = simp_lemma_trigger(lemma);
                if target.contains(&lemma.to_lowercase())
                    || (!trigger.is_empty() && target.contains(trigger))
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

impl Default for HybridBackend {
    fn default() -> Self {
        Self::new()
    }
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
