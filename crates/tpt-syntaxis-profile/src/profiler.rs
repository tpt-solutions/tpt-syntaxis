use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use tpt_syntaxis_minimize::TacticProof;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TacticStepProfile {
    pub tactic: String,
    pub execution_time_ms: f64,
    pub goals_before: usize,
    pub goals_after: usize,
    pub success: bool,
    pub step_index: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofProfile {
    pub theorem_name: String,
    pub total_time_ms: f64,
    pub steps: Vec<TacticStepProfile>,
    pub tactic_frequency: HashMap<String, usize>,
}

impl ProofProfile {
    pub fn slowest_steps(&self, n: usize) -> Vec<&TacticStepProfile> {
        let mut steps: Vec<&TacticStepProfile> = self.steps.iter().collect();
        steps.sort_by(|a, b| {
            b.execution_time_ms
                .partial_cmp(&a.execution_time_ms)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        steps.truncate(n);
        steps
    }

    pub fn success_rate(&self) -> f64 {
        if self.steps.is_empty() {
            return 0.0;
        }
        self.steps.iter().filter(|s| s.success).count() as f64 / self.steps.len() as f64
    }

    pub fn goals_reduced(&self) -> i64 {
        if self.steps.is_empty() {
            return 0;
        }
        self.steps[0].goals_before as i64
            - self.steps.last().map(|s| s.goals_after).unwrap_or(0) as i64
    }

    pub fn to_json(&self) -> String {
        serde_json::to_string_pretty(self).unwrap_or_default()
    }

    pub fn from_json(json: &str) -> Result<Self, serde_json::Error> {
        serde_json::from_str(json)
    }
}

pub struct Profiler {
    steps: Vec<TacticStepProfile>,
    theorem_name: String,
}

impl Profiler {
    pub fn new(theorem_name: &str) -> Self {
        Self {
            steps: Vec::new(),
            theorem_name: theorem_name.to_string(),
        }
    }

    pub fn record_step(
        &mut self,
        tactic: &str,
        duration_ms: f64,
        goals_before: usize,
        goals_after: usize,
        success: bool,
    ) {
        self.steps.push(TacticStepProfile {
            tactic: tactic.to_string(),
            execution_time_ms: duration_ms,
            goals_before,
            goals_after,
            success,
            step_index: self.steps.len(),
        });
    }

    pub fn build_profile(&self) -> ProofProfile {
        let total_time_ms: f64 = self.steps.iter().map(|s| s.execution_time_ms).sum();

        let mut tactic_frequency: HashMap<String, usize> = HashMap::new();
        for step in &self.steps {
            *tactic_frequency.entry(step.tactic.clone()).or_insert(0) += 1;
        }

        ProofProfile {
            theorem_name: self.theorem_name.clone(),
            total_time_ms,
            steps: self.steps.clone(),
            tactic_frequency,
        }
    }

    pub fn from_proof(proof: &TacticProof) -> Self {
        let mut profiler = Profiler::new(&proof.theorem_name);
        for step in &proof.steps {
            profiler.record_step(
                &step.tactic,
                0.0, // No timing data available from parsed proofs
                1,   // Unknown goal count
                1,
                true,
            );
        }
        profiler
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_profiler_basic() {
        let mut profiler = Profiler::new("test_theorem");
        profiler.record_step("norm_num", 10.0, 2, 1, true);
        profiler.record_step("exact h", 5.0, 1, 0, true);

        let profile = profiler.build_profile();
        assert_eq!(profile.theorem_name, "test_theorem");
        assert_eq!(profile.total_time_ms, 15.0);
        assert_eq!(profile.steps.len(), 2);
        assert_eq!(profile.success_rate(), 1.0);
    }

    #[test]
    fn test_slowest_steps() {
        let mut profiler = Profiler::new("test");
        profiler.record_step("fast", 1.0, 1, 1, true);
        profiler.record_step("slow", 100.0, 1, 1, true);
        profiler.record_step("medium", 50.0, 1, 1, true);

        let profile = profiler.build_profile();
        let slowest = profile.slowest_steps(2);
        assert_eq!(slowest[0].tactic, "slow");
        assert_eq!(slowest[1].tactic, "medium");
    }

    #[test]
    fn test_json_roundtrip() {
        let mut profiler = Profiler::new("test");
        profiler.record_step("ring", 10.0, 1, 0, true);

        let profile = profiler.build_profile();
        let json = profile.to_json();
        let parsed = ProofProfile::from_json(&json).unwrap();
        assert_eq!(parsed.theorem_name, "test");
        assert_eq!(parsed.steps.len(), 1);
    }
}
