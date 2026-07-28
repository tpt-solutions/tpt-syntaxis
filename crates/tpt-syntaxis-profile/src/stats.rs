use super::profiler::ProofProfile;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TacticStats {
    pub tactic: String,
    pub total_calls: usize,
    pub total_time_ms: f64,
    pub avg_time_ms: f64,
    pub success_rate: f64,
    pub avg_goals_reduced: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofStatsReport {
    pub profiles: Vec<ProofProfile>,
    pub tactic_stats: Vec<TacticStats>,
    pub total_proofs: usize,
    pub total_time_ms: f64,
    pub overall_success_rate: f64,
}

impl ProofStatsReport {
    pub fn from_profiles(profiles: Vec<ProofProfile>) -> Self {
        let total_proofs = profiles.len();
        let total_time_ms: f64 = profiles.iter().map(|p| p.total_time_ms).sum();

        // Aggregate tactic stats
        let mut tactic_data: HashMap<String, Vec<(f64, bool, i64)>> = HashMap::new();
        for profile in &profiles {
            for step in &profile.steps {
                let goals_reduced = step.goals_before as i64 - step.goals_after as i64;
                tactic_data.entry(step.tactic.clone()).or_default().push((
                    step.execution_time_ms,
                    step.success,
                    goals_reduced,
                ));
            }
        }

        let tactic_stats: Vec<TacticStats> = tactic_data
            .into_iter()
            .map(|(tactic, data)| {
                let total_calls = data.len();
                let total_time_ms: f64 = data.iter().map(|(t, _, _)| t).sum();
                let avg_time_ms = if total_calls > 0 {
                    total_time_ms / total_calls as f64
                } else {
                    0.0
                };
                let success_count = data.iter().filter(|(_, s, _)| *s).count();
                let success_rate = if total_calls > 0 {
                    success_count as f64 / total_calls as f64
                } else {
                    0.0
                };
                let avg_goals_reduced = if total_calls > 0 {
                    data.iter().map(|(_, _, g)| *g as f64).sum::<f64>() / total_calls as f64
                } else {
                    0.0
                };

                TacticStats {
                    tactic,
                    total_calls,
                    total_time_ms,
                    avg_time_ms,
                    success_rate,
                    avg_goals_reduced,
                }
            })
            .collect();

        let total_steps: usize = profiles.iter().map(|p| p.steps.len()).sum();
        let total_successes: usize = profiles
            .iter()
            .map(|p| p.steps.iter().filter(|s| s.success).count())
            .sum();
        let overall_success_rate = if total_steps > 0 {
            total_successes as f64 / total_steps as f64
        } else {
            0.0
        };

        ProofStatsReport {
            profiles,
            tactic_stats,
            total_proofs,
            total_time_ms,
            overall_success_rate,
        }
    }

    pub fn to_json(&self) -> String {
        serde_json::to_string_pretty(self).unwrap_or_default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::profiler::Profiler;

    #[test]
    fn test_stats_report() {
        let mut profiler1 = Profiler::new("thm1");
        profiler1.record_step("norm_num", 10.0, 1, 0, true);

        let mut profiler2 = Profiler::new("thm2");
        profiler2.record_step("simp", 5.0, 2, 1, true);
        profiler2.record_step("exact h", 2.0, 1, 0, true);

        let profiles = vec![profiler1.build_profile(), profiler2.build_profile()];
        let report = ProofStatsReport::from_profiles(profiles);

        assert_eq!(report.total_proofs, 2);
        assert_eq!(report.total_time_ms, 17.0);
        assert_eq!(report.tactic_stats.len(), 3); // norm_num, simp, exact h
    }
}
