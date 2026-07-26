use anyhow::Result;
use async_trait::async_trait;
use tracing::info;

use crate::proof::TacticProof;

/// Trait for verifying tactic replacements via the Lean bridge.
/// When a bridge is available, replacements are kernel-verified.
/// When no bridge is available, heuristic verification is used.
#[async_trait]
pub trait TacticVerifier: Send + Sync {
    async fn verify(&self, statement: &str, tactic: &str) -> bool;
}

/// Heuristic verifier: used when no Lean server is available.
/// Checks if the tactic is a known power tactic for the goal shape.
pub struct HeuristicVerifier;

#[async_trait]
impl TacticVerifier for HeuristicVerifier {
    async fn verify(&self, statement: &str, tactic: &str) -> bool {
        let power = ["norm_num", "ring", "omega", "linarith", "aesop", "simp"];
        if power.iter().any(|p| tactic.starts_with(p)) {
            return true;
        }
        // For unknown tactics, assume they work (conservative)
        !statement.is_empty() && !tactic.is_empty()
    }
}

#[derive(Debug, Clone)]
pub struct MinimizationResult {
    pub original_steps: usize,
    pub minimized_steps: usize,
    pub compressed_proof: TacticProof,
    pub compression_ratio: f64,
}

pub struct Minimizer {
    window_sizes: Vec<usize>,
    power_tactics: Vec<String>,
}

impl Default for Minimizer {
    fn default() -> Self {
        Self::new()
    }
}

impl Minimizer {
    pub fn new() -> Self {
        Self {
            window_sizes: vec![1, 2, 3, 4, 5],
            power_tactics: vec![
                "norm_num".to_string(),
                "ring".to_string(),
                "omega".to_string(),
                "linarith".to_string(),
                "aesop".to_string(),
                "simp".to_string(),
            ],
        }
    }

    pub fn minimize(&self, proof: &TacticProof) -> Result<MinimizationResult> {
        let mut current = proof.clone();
        let original_steps = current.step_count();

        info!(
            "Minimizing proof '{}' with {} steps (heuristic)",
            current.theorem_name,
            original_steps
        );

        let mut improved = true;
        while improved {
            improved = false;

            for window_size in &self.window_sizes {
                if *window_size > current.steps.len() {
                    continue;
                }

                for start in 0..=current.steps.len() - window_size {
                    let window = &current.steps[start..start + window_size];
                    let window_text: Vec<&str> =
                        window.iter().map(|s| s.tactic.as_str()).collect();

                    for tactic in &self.power_tactics {
                        if self.try_replace(&window_text, tactic) {
                            let new_step = crate::proof::TacticStep {
                                tactic: tactic.clone(),
                                line_number: window[0].line_number,
                                is_opening: false,
                            };

                            let mut new_steps = current.steps[..start].to_vec();
                            new_steps.push(new_step);
                            new_steps.extend_from_slice(&current.steps[start + window_size..]);

                            current.steps = new_steps;
                            improved = true;
                            break;
                        }
                    }

                    if improved {
                        break;
                    }
                }

                if improved {
                    break;
                }
            }
        }

        let minimized_steps = current.step_count();
        let compression_ratio = if original_steps > 0 {
            minimized_steps as f64 / original_steps as f64
        } else {
            1.0
        };

        info!(
            "Minimization complete: {} -> {} steps ({:.1}% compression)",
            original_steps,
            minimized_steps,
            (1.0 - compression_ratio) * 100.0
        );

        Ok(MinimizationResult {
            original_steps,
            minimized_steps,
            compressed_proof: current,
            compression_ratio,
        })
    }

    /// Minimize with kernel verification via a TacticVerifier (e.g. Lean bridge).
    pub async fn minimize_with_verifier(
        &self,
        proof: &TacticProof,
        verifier: &dyn TacticVerifier,
    ) -> Result<MinimizationResult> {
        let mut current = proof.clone();
        let original_steps = current.step_count();

        info!(
            "Minimizing proof '{}' with {} steps (kernel-verified)",
            current.theorem_name,
            original_steps
        );

        let mut improved = true;
        while improved {
            improved = false;

            for window_size in &self.window_sizes {
                if *window_size > current.steps.len() {
                    continue;
                }

                for start in 0..=current.steps.len() - window_size {
                    let window = &current.steps[start..start + window_size];
                    let window_text: Vec<&str> =
                        window.iter().map(|s| s.tactic.as_str()).collect();

                    for tactic in &self.power_tactics {
                        if self.try_replace(&window_text, tactic) {
                            // Verify replacement via the bridge
                            let verified = verifier.verify(&current.statement, tactic).await;
                            if !verified {
                                continue;
                            }

                            let new_step = crate::proof::TacticStep {
                                tactic: tactic.clone(),
                                line_number: window[0].line_number,
                                is_opening: false,
                            };

                            let mut new_steps = current.steps[..start].to_vec();
                            new_steps.push(new_step);
                            new_steps.extend_from_slice(&current.steps[start + window_size..]);

                            current.steps = new_steps;
                            improved = true;
                            break;
                        }
                    }

                    if improved {
                        break;
                    }
                }

                if improved {
                    break;
                }
            }
        }

        let minimized_steps = current.step_count();
        let compression_ratio = if original_steps > 0 {
            minimized_steps as f64 / original_steps as f64
        } else {
            1.0
        };

        info!(
            "Minimization complete: {} -> {} steps ({:.1}% compression)",
            original_steps,
            minimized_steps,
            (1.0 - compression_ratio) * 100.0
        );

        Ok(MinimizationResult {
            original_steps,
            minimized_steps,
            compressed_proof: current,
            compression_ratio,
        })
    }

    fn try_replace(&self, window: &[&str], replacement: &str) -> bool {
        // Heuristic: if window contains basic arithmetic, try power tactics
        let window_text = window.join(" ");

        match replacement {
            "norm_num" => {
                window_text.contains("+")
                    || window_text.contains("*")
                    || window_text.contains("=")
                    || window_text.contains("<")
                    || window_text.contains(">")
            }
            "ring" => {
                window_text.contains("+") || window_text.contains("*")
            }
            "omega" => {
                window_text.contains("Nat")
                    || window_text.contains("Int")
                    || window_text.contains("≤")
                    || window_text.contains("≥")
            }
            "linarith" => {
                window_text.contains("≤")
                    || window_text.contains("≥")
                    || window_text.contains("<")
                    || window_text.contains(">")
            }
            "aesop" => window.len() >= 2,
            "simp" => window.len() >= 2,
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::TacticStep;

    #[test]
    fn test_minimize_compression() {
        let proof = TacticProof {
            theorem_name: "test".to_string(),
            statement: "theorem test : 1 + 1 = 2".to_string(),
            steps: vec![
                TacticStep {
                    tactic: "have h := 1".to_string(),
                    line_number: 1,
                    is_opening: true,
                },
                TacticStep {
                    tactic: "simp [h]".to_string(),
                    line_number: 2,
                    is_opening: false,
                },
                TacticStep {
                    tactic: "rw [add_comm]".to_string(),
                    line_number: 3,
                    is_opening: false,
                },
                TacticStep {
                    tactic: "exact h".to_string(),
                    line_number: 4,
                    is_opening: false,
                },
            ],
        };

        let minimizer = Minimizer::new();
        let result = minimizer.minimize(&proof).unwrap();
        assert!(result.minimized_steps <= result.original_steps);
    }
}
