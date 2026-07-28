use anyhow::Result;
use serde::{Deserialize, Serialize};
use std::path::Path;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofTrajectory {
    pub theorem_name: String,
    pub file_path: String,
    pub tactic_steps: Vec<TacticStep>,
    pub is_complete: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TacticStep {
    pub tactic: String,
    pub goal_before: Option<String>,
    pub goal_after: Option<String>,
    pub line_number: usize,
}

/// Extract proof trajectories from Lean .trace files.
pub fn extract_trajectories(trace_path: impl AsRef<Path>) -> Result<Vec<ProofTrajectory>> {
    let path_str = trace_path
        .as_ref()
        .to_str()
        .unwrap_or("unknown")
        .to_string();
    let content = std::fs::read_to_string(trace_path.as_ref())?;
    let trajectories = parse_trace_file(&content, &path_str);
    Ok(trajectories)
}

fn parse_trace_file(content: &str, file_path: &str) -> Vec<ProofTrajectory> {
    let mut trajectories = Vec::new();
    let mut current: Option<ProofTrajectory> = None;

    for line in content.lines() {
        let trimmed = line.trim();

        if let Some(theorem_name) = trimmed.strip_prefix("[trace] theorem ") {
            if let Some(t) = current.take() {
                trajectories.push(t);
            }
            current = Some(ProofTrajectory {
                theorem_name: theorem_name.trim().to_string(),
                file_path: file_path.to_string(),
                tactic_steps: vec![],
                is_complete: false,
            });
        } else if let Some(tactic) = trimmed.strip_prefix("[trace] tactic: ") {
            if let Some(ref mut t) = current {
                t.tactic_steps.push(TacticStep {
                    tactic: tactic.trim().to_string(),
                    goal_before: None,
                    goal_after: None,
                    line_number: 0,
                });
            }
        } else if trimmed.contains("sorry") {
            // Mark incomplete
            if let Some(ref mut t) = current {
                t.is_complete = false;
            }
        } else if trimmed.contains("no goals") || trimmed.contains("⊢ True") {
            if let Some(ref mut t) = current {
                t.is_complete = true;
            }
        }
    }

    if let Some(t) = current {
        trajectories.push(t);
    }

    trajectories
}

/// Convert trajectories to JSONL format for LLM fine-tuning.
pub fn trajectories_to_jsonl(trajectories: &[ProofTrajectory]) -> Vec<String> {
    trajectories
        .iter()
        .filter(|t| t.is_complete)
        .map(|t| {
            let steps: Vec<String> = t.tactic_steps.iter().map(|s| s.tactic.clone()).collect();
            let record = serde_json::json!({
                "theorem": t.theorem_name,
                "proof": steps,
                "file": t.file_path,
            });
            record.to_string()
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_trace() {
        let trace = r#"
[trace] theorem add_zero
[trace] tactic: simp
[trace] tactic: done
no goals
"#;
        let trajectories = parse_trace_file(trace, "test.lean");
        assert_eq!(trajectories.len(), 1);
        assert_eq!(trajectories[0].theorem_name, "add_zero");
        assert_eq!(trajectories[0].tactic_steps.len(), 2);
        assert!(trajectories[0].is_complete);
    }
}
