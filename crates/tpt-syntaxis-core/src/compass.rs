use serde::{Deserialize, Serialize};
use tpt_syntaxis_bridge::LeanTacticState;

use crate::openrouter::OpenRouterClient;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompassAdvice {
    pub relevant_namespaces: Vec<String>,
    pub suggested_strategies: Vec<Strategy>,
    pub candidate_lemmas: Vec<String>,
    pub proof_shape: ProofShape,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Strategy {
    pub name: String,
    pub description: String,
    pub confidence: f64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProofShape {
    Direct,
    Induction,
    Contradiction,
    CaseSplit,
    RewriteChain,
    Unknown,
}

pub struct SearchCompass {
    client: OpenRouterClient,
    model: String,
}

impl SearchCompass {
    pub fn new(client: OpenRouterClient, model: &str) -> Self {
        Self {
            client,
            model: model.to_string(),
        }
    }

    pub async fn orient(&self, state: &LeanTacticState) -> anyhow::Result<CompassAdvice> {
        let prompt = self.build_compass_prompt(state);
        let response = self.client.complete(&self.model, &prompt).await?;
        let advice = self.parse_compass_response(&response)?;
        Ok(advice)
    }

    fn build_compass_prompt(&self, state: &LeanTacticState) -> String {
        let targets: Vec<&str> = state.targets();
        let goals_text = targets.join(", ");

        format!(
            r#"You are a mathematical proof strategy advisor. Analyze the following Lean 4 tactic state and return ONLY valid JSON metadata. Do NOT write any tactic code or Lean syntax.

Tactic state goals: {goals_text}

Return a JSON object with this exact structure:
{{
  "relevant_namespaces": ["list of Lean/Mathlib namespaces relevant to this proof"],
  "suggested_strategies": [
    {{
      "name": "strategy name",
      "description": "brief description of the approach",
      "confidence": 0.0 to 1.0
    }}
  ],
  "candidate_lemmas": ["list of potentially useful lemma names"],
  "proof_shape": "one of: Direct, Induction, Contradiction, CaseSplit, RewriteChain, Unknown"
}}

IMPORTANT: Return ONLY the JSON object. No markdown, no explanation, no code blocks."#
        )
    }

    fn parse_compass_response(&self, response: &str) -> anyhow::Result<CompassAdvice> {
        let cleaned = response
            .trim()
            .trim_start_matches("```json")
            .trim_start_matches("```")
            .trim_end_matches("```")
            .trim();

        let advice: CompassAdvice = serde_json::from_str(cleaned)?;
        Ok(advice)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compass_prompt_contains_goals() {
        let state = LeanTacticState {
            goals: vec![tpt_syntaxis_bridge::LeanGoal {
                name: None,
                hypothesis: vec![],
                target: "1 + 1 = 2".to_string(),
            }],
            messages: vec![],
            tactic_pos: None,
        };

        let compass = SearchCompass {
            client: OpenRouterClient::new("test_key", "https://test.api/v1"),
            model: "test-model".to_string(),
        };

        let prompt = compass.build_compass_prompt(&state);
        assert!(prompt.contains("1 + 1 = 2"));
        assert!(prompt.contains("JSON"));
        assert!(prompt.contains("Do NOT write any tactic code"));
    }

    #[test]
    fn test_parse_compass_response() {
        let json = r#"{
            "relevant_namespaces": ["Nat", "Arith"],
            "suggested_strategies": [
                {"name": "norm_num", "description": "numeric", "confidence": 0.9}
            ],
            "candidate_lemmas": ["add_comm"],
            "proof_shape": "Direct"
        }"#;

        let compass = SearchCompass {
            client: OpenRouterClient::new("test_key", "https://test.api/v1"),
            model: "test-model".to_string(),
        };

        let advice = compass.parse_compass_response(json).unwrap();
        assert_eq!(advice.relevant_namespaces, vec!["Nat", "Arith"]);
        assert_eq!(advice.suggested_strategies.len(), 1);
        assert_eq!(advice.proof_shape, ProofShape::Direct);
    }

    #[test]
    fn test_parse_compass_rejects_tactic_code() {
        // Compass should never return tactic-shaped output
        let bad_response = r#"{"norm_num" or "ring"}"#;
        let compass = SearchCompass {
            client: OpenRouterClient::new("test_key", "https://test.api/v1"),
            model: "test-model".to_string(),
        };

        let result = compass.parse_compass_response(bad_response);
        assert!(result.is_err());
    }
}
