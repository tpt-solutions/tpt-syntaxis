use reqwest::Client;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct OpenRouterClient {
    client: Client,
    api_key: String,
    base_url: String,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct CompletionRequest {
    pub model: String,
    pub messages: Vec<Message>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub temperature: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_tokens: Option<u32>,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Message {
    pub role: String,
    pub content: String,
}

#[derive(Debug, Deserialize)]
pub struct CompletionResponse {
    pub choices: Vec<Choice>,
}

#[derive(Debug, Deserialize)]
pub struct Choice {
    pub message: MessageResponse,
}

#[derive(Debug, Deserialize)]
pub struct MessageResponse {
    pub content: Option<String>,
}

#[derive(Debug, Deserialize)]
pub struct OpenRouterError {
    pub error: Option<ErrorDetail>,
}

#[derive(Debug, Deserialize)]
pub struct ErrorDetail {
    pub message: String,
    pub code: Option<i64>,
}

impl OpenRouterClient {
    pub fn new(api_key: &str, base_url: &str) -> Self {
        Self {
            client: Client::new(),
            api_key: api_key.to_string(),
            base_url: base_url.to_string(),
        }
    }

    pub async fn complete(
        &self,
        model: &str,
        prompt: &str,
    ) -> anyhow::Result<String> {
        self.complete_with_params(model, prompt, None, None).await
    }

    pub async fn complete_with_params(
        &self,
        model: &str,
        prompt: &str,
        temperature: Option<f64>,
        max_tokens: Option<u32>,
    ) -> anyhow::Result<String> {
        let request = CompletionRequest {
            model: model.to_string(),
            messages: vec![Message {
                role: "user".to_string(),
                content: prompt.to_string(),
            }],
            temperature,
            max_tokens,
        };

        let response = self
            .client
            .post(format!("{}/chat/completions", self.base_url))
            .header("Authorization", format!("Bearer {}", self.api_key))
            .header("Content-Type", "application/json")
            .header("HTTP-Referer", "https://github.com/tpt-syntaxis")
            .header("X-Title", "TPT Syntaxis")
            .json(&request)
            .send()
            .await?;

        let status = response.status();
        let body = response.text().await?;

        if !status.is_success() {
            let err: OpenRouterError = serde_json::from_str(&body)
                .unwrap_or(OpenRouterError {
                    error: Some(ErrorDetail {
                        message: body.clone(),
                        code: None,
                    }),
                });
            let msg = err
                .error
                .map(|e| e.message)
                .unwrap_or_else(|| body);
            anyhow::bail!("OpenRouter error ({}): {}", status, msg);
        }

        let completion: CompletionResponse = serde_json::from_str(&body)?;
        let content = completion
            .choices
            .first()
            .and_then(|c| c.message.content.as_deref())
            .unwrap_or("")
            .to_string();

        Ok(content)
    }

    pub async fn suggest_tactics(
        &self,
        model: &str,
        state_description: &str,
        n: usize,
    ) -> anyhow::Result<Vec<String>> {
        let prompt = format!(
            r#"Given this Lean 4 tactic state: {state_description}

Suggest exactly {n} tactics to try next, one per line. Only output tactic names, no explanations.

Example output:
norm_num
simp [add_comm]
omega
ring
linarith"#
        );

        let response = self.complete(model, &prompt).await?;
        let tactics: Vec<String> = response
            .lines()
            .map(|l| l.trim().to_string())
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .take(n)
            .collect();

        Ok(tactics)
    }

    /// Complete with automatic model fallback.
    /// Tries models in order; returns first successful response.
    pub async fn complete_with_fallback(
        &self,
        models: &[String],
        prompt: &str,
    ) -> anyhow::Result<String> {
        let mut last_error = None;

        for model in models {
            match self.complete(model, prompt).await {
                Ok(result) => return Ok(result),
                Err(e) => {
                    tracing::warn!("Model {} failed: {}. Trying next...", model, e);
                    last_error = Some(e);
                }
            }
        }

        Err(last_error.unwrap_or_else(|| anyhow::anyhow!("No models provided")))
    }

    /// Suggest tactics with fallback across multiple models.
    pub async fn suggest_tactics_with_fallback(
        &self,
        models: &[String],
        state_description: &str,
        n: usize,
    ) -> anyhow::Result<Vec<String>> {
        let prompt = format!(
            r#"Given this Lean 4 tactic state: {state_description}

Suggest exactly {n} tactics to try next, one per line. Only output tactic names, no explanations.

Example output:
norm_num
simp [add_comm]
omega
ring
linarith"#
        );

        let response = self.complete_with_fallback(models, &prompt).await?;
        let tactics: Vec<String> = response
            .lines()
            .map(|l| l.trim().to_string())
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .take(n)
            .collect();

        Ok(tactics)
    }
}
