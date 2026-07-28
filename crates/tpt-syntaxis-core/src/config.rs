use serde::{Deserialize, Serialize};
use std::path::Path;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Config {
    pub discovery: DiscoveryConfig,
    pub ai: AiConfig,
    pub search: SearchConfig,
    pub publish: PublishConfig,
    pub dashboard: DashboardConfig,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DiscoveryConfig {
    pub backend: BackendMode,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum BackendMode {
    Symbolic,
    Ai,
    Hybrid,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AiConfig {
    pub openrouter: OpenRouterConfig,
    pub parameters: AiParameters,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OpenRouterConfig {
    pub api_key: String,
    pub conjecture_model: String,
    pub tactic_model: String,
    pub compass_model: String,
    pub base_url: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AiParameters {
    pub temperature: f64,
    pub max_tokens: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SearchConfig {
    pub max_branches: usize,
    pub beam_width: usize,
    pub timeout_seconds: u64,
    /// No default on purpose: a discovery run must target a goal the caller
    /// actually chose, not a silently-substituted placeholder.
    #[serde(default)]
    pub initial_goal: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PublishConfig {
    pub mathlib_repo: String,
    pub auto_pr_on_open_problem: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DashboardConfig {
    pub host: String,
    pub port: u16,
}

impl Config {
    pub fn load(path: impl AsRef<Path>) -> anyhow::Result<Self> {
        let content = std::fs::read_to_string(path)?;
        let config: Config = toml::from_str(&content)?;
        Ok(config)
    }

    pub fn expand_env(mut self) -> Self {
        if self.ai.openrouter.api_key.starts_with("${") {
            let key = &self.ai.openrouter.api_key[2..self.ai.openrouter.api_key.len() - 1];
            self.ai.openrouter.api_key =
                std::env::var(key).unwrap_or_default();
        }
        self
    }
}

impl Default for Config {
    fn default() -> Self {
        Self {
            discovery: DiscoveryConfig {
                backend: BackendMode::Hybrid,
            },
            ai: AiConfig {
                openrouter: OpenRouterConfig {
                    api_key: String::new(),
                    conjecture_model: "anthropic/claude-3.5-sonnet".to_string(),
                    tactic_model: "meta-llama/llama-3.1-405b-instruct".to_string(),
                    compass_model: "deepseek/deepseek-r1".to_string(),
                    base_url: "https://openrouter.ai/api/v1".to_string(),
                },
                parameters: AiParameters {
                    temperature: 0.7,
                    max_tokens: 1024,
                },
            },
            search: SearchConfig {
                max_branches: 16,
                beam_width: 5,
                timeout_seconds: 300,
                initial_goal: String::new(),
            },
            publish: PublishConfig {
                mathlib_repo: "leanprover-community/mathlib4".to_string(),
                auto_pr_on_open_problem: true,
            },
            dashboard: DashboardConfig {
                host: "127.0.0.1".to_string(),
                port: 3000,
            },
        }
    }
}
