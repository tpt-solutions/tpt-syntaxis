use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::{Duration, Instant};
use tpt_syntaxis_core::Config;

const MODELS_FILE: &str = "models.json";
const CATALOG_URL: &str = "https://openrouter.ai/api/v1/models";
const CACHE_TTL: Duration = Duration::from_secs(600);

/// Per-role model overrides picked from the dashboard, layered on top of
/// `config.toml`'s defaults so a user never has to hand-edit the config file
/// just to try a different OpenRouter model.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct SelectedModels {
    pub conjecture_model: Option<String>,
    pub tactic_model: Option<String>,
    pub compass_model: Option<String>,
}

pub struct ModelStore {
    path: PathBuf,
    current: Mutex<SelectedModels>,
}

impl ModelStore {
    pub fn new(data_dir: &Path) -> Self {
        let path = data_dir.join(MODELS_FILE);
        let current = fs::read_to_string(&path)
            .ok()
            .and_then(|s| serde_json::from_str(&s).ok())
            .unwrap_or_default();
        Self {
            path,
            current: Mutex::new(current),
        }
    }

    pub fn get(&self) -> SelectedModels {
        self.current.lock().unwrap().clone()
    }

    pub fn set(&self, role: &str, model_id: &str) -> Result<(), String> {
        if model_id.trim().is_empty() {
            return Err("Model id cannot be empty".to_string());
        }
        let mut current = self.current.lock().unwrap();
        match role {
            "conjecture" => current.conjecture_model = Some(model_id.to_string()),
            "tactic" => current.tactic_model = Some(model_id.to_string()),
            "compass" => current.compass_model = Some(model_id.to_string()),
            other => return Err(format!("Unknown model role: {other}")),
        }
        let json = serde_json::to_string_pretty(&*current).map_err(|e| e.to_string())?;
        fs::write(&self.path, json).map_err(|e| e.to_string())?;
        Ok(())
    }

    /// Overlays saved role selections onto a base config; roles the user
    /// hasn't picked from the dashboard keep config.toml's default.
    pub fn apply(&self, mut config: Config) -> Config {
        let selected = self.get();
        if let Some(m) = selected.conjecture_model {
            config.ai.openrouter.conjecture_model = m;
        }
        if let Some(m) = selected.tactic_model {
            config.ai.openrouter.tactic_model = m;
        }
        if let Some(m) = selected.compass_model {
            config.ai.openrouter.compass_model = m;
        }
        config
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ModelPricing {
    #[serde(default)]
    pub prompt: String,
    #[serde(default)]
    pub completion: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModelInfo {
    pub id: String,
    #[serde(default)]
    pub name: String,
    #[serde(default)]
    pub context_length: Option<u64>,
    #[serde(default)]
    pub pricing: ModelPricing,
}

impl ModelInfo {
    pub fn is_free(&self) -> bool {
        let zero = |s: &str| s.parse::<f64>().unwrap_or(1.0) == 0.0;
        zero(&self.pricing.prompt) && zero(&self.pricing.completion)
    }
}

#[derive(Deserialize)]
struct ModelsResponse {
    data: Vec<ModelInfo>,
}

/// Fetches the OpenRouter model catalog (no API key required for listing)
/// and caches it in memory so repeated searches/filters in the dashboard
/// don't re-hit the network on every keystroke.
pub struct ModelCatalog {
    client: reqwest::Client,
    cache: tokio::sync::Mutex<Option<(Instant, Vec<ModelInfo>)>>,
}

impl ModelCatalog {
    pub fn new() -> Self {
        Self {
            client: reqwest::Client::new(),
            cache: tokio::sync::Mutex::new(None),
        }
    }

    pub async fn list(&self) -> anyhow::Result<Vec<ModelInfo>> {
        let mut cache = self.cache.lock().await;
        if let Some((fetched_at, models)) = cache.as_ref() {
            if fetched_at.elapsed() < CACHE_TTL {
                return Ok(models.clone());
            }
        }

        let response = self
            .client
            .get(CATALOG_URL)
            .header("User-Agent", "tpt-syntaxis-dashboard")
            .send()
            .await?
            .error_for_status()?;
        let parsed: ModelsResponse = response.json().await?;

        *cache = Some((Instant::now(), parsed.data.clone()));
        Ok(parsed.data)
    }
}

impl Default for ModelCatalog {
    fn default() -> Self {
        Self::new()
    }
}
