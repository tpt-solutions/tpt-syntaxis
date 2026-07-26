use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

const ENV_KEY: &str = "OPENROUTER_API_KEY";
const KEY_FILE: &str = ".api_key";

pub struct ApiKeyStore {
    key_path: PathBuf,
    current_key: Mutex<Option<String>>,
}

impl ApiKeyStore {
    pub fn new(data_dir: &Path) -> Self {
        let key_path = data_dir.join(KEY_FILE);
        let current_key = Self::load_key_from_disk(&key_path);
        Self {
            key_path,
            current_key: Mutex::new(current_key),
        }
    }

    pub fn get_key(&self) -> Option<String> {
        // 1. Check env var first (highest priority)
        if let Ok(key) = std::env::var(ENV_KEY) {
            if !key.is_empty() {
                return Some(key);
            }
        }

        // 2. Check in-memory cache
        if let Some(key) = self.current_key.lock().unwrap().clone() {
            return Some(key);
        }

        // 3. Check disk file
        if let Some(key) = Self::load_key_from_disk(&self.key_path) {
            *self.current_key.lock().unwrap() = Some(key.clone());
            return Some(key);
        }

        None
    }

    pub fn set_key(&self, key: &str) -> Result<(), String> {
        if key.is_empty() {
            return Err("API key cannot be empty".to_string());
        }

        // Validate format (basic check)
        if key.len() < 10 {
            return Err("API key appears too short".to_string());
        }

        // Write to disk
        fs::write(&self.key_path, key)
            .map_err(|e| format!("Failed to write key file: {}", e))?;

        // Set restrictive permissions (Unix only, best-effort on Windows)
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&self.key_path, fs::Permissions::from_mode(0o600));
        }

        *self.current_key.lock().unwrap() = Some(key.to_string());

        // Also set in current process env so child processes can use it
        std::env::set_var(ENV_KEY, key);

        Ok(())
    }

    pub fn is_configured(&self) -> bool {
        self.get_key().is_some()
    }

    pub fn masked_key(&self) -> String {
        match self.get_key() {
            Some(key) => {
                if key.len() <= 8 {
                    "****".to_string()
                } else {
                    format!("{}...{}", &key[..4], &key[key.len() - 4..])
                }
            }
            None => "Not configured".to_string(),
        }
    }

    fn load_key_from_disk(path: &Path) -> Option<String> {
        fs::read_to_string(path)
            .ok()
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
    }
}
