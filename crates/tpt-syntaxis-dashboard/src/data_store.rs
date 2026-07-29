use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use crate::handlers::Theorem;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SearchProgress {
    pub running: bool,
    pub iterations: usize,
    pub max_iterations: usize,
    pub states_explored: usize,
    pub branches_pruned: usize,
    /// Lifetime total discoveries ever recorded — NOT what the UI should show
    /// as "this run's" result (see `new_discoveries`).
    pub discoveries: usize,
    /// Discoveries recorded since the current/most recent search started.
    #[serde(default)]
    pub new_discoveries: usize,
    pub elapsed_ms: u64,
    pub mode: String,
    pub started_at: Option<String>,
}

impl Default for SearchProgress {
    fn default() -> Self {
        Self {
            running: false,
            iterations: 0,
            max_iterations: 10000,
            states_explored: 0,
            branches_pruned: 0,
            discoveries: 0,
            new_discoveries: 0,
            elapsed_ms: 0,
            mode: "symbolic".to_string(),
            started_at: None,
        }
    }
}

pub struct DataStore {
    discoveries_path: PathBuf,
    progress_path: PathBuf,
    progress: Mutex<SearchProgress>,
}

impl DataStore {
    pub fn new(data_dir: &Path) -> Self {
        fs::create_dir_all(data_dir).ok();
        let discoveries_path = data_dir.join("discoveries.jsonl");
        let progress_path = data_dir.join("progress.json");

        let progress = if progress_path.exists() {
            fs::read_to_string(&progress_path)
                .ok()
                .and_then(|s| serde_json::from_str(&s).ok())
                .unwrap_or_default()
        } else {
            SearchProgress::default()
        };

        Self {
            discoveries_path,
            progress_path,
            progress: Mutex::new(progress),
        }
    }

    pub fn load_theorems(&self) -> Vec<Theorem> {
        if !self.discoveries_path.exists() {
            return vec![];
        }

        let content = fs::read_to_string(&self.discoveries_path).unwrap_or_default();
        let mut theorems: Vec<Theorem> = content
            .lines()
            .filter(|l| !l.is_empty())
            .filter_map(|line| serde_json::from_str(line).ok())
            .collect();

        theorems.sort_by(|a, b| b.id.cmp(&a.id));
        theorems
    }

    pub fn find_theorem(&self, id: &str) -> Option<Theorem> {
        self.load_theorems().into_iter().find(|t| t.id == id)
    }

    #[allow(dead_code)]
    pub fn add_theorem(&self, theorem: &Theorem) {
        let mut file = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&self.discoveries_path)
            .unwrap();

        use std::io::Write;
        if let Ok(json) = serde_json::to_string(theorem) {
            let _ = writeln!(file, "{}", json);
        }
    }

    pub fn update_theorem_status(&self, id: &str, status: &str) -> bool {
        let theorems = self.load_theorems();
        let mut updated = false;

        let updated_theorems: Vec<Theorem> = theorems
            .into_iter()
            .map(|mut t| {
                if t.id == id {
                    t.status = status.to_string();
                    updated = true;
                }
                t
            })
            .collect();

        if updated {
            self.write_theorems(&updated_theorems);
        }
        updated
    }

    fn write_theorems(&self, theorems: &[Theorem]) {
        use std::io::Write;
        if let Ok(mut file) = fs::File::create(&self.discoveries_path) {
            for theorem in theorems {
                if let Ok(json) = serde_json::to_string(theorem) {
                    let _ = writeln!(file, "{}", json);
                }
            }
        }
    }

    #[allow(dead_code)]
    pub fn update_progress(&self, progress: SearchProgress) {
        if let Ok(json) = serde_json::to_string_pretty(&progress) {
            let _ = fs::write(&self.progress_path, json);
        }
        *self.progress.lock().unwrap() = progress;
    }

    pub fn get_progress(&self) -> SearchProgress {
        if self.progress_path.exists() {
            if let Ok(content) = fs::read_to_string(&self.progress_path) {
                let parsed: std::result::Result<SearchProgress, _> = serde_json::from_str(&content);
                if let Ok(p) = parsed {
                    *self.progress.lock().unwrap() = p.clone();
                    return p;
                }
            }
        }
        self.progress.lock().unwrap().clone()
    }
}
