use serde::{Deserialize, Serialize};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use crate::search::SearchResult;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DiscoveryRecord {
    pub id: String,
    pub name: String,
    pub statement: String,
    pub proof: String,
    pub significance: String,
    pub status: String,
    pub created_at: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProgressRecord {
    pub running: bool,
    pub iterations: usize,
    pub max_iterations: usize,
    pub states_explored: usize,
    pub branches_pruned: usize,
    pub discoveries: usize,
    pub elapsed_ms: u64,
    pub mode: String,
    pub started_at: Option<String>,
}

#[derive(Clone)]
pub struct DiscoveryWriter {
    discoveries_path: PathBuf,
    progress_path: PathBuf,
    counter: Arc<Mutex<u64>>,
}

impl DiscoveryWriter {
    pub fn new(data_dir: &Path) -> Self {
        fs::create_dir_all(data_dir).ok();
        Self {
            discoveries_path: data_dir.join("discoveries.jsonl"),
            progress_path: data_dir.join("progress.json"),
            counter: Arc::new(Mutex::new(0)),
        }
    }

    pub fn clone(&self) -> Self {
        Self {
            discoveries_path: self.discoveries_path.clone(),
            progress_path: self.progress_path.clone(),
            counter: Arc::clone(&self.counter),
        }
    }

    pub fn write_discovery(
        &self,
        theorem_name: &str,
        statement: &str,
        proof: &[String],
        significance: &str,
    ) {
        let id = {
            let mut c = self.counter.lock().unwrap();
            *c += 1;
            *c
        };

        let record = DiscoveryRecord {
            id: format!("disc-{}", id),
            name: theorem_name.to_string(),
            statement: statement.to_string(),
            proof: proof.join("\n"),
            significance: significance.to_string(),
            status: "pending".to_string(),
            created_at: std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_secs(),
        };

        if let Ok(json) = serde_json::to_string(&record) {
            if let Ok(mut file) = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(&self.discoveries_path)
            {
                let _ = writeln!(file, "{}", json);
            }
        }

        tracing::info!("Discovery recorded: {} — {}", theorem_name, significance);
    }

    pub fn update_progress(&self, progress: &ProgressRecord) {
        if let Ok(json) = serde_json::to_string_pretty(progress) {
            let _ = fs::write(&self.progress_path, json);
        }
    }

    pub fn mark_search_started(&self, mode: &str, max_iterations: usize) {
        let progress = ProgressRecord {
            running: true,
            iterations: 0,
            max_iterations,
            states_explored: 0,
            branches_pruned: 0,
            discoveries: self.count_discoveries(),
            elapsed_ms: 0,
            mode: mode.to_string(),
            started_at: Some(
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap_or_default()
                    .as_secs()
                    .to_string(),
            ),
        };
        self.update_progress(&progress);
    }

    pub fn update_search_progress(
        &self,
        result: &SearchResult,
        mode: &str,
        max_iterations: usize,
    ) {
        let progress = ProgressRecord {
            running: true,
            iterations: result.iterations,
            max_iterations,
            states_explored: result.states_explored,
            branches_pruned: result.branches_pruned,
            discoveries: self.count_discoveries(),
            elapsed_ms: result.elapsed_ms,
            mode: mode.to_string(),
            started_at: None,
        };
        self.update_progress(&progress);
    }

    pub fn mark_search_finished(&self, result: &SearchResult, mode: &str, max_iterations: usize) {
        let progress = ProgressRecord {
            running: false,
            iterations: result.iterations,
            max_iterations,
            states_explored: result.states_explored,
            branches_pruned: result.branches_pruned,
            discoveries: self.count_discoveries(),
            elapsed_ms: result.elapsed_ms,
            mode: mode.to_string(),
            started_at: None,
        };
        self.update_progress(&progress);
    }

    pub fn count_discoveries(&self) -> usize {
        if !self.discoveries_path.exists() {
            return 0;
        }
        fs::read_to_string(&self.discoveries_path)
            .unwrap_or_default()
            .lines()
            .filter(|l| !l.is_empty())
            .count()
    }
}
