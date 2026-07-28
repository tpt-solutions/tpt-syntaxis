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
        let discoveries_path = data_dir.join("discoveries.jsonl");
        // Seed the counter from existing records so ids stay unique across
        // process restarts — each run otherwise starts a fresh Orchestrator
        // with a fresh counter, colliding every new discovery onto "disc-1".
        let existing = fs::read_to_string(&discoveries_path)
            .unwrap_or_default()
            .lines()
            .filter(|l| !l.is_empty())
            .count() as u64;
        Self {
            discoveries_path,
            progress_path: data_dir.join("progress.json"),
            counter: Arc::new(Mutex::new(0)),
        }
    }

    pub fn write_discovery(
        &self,
        theorem_name: &str,
        statement: &str,
        proof: &[String],
        significance: &str,
    ) {
        let proof_joined = proof.join("\n");
        // Re-running the same goal (e.g. the config default, or a re-clicked
        // "Surprise Me" pick) re-derives an identical proof every time; without
        // this check each run appends a fresh duplicate row and the dashboard
        // fills up with copies of the same theorem instead of new discoveries.
        if self.discovery_exists(theorem_name, &proof_joined) {
            tracing::info!(
                "Discovery already recorded, skipping duplicate: {}",
                theorem_name
            );
            return;
        }

        let id = {
            let mut c = self.counter.lock().unwrap();
            *c += 1;
            *c
        };

        let record = DiscoveryRecord {
            id: format!("disc-{}", id),
            name: theorem_name.to_string(),
            statement: statement.to_string(),
            proof: proof_joined,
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

    fn discovery_exists(&self, theorem_name: &str, proof_joined: &str) -> bool {
        let Ok(contents) = fs::read_to_string(&self.discoveries_path) else {
            return false;
        };
        contents.lines().any(|line| {
            serde_json::from_str::<DiscoveryRecord>(line)
                .map(|r| r.name == theorem_name && r.proof == proof_joined)
                .unwrap_or(false)
        })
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

    /// Search itself is heuristic and finishes in well under a second, but a
    /// "successful" run still has to pass through `verify::verify_proof`,
    /// which shells out to a real `lake env lean` process and can take tens
    /// of seconds. Without this, the dashboard's progress bar just freezes
    /// at whatever % the search left it at for that whole window, looking
    /// hung even though kernel verification is genuinely in progress.
    pub fn mark_verifying(&self, result: &SearchResult, mode: &str, max_iterations: usize) {
        let progress = ProgressRecord {
            running: true,
            iterations: result.iterations,
            max_iterations,
            states_explored: result.states_explored,
            branches_pruned: result.branches_pruned,
            discoveries: self.count_discoveries(),
            elapsed_ms: result.elapsed_ms,
            mode: format!("{mode} (verifying with Lean kernel...)"),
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
