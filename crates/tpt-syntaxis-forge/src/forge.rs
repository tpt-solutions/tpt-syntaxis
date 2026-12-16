use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};
use tracing::{info, warn};

use tpt_syntaxis_core::discovery_output::DiscoveryWriter;
use tpt_syntaxis_core::verify::verify_proof;
use tpt_syntaxis_corpus::WorklistItem;
use tpt_syntaxis_correspond::{check_correspondence, FaithfulnessIssue};

/// Configuration for a forge run.
#[derive(Debug, Clone)]
pub struct ForgeConfig {
    /// Maximum number of candidate proof scripts to try before giving up.
    pub max_candidates: usize,
    /// If set, kernel-verified results are appended to `<data_dir>/discoveries.jsonl`.
    pub data_dir: Option<PathBuf>,
}

impl Default for ForgeConfig {
    fn default() -> Self {
        Self {
            max_candidates: 64,
            data_dir: None,
        }
    }
}

/// Outcome of attempting to formalize + prove one worklist item.
#[derive(Debug, Clone)]
pub struct ForgeOutcome {
    pub corpus_id: String,
    pub domain: String,
    /// Whether the Phase 2 correspondence gate passed.
    pub faithful: bool,
    pub correspondence_issues: Vec<FaithfulnessIssue>,
    /// Whether the Lean kernel accepted a proof.
    pub verified: bool,
    /// The proof script that the kernel accepted, if any.
    pub proof: Option<Vec<String>>,
    /// Diagnostic log (last kernel output, or a rejection reason).
    pub log: String,
}

impl ForgeOutcome {
    fn new(item: &WorklistItem) -> Self {
        Self {
            corpus_id: item.corpus_id.clone(),
            domain: item.domain.clone(),
            faithful: false,
            correspondence_issues: Vec::new(),
            verified: false,
            proof: None,
            log: String::new(),
        }
    }
}

/// Extract the Lean proposition (binders + conclusion) from a `theorem … := by sorry`
/// declaration, suitable for passing to `verify_proof` as the goal.
pub fn extract_goal(formal: &str) -> String {
    tpt_syntaxis_correspond::normalize_lean(formal)
}

/// Convert a theorem-binder goal `(a : T) (b : U) : prop` (any mix of `()`,
/// `{}` and `[]` binder groups) into the Pi-type form
/// `(a : T) -> (b : U) -> prop` that `verify_proof` wraps as
/// `theorem tpt_syntaxis_candidate : <goal> := by …`.
///
/// `verify_proof` places the goal after its own `:`, so a binder-style colon
/// would produce invalid `theorem … : (a : T) : prop`. Each binder group is
/// therefore followed by ` -> ` and the ` : ` that closes the binder list is
/// dropped. Every group needs its own arrow: `{α : Type} (A : Set α) -> P` is
/// not valid Lean. Goals with no binders are returned unchanged.
pub fn goal_to_pi(goal: &str) -> String {
    let bytes = goal.as_bytes();
    let mut boundary: Option<usize> = None;
    for i in 0..bytes.len() {
        if (bytes[i] == b')' || bytes[i] == b'}' || bytes[i] == b']')
            && goal[i + 1..].starts_with(" : ")
        {
            boundary = Some(i);
        }
    }
    let Some(i) = boundary else {
        return goal.to_string();
    };

    let binders = &goal[..=i];
    let proposition = &goal[i + 4..];
    let mut out = String::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (j, c) in binders.char_indices() {
        match c {
            '(' | '{' | '[' => {
                if depth == 0 {
                    start = j;
                }
                depth += 1;
            }
            ')' | '}' | ']' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    out.push_str(&binders[start..=j]);
                    out.push_str(" -> ");
                }
            }
            _ => {}
        }
    }
    out.push_str(proposition);
    out
}

/// Imports the goal statement itself needs (beyond what the tactics pull in).
pub fn goal_imports(goal: &str) -> Vec<&'static str> {
    let mut imports = Vec::new();
    if goal.contains("Real") {
        imports.push("Mathlib.Data.Real.Basic");
    }
    if goal.contains("List") {
        imports.push("Mathlib.Data.List.Basic");
    }
    if goal.contains("∑") || goal.contains("Finset") {
        imports.push("Mathlib.Algebra.BigOperators.Intervals");
    }
    if goal.contains("Set") {
        imports.push("Mathlib.Data.Set.Basic");
    }
    if goal.contains("choose") {
        imports.push("Mathlib.Data.Nat.Choose.Sum");
    }
    imports
}

/// Imports required by specific tactics that `core::verify::imports_for_tactic`
/// does not already cover.
fn tactic_imports(script: &[String]) -> Vec<&'static str> {
    let mut imports = Vec::new();
    for t in script {
        if t.contains("positivity") {
            imports.push("Mathlib.Tactic.Positivity");
        }
        if t.contains("ac_rfl") {
            imports.push("Mathlib.Tactic.NthRewrite.Basic");
        }
        if t.contains("nlinarith") {
            imports.push("Mathlib.Tactic.Linarith");
        }
    }
    imports
}

/// Domain-specific proof scripts for the Phase 6 domains. These are tried before
/// the generic candidates, so a known closing lemma for a domain's statements is
/// found without spending kernel time on the generic search first.
fn domain_candidate_scripts(domain: &str) -> Vec<Vec<String>> {
    let scripts: &[&[&str]] = match domain {
        "logic" => &[&["intros", "aesop"], &["intros", "exact Classical.em _"]],
        "sets" => &[
            &["intros", "exact Set.inter_subset_left"],
            &["intros", "exact Set.subset_union_left"],
        ],
        "combinatorics" => &[
            &["intros", "exact Finset.sum_range_id_mul_two _"],
            &["intros", "exact Nat.sum_range_choose _"],
        ],
        "inequalities" => &[
            &["intro a b", "nlinarith [sq_nonneg (a - b)]"],
            &["intros", "omega"],
        ],
        _ => &[],
    };
    scripts
        .iter()
        .map(|s| s.iter().map(|t| t.to_string()).collect())
        .collect()
}

/// Ordered candidate proof scripts for the retry/backtracking search.
///
/// Every script begins with `intros`, which introduces the binders of a
/// quantified goal (and is a harmless no-op on a closed goal). The remaining
/// tactic(s) then operate on the closed proposition. Single power tactics come
/// first (cheapest, most likely to close simple goals), then short combinations.
pub fn candidate_scripts() -> Vec<Vec<String>> {
    let mut scripts: Vec<Vec<String>> = Vec::new();

    let atomic = [
        "decide",
        "rfl",
        "simp",
        "norm_num",
        "ring",
        "positivity",
        "omega",
        "linarith",
        "ac_rfl",
        "aesop",
        "trivial",
        "simp_all",
    ];
    for t in atomic {
        scripts.push(vec!["intros".to_string(), t.to_string()]);
    }

    let combos: &[&[&str]] = &[
        &["simp", "norm_num"],
        &["norm_num", "ring"],
        &["simp", "omega"],
        &["simp", "ac_rfl"],
        &["rw [add_comm]", "simp"],
        &["simp", "norm_num", "ring"],
    ];
    for combo in combos {
        let mut s = vec!["intros".to_string()];
        for &c in *combo {
            s.push(c.to_string());
        }
        scripts.push(s);
    }
    scripts
}

/// Candidate scripts for an item in `domain`: that domain's known closing lemmas
/// first, then the generic candidates from [`candidate_scripts`].
pub fn candidate_scripts_for(domain: &str) -> Vec<Vec<String>> {
    let mut scripts = domain_candidate_scripts(domain);
    scripts.extend(candidate_scripts());
    scripts
}

/// Formalize + prove a single worklist item:
/// correspondence gate → kernel-verified proof search (retry/backtracking).
pub async fn forge_one(root: &Path, item: &WorklistItem, config: &ForgeConfig) -> ForgeOutcome {
    let mut outcome = ForgeOutcome::new(item);
    info!(corpus_id = %item.corpus_id, domain = %item.domain, "forge: starting item");

    let formal = match &item.formal_target {
        Some(f) => f,
        None => {
            outcome.log = "worklist item has no formal_target to prove".to_string();
            warn!(corpus_id = %item.corpus_id, "forge: no formal_target");
            return outcome;
        }
    };

    // 1. Correspondence gate (Phase 2). Reject unfaithful formalizations before
    //    spending any kernel time.
    let report = check_correspondence(&item.informal_statement, formal);
    outcome.correspondence_issues = report.issues.clone();
    if !report.faithful {
        outcome.faithful = false;
        outcome.log = "correspondence gate failed: formalization is not faithful".to_string();
        warn!(
            corpus_id = %item.corpus_id,
            issues = ?outcome.correspondence_issues,
            "forge: correspondence gate failed"
        );
        return outcome;
    }
    outcome.faithful = true;

    // 2. Extract proposition and search for a kernel-verified proof.
    let goal = goal_to_pi(&extract_goal(formal));
    let base_imports = goal_imports(&goal);
    let candidates = candidate_scripts_for(&item.domain);

    let mut last_log = String::new();
    let mut tried = 0usize;
    for script in candidates.into_iter().take(config.max_candidates) {
        tried += 1;
        let mut imports: Vec<&str> = base_imports.clone();
        imports.extend(tactic_imports(&script));

        match verify_proof(root, &goal, &script, &imports).await {
            Ok(v) if v.verified => {
                outcome.verified = true;
                outcome.proof = Some(script);
                outcome.log = v.log;
                info!(corpus_id = %item.corpus_id, script = ?outcome.proof, "forge: kernel-verified");
                if config.data_dir.is_some() {
                    emit_discovery(config, item, &goal, &outcome.proof.clone().unwrap());
                }
                return outcome;
            }
            Ok(v) => {
                last_log = v.log;
            }
            Err(e) => {
                last_log = e.to_string();
            }
        }
    }

    outcome.verified = false;
    outcome.log = format!(
        "exhausted {} candidates without kernel verification; last kernel log:\n{}",
        tried, last_log
    );
    warn!(corpus_id = %item.corpus_id, tried, "forge: unproved after candidate search");
    outcome
}

fn emit_discovery(config: &ForgeConfig, item: &WorklistItem, goal: &str, script: &[String]) {
    if let Some(data_dir) = &config.data_dir {
        let writer = DiscoveryWriter::new(data_dir);
        // Record the formalized statement and its kernel-verified proof. The
        // Lean kernel already disposed; this is a genuine formalized-and-proved
        // result, not a rediscovery already on disk.
        writer.write_discovery(&item.corpus_id, goal, script, "Autoformalized");
    }
}

/// Forge every item in a worklist, returning one outcome per item.
pub async fn forge_worklist(
    root: &Path,
    items: &[WorklistItem],
    config: &ForgeConfig,
) -> Vec<ForgeOutcome> {
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        out.push(forge_one(root, item, config).await);
    }
    out
}

/// Persisted result for a single worklist item within a checkpoint.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ItemOutcome {
    pub corpus_id: String,
    pub domain: String,
    pub faithful: bool,
    pub verified: bool,
    #[serde(default)]
    pub proof: Option<Vec<String>>,
    #[serde(default)]
    pub log: String,
}

impl ItemOutcome {
    fn from_outcome(o: &ForgeOutcome) -> Self {
        ItemOutcome {
            corpus_id: o.corpus_id.clone(),
            domain: o.domain.clone(),
            faithful: o.faithful,
            verified: o.verified,
            proof: o.proof.clone(),
            log: o.log.clone(),
        }
    }
}

impl ForgeOutcome {
    /// Reconstruct an outcome from a persisted checkpoint entry (no kernel work).
    fn from_outcome(prev: &ItemOutcome) -> Self {
        Self {
            corpus_id: prev.corpus_id.clone(),
            domain: prev.domain.clone(),
            faithful: prev.faithful,
            correspondence_issues: Vec::new(),
            verified: prev.verified,
            proof: prev.proof.clone(),
            log: prev.log.clone(),
        }
    }
}

/// Durable state of a forge run, written after each item so a crashed or
/// interrupted run can resume without recomputing already-decided items.
#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Checkpoint {
    pub version: u32,
    #[serde(default)]
    pub updated_at: u64,
    /// Decisions already reached, keyed by corpus id.
    pub processed: HashMap<String, ItemOutcome>,
    /// Original worklist order, preserved across resumes.
    #[serde(default)]
    pub order: Vec<String>,
}

impl Checkpoint {
    fn now() -> u64 {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0)
    }
}

/// Load a checkpoint from `path`. Returns `Ok(None)` if the file does not exist.
pub fn load_checkpoint(path: &Path) -> anyhow::Result<Option<Checkpoint>> {
    if !path.exists() {
        return Ok(None);
    }
    let raw = std::fs::read_to_string(path)?;
    let cp: Checkpoint = serde_json::from_str(&raw)?;
    Ok(Some(cp))
}

/// Atomically write a checkpoint to `path` (write-temp then rename).
pub fn save_checkpoint(path: &Path, checkpoint: &Checkpoint) -> anyhow::Result<()> {
    let json = serde_json::to_string_pretty(checkpoint)?;
    let tmp = path.with_extension("json.tmp");
    std::fs::write(&tmp, json)?;
    std::fs::rename(&tmp, path)?;
    Ok(())
}

/// Forge a worklist with checkpointing + resume support.
///
/// Loads any existing checkpoint at `checkpoint_path`; items already decided
/// there are reconstructed from the checkpoint (not recomputed) and skipped.
/// Each newly decided item is recorded and the checkpoint is persisted before
/// moving on, so an interrupted run resumes exactly where it left off.
pub async fn forge_worklist_resumable(
    root: &Path,
    items: &[WorklistItem],
    config: &ForgeConfig,
    checkpoint_path: &Path,
) -> anyhow::Result<Vec<ForgeOutcome>> {
    let mut checkpoint: Checkpoint = load_checkpoint(checkpoint_path)?.unwrap_or_default();
    info!(
        checkpoint = %checkpoint_path.display(),
        already_processed = checkpoint.processed.len(),
        "forge: resuming run from checkpoint"
    );

    let mut out = Vec::with_capacity(items.len());
    for item in items {
        if !checkpoint.order.contains(&item.corpus_id) {
            checkpoint.order.push(item.corpus_id.clone());
        }

        if let Some(prev) = checkpoint.processed.get(&item.corpus_id) {
            info!(
                corpus_id = %item.corpus_id,
                verified = prev.verified,
                "forge: skipping already-processed item (resuming)"
            );
            out.push(ForgeOutcome::from_outcome(prev));
            continue;
        }

        let outcome = forge_one(root, item, config).await;
        checkpoint
            .processed
            .insert(item.corpus_id.clone(), ItemOutcome::from_outcome(&outcome));
        checkpoint.version = 1;
        checkpoint.updated_at = Checkpoint::now();
        save_checkpoint(checkpoint_path, &checkpoint)?;
        out.push(outcome);
    }

    info!(
        checkpoint = %checkpoint_path.display(),
        total_processed = checkpoint.processed.len(),
        "forge: checkpoint saved"
    );
    Ok(out)
}
