//! `tpt-syntaxis-forge` — the autoformalization reasoning core.
//!
//! For each worklist item it:
//! 1. Runs the Phase 2 correspondence gate (`tpt-syntaxis-correspond`) on the
//!    informal statement and the LLM/human-drafted Lean formalization. A
//!    non-faithful formalization is rejected *before* any proof attempt.
//! 2. Extracts the Lean proposition and searches for a proof script using a
//!    retry/backtracking ordered list of candidate tactic sequences.
//! 3. Verifies every candidate against the real Lean kernel
//!    (`tpt-syntaxis-core::verify::verify_proof`). The kernel is the sole
//!    arbiter of "proved" — a heuristic success that the kernel rejects is
//!    discarded, never recorded.
//!
//! Principle: **LLM/human proposes, Lean kernel disposes.**

pub mod forge;

pub use forge::{
    candidate_scripts, candidate_scripts_for, extract_goal, forge_one, forge_worklist,
    forge_worklist_resumable, goal_imports, goal_to_pi, load_checkpoint, save_checkpoint,
    Checkpoint, ForgeConfig, ForgeOutcome, ItemOutcome,
};
