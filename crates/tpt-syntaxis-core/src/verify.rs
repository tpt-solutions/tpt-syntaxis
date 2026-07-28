//! Real Lean-kernel verification of candidate proofs.
//!
//! The search backends (`search.rs`) propose candidate tactic sequences using
//! cheap heuristics that never touch the actual Lean elaborator or kernel —
//! they only guess based on tactic names. Before a candidate is ever recorded
//! as a "discovery", it must be independently checked here by compiling it
//! as a real theorem against the real Lean + Mathlib toolchain. This is the
//! one place in the pipeline where "proof found" is backed by the kernel,
//! matching the project's core rule that the Lean kernel is the sole source
//! of truth for proof validity.
use std::path::PathBuf;
use std::time::Duration;

use tokio::process::Command;

/// Result of attempting to kernel-verify a candidate proof.
#[derive(Debug, Clone)]
pub struct VerifyOutcome {
    pub verified: bool,
    /// Combined stdout/stderr from `lean`, useful for diagnosing why a
    /// candidate proof was rejected.
    pub log: String,
}

/// Maps a tactic name (as produced by the search backends) to the Mathlib
/// import(s) it needs. Tactics not listed here (`omega`, `trivial`, `decide`,
/// `exact`, `done`, `constructor`, `refl`, `simp`) are Lean/Std core and need
/// no extra import. A tactic-based import is additive and only makes
/// verification stricter to pass, never looser — an unrecognized or missing
/// import causes the compile to fail closed (rejected), never an incorrect
/// acceptance.
fn imports_for_tactic(tactic: &str) -> &'static [&'static str] {
    if tactic.starts_with("norm_num") {
        &[
            "Mathlib.Tactic.NormNum.Basic",
            "Mathlib.Tactic.NormNum.Prime",
        ]
    } else if tactic.starts_with("ring") {
        &["Mathlib.Tactic.Ring"]
    } else if tactic.starts_with("linarith") {
        &["Mathlib.Tactic.Linarith"]
    } else if tactic.starts_with("aesop") {
        &["Aesop"]
    } else {
        &[]
    }
}

/// Builds a `.lean` source file that states `goal` as a theorem and attempts
/// to close it with `tactic_lines`, prefixed with whatever imports the used
/// tactics and the caller-supplied `extra_imports` require.
fn build_source(goal: &str, tactic_lines: &[String], extra_imports: &[&str]) -> String {
    let mut imports: Vec<&str> = extra_imports.to_vec();
    for tactic in tactic_lines {
        for imp in imports_for_tactic(tactic) {
            if !imports.contains(imp) {
                imports.push(imp);
            }
        }
    }
    imports.sort_unstable();
    imports.dedup();

    let mut src = String::new();
    for imp in &imports {
        src.push_str("import ");
        src.push_str(imp);
        src.push('\n');
    }
    src.push_str("\ntheorem tpt_syntaxis_candidate : ");
    src.push_str(goal);
    src.push_str(" := by\n");
    for tactic in tactic_lines {
        src.push_str("  ");
        src.push_str(tactic);
        src.push('\n');
    }
    src
}

/// Compiles the candidate proof against the real `lake env lean` toolchain
/// and reports whether the Lean kernel actually accepted it.
///
/// `extra_imports` should cover whatever Mathlib modules the *goal
/// statement itself* needs to even parse (e.g. `Mathlib.Data.Matrix.Basic`
/// for a goal mentioning `Matrix`); the imports needed by the *tactics* in
/// `tactic_lines` are added automatically.
pub async fn verify_proof(
    workspace_root: &std::path::Path,
    goal: &str,
    tactic_lines: &[String],
    extra_imports: &[&str],
) -> anyhow::Result<VerifyOutcome> {
    let source = build_source(goal, tactic_lines, extra_imports);

    let file_name = format!(
        "tpt_verify_{}_{}.lean",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos()
    );
    let path: PathBuf = std::env::temp_dir().join(file_name);
    tokio::fs::write(&path, &source).await?;

    let result = tokio::time::timeout(
        Duration::from_secs(120),
        Command::new("lake")
            .arg("env")
            .arg("lean")
            .arg(&path)
            .current_dir(workspace_root)
            .output(),
    )
    .await;

    let _ = tokio::fs::remove_file(&path).await;

    let output = match result {
        Ok(Ok(output)) => output,
        Ok(Err(e)) => {
            return Ok(VerifyOutcome {
                verified: false,
                log: format!("failed to run lake env lean: {e}"),
            });
        }
        Err(_) => {
            return Ok(VerifyOutcome {
                verified: false,
                log: "verification timed out after 120s".to_string(),
            });
        }
    };

    let mut log = String::from_utf8_lossy(&output.stdout).to_string();
    log.push_str(&String::from_utf8_lossy(&output.stderr));

    Ok(VerifyOutcome {
        verified: output.status.success() && !log.contains("error:"),
        log,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn build_source_dedupes_and_sorts_imports() {
        let src = build_source(
            "(1:Nat) + 1 = 2",
            &["norm_num".to_string(), "norm_num".to_string()],
            &["Mathlib.Tactic.Ring"],
        );
        assert_eq!(src.matches("Mathlib.Tactic.NormNum.Basic").count(), 1);
        assert!(src.contains("theorem tpt_syntaxis_candidate : (1:Nat) + 1 = 2 := by"));
        assert!(src.contains("  norm_num\n  norm_num\n"));
    }

    #[test]
    fn omega_and_core_tactics_need_no_import() {
        assert!(imports_for_tactic("omega").is_empty());
        assert!(imports_for_tactic("trivial").is_empty());
        assert!(imports_for_tactic("decide").is_empty());
    }
}
