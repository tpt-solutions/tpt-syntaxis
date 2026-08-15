//! Offline generation of Mathlib-PR-ready artifacts from kernel-verified
//! autoformalization results.
//!
//! The pipeline's reasoning core (`tpt-syntaxis-forge`) records each
//! kernel-verified result as a [`DiscoveryRecord`]
//! (`tpt-syntaxis-core::discovery_output`). This module turns such a record
//! into:
//!
//! * a Mathlib-style `.lean` file (module doc header, inferred imports, a
//!   `theorem … := by …` declaration whose binders come from the stored Pi goal
//!   and whose proof body was verified by the Lean 4 kernel — no `sorry`), and
//! * a Markdown PR description.
//!
//! Both are written to disk so a human can drop them into a Mathlib community
//! fork and open a PR, or so [`super::mathlib_pr::MathlibPrCreator::create_pr`]
//! can submit them programmatically. The Lean kernel remains the sole arbiter
//! of correctness — we only format what it already accepted.

use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use tpt_syntaxis_core::discovery_output::DiscoveryRecord;

/// Where to write generated artifacts.
#[derive(Debug, Clone)]
pub struct ArtifactConfig {
    /// Directory the `.lean`/`.md` files are written into. When this points at
    /// the root of a Mathlib community fork, set [`ArtifactConfig::module`] so
    /// the file lands under `Mathlib/<module>/`.
    pub out_dir: PathBuf,
    /// Optional Mathlib module segment (e.g. `Algebra.Order`). The generated
    /// file is placed at `<out_dir>/Mathlib/<module>/Autoformalized.lean`,
    /// mirroring Mathlib's layout.
    pub module: String,
}

impl Default for ArtifactConfig {
    fn default() -> Self {
        Self {
            out_dir: PathBuf::from("data/mathlib_pr"),
            module: String::new(),
        }
    }
}

/// A generated pair of files for one theorem.
#[derive(Debug, Clone)]
pub struct MathlibArtifact {
    pub lean_path: PathBuf,
    pub lean: String,
    pub md_path: PathBuf,
    pub md: String,
}

/// Turn a corpus/record id into a valid Lean identifier (`nt-003` → `nt_003`).
pub fn sanitize_name(id: &str) -> String {
    id.replace(['-', ' ', '.'], "_")
}

/// Index of the *last* binder/proposition boundary in a Pi goal:
/// a `)`/`}` immediately followed by ` -> `. Returns `None` for a closed
/// proposition with no binders.
fn binder_boundary(statement: &str) -> Option<usize> {
    let bytes = statement.as_bytes();
    let mut boundary: Option<usize> = None;
    for i in 0..bytes.len() {
        if (bytes[i] == b')' || bytes[i] == b'}') && statement[i + 1..].starts_with(" -> ") {
            boundary = Some(i);
        }
    }
    boundary
}

/// Convert the stored Pi goal `(a : T) -> prop` into the head portion of a
/// `theorem` declaration `(a : T) : prop`. A closed proposition `prop` becomes
/// `: prop` (suitable for `theorem name : prop`).
pub fn pi_to_decl_head(statement: &str) -> String {
    match binder_boundary(statement) {
        Some(i) => {
            let mut s = statement.to_string();
            s.replace_range(i + 1..i + 5, " : ");
            s
        }
        None => format!(": {}", statement),
    }
}

/// Full `theorem <name> <head> := by` declaration line for a record.
pub fn theorem_decl(name: &str, statement: &str) -> String {
    format!(
        "theorem {} {} := by",
        sanitize_name(name),
        pi_to_decl_head(statement)
    )
}

/// Strip a leading `intros`/`intro` line from a stored proof (the theorem
/// declaration already introduces the binders) and re-indent the body two
/// spaces, yielding a clean `by …` block for a Mathlib file.
pub fn body_from_proof(proof: &str) -> String {
    let lines: Vec<&str> = proof.lines().collect();
    let mut start = 0;
    while start < lines.len() && (lines[start].trim() == "intros" || lines[start].trim() == "intro")
    {
        start += 1;
    }
    lines[start..]
        .iter()
        .map(|l| format!("  {}", l.trim()))
        .collect::<Vec<_>>()
        .join("\n")
}

/// Infer the Mathlib imports a generated file needs from the statement/tactics.
pub fn infer_imports(statement: &str, proof: &str) -> Vec<String> {
    let mut imports: Vec<String> = Vec::new();
    if statement.contains("Int") || statement.contains('ℤ') {
        imports.push("import Mathlib.Data.Int.Basic".to_string());
    }
    if statement.contains("Nat") || statement.contains('ℕ') {
        imports.push("import Mathlib.Data.Nat.Basic".to_string());
    }
    if statement.contains("Real") || statement.contains('ℝ') {
        imports.push("import Mathlib.Data.Real.Basic".to_string());
    }
    if statement.contains("List") {
        imports.push("import Mathlib.Data.List.Basic".to_string());
    }
    if proof.contains("positivity") {
        imports.push("import Mathlib.Tactic.Positivity".to_string());
    }
    if proof.contains("ac_rfl") {
        imports.push("import Mathlib.Tactic.NthRewrite.Basic".to_string());
    }
    imports
}

/// Build the Mathlib-style `.lean` source for a verified record.
pub fn generate_lean_file(
    record: &DiscoveryRecord,
    source_citation: &str,
    informal_statement: &str,
) -> String {
    let decl = theorem_decl(&record.name, &record.statement);
    let body = body_from_proof(&record.proof);
    let imports = infer_imports(&record.statement, &record.proof);
    let import_block = if imports.is_empty() {
        String::new()
    } else {
        format!("{}\n", imports.join("\n"))
    };

    format!(
        r#"/-!
# Autoformalized theorem — `{name}`

This theorem was produced by the **tpt-syntaxis** autoformalization pipeline.
The statement was translated from an informal source and the proof was
**verified by the Lean 4 kernel** (fully closed, no placeholders).

* Informal statement: {informal}
* Source citation: {citation}
* Original corpus id: `{id}`
-/

{imports}{decl}
{body}
"#,
        name = record.name,
        informal = informal_statement,
        citation = source_citation,
        id = record.id,
        imports = import_block,
        decl = decl,
        body = body,
    )
}

/// Build the Markdown PR description for a verified record.
pub fn generate_pr_body(
    record: &DiscoveryRecord,
    source_citation: &str,
    informal_statement: &str,
) -> String {
    let decl = theorem_decl(&record.name, &record.statement);
    let body = body_from_proof(&record.proof);

    format!(
        r#"## `{name}` — autoformalized theorem

**Informal statement:** {informal}

**Source:** {citation}

**Formal statement:**
```lean
{statement}
```

**Proof (Lean 4 kernel-verified, no `sorry`):**
```lean
{decl}
{body}
```

This result was generated by [tpt-syntaxis](https://github.com/tpt-solutions/tpt-syntaxis), an
autoformalization pipeline where *the human/LLM proposes and the Lean kernel disposes*: the proof
above was checked by the real Lean 4 kernel.
"#,
        name = sanitize_name(&record.name),
        informal = informal_statement,
        citation = source_citation,
        statement = record.statement,
        decl = decl,
        body = body,
    )
}

/// Compute the `.lean`/`.md` output paths for a record under `cfg`.
pub fn output_paths(cfg: &ArtifactConfig, name: &str) -> (PathBuf, PathBuf) {
    let mut dir = cfg.out_dir.clone();
    if !cfg.module.is_empty() {
        dir.push("Mathlib");
        for seg in cfg.module.split('.') {
            if !seg.is_empty() {
                dir.push(seg);
            }
        }
    }
    let _ = std::fs::create_dir_all(&dir);
    let lean = dir.join(format!("{}.lean", sanitize_name(name)));
    let md = dir.join(format!("{}.md", sanitize_name(name)));
    (lean, md)
}

/// Generate and write the `.lean` + `.md` artifacts for one record.
pub fn write_pr_artifacts(
    cfg: &ArtifactConfig,
    record: &DiscoveryRecord,
    source_citation: &str,
    informal_statement: &str,
) -> Result<MathlibArtifact> {
    let (lean_path, md_path) = output_paths(cfg, &record.name);
    let lean = generate_lean_file(record, source_citation, informal_statement);
    let md = generate_pr_body(record, source_citation, informal_statement);

    std::fs::write(&lean_path, &lean)
        .with_context(|| format!("writing {}", lean_path.display()))?;
    std::fs::write(&md_path, &md).with_context(|| format!("writing {}", md_path.display()))?;

    Ok(MathlibArtifact {
        lean_path,
        lean,
        md_path,
        md,
    })
}

/// Read every [`DiscoveryRecord`] from a `discoveries.jsonl` path.
pub fn read_discoveries(path: impl AsRef<Path>) -> Result<Vec<DiscoveryRecord>> {
    let path = path.as_ref();
    let raw =
        std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let mut out = Vec::new();
    for (i, line) in raw.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let rec: DiscoveryRecord = serde_json::from_str(line)
            .with_context(|| format!("parsing discoveries line {}", i + 1))?;
        out.push(rec);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_record() -> DiscoveryRecord {
        DiscoveryRecord {
            id: "disc-3".to_string(),
            name: "nt-003".to_string(),
            statement: "(a : Int) -> 0 <= |a|".to_string(),
            proof: "intros\npositivity".to_string(),
            significance: "Autoformalized".to_string(),
            status: "pending".to_string(),
            created_at: 0,
        }
    }

    #[test]
    fn pi_to_decl_head_open() {
        assert_eq!(
            pi_to_decl_head("(a : Int) -> 0 <= |a|"),
            "(a : Int) : 0 <= |a|"
        );
        assert_eq!(
            pi_to_decl_head("(a b : Int) -> a * b = b * a"),
            "(a b : Int) : a * b = b * a"
        );
    }

    #[test]
    fn pi_to_decl_head_closed() {
        assert_eq!(pi_to_decl_head("1 + 1 = 2"), ": 1 + 1 = 2");
    }

    #[test]
    fn theorem_decl_sanitizes_name() {
        assert_eq!(
            theorem_decl("nt-003", "(a : Int) -> 0 <= |a|"),
            "theorem nt_003 (a : Int) : 0 <= |a| := by"
        );
    }

    #[test]
    fn body_drops_intros() {
        assert_eq!(body_from_proof("intros\npositivity"), "  positivity");
        // No leading intros: body preserved (still indented).
        assert_eq!(body_from_proof("ring"), "  ring");
    }

    #[test]
    fn infer_imports_int_and_positivity() {
        let imports = infer_imports("(a : Int) -> 0 <= |a|", "intros\npositivity");
        assert!(imports.contains(&"import Mathlib.Data.Int.Basic".to_string()));
        assert!(imports.contains(&"import Mathlib.Tactic.Positivity".to_string()));
    }

    #[test]
    fn generate_lean_file_shape() {
        let rec = sample_record();
        let lean = generate_lean_file(&rec, "some citation", "abs nonneg");
        assert!(lean.contains("theorem nt_003 (a : Int) : 0 <= |a| := by"));
        assert!(lean.contains("  positivity"));
        assert!(!lean.contains("intros"));
        assert!(lean.contains("import Mathlib.Data.Int.Basic"));
        assert!(lean.contains("import Mathlib.Tactic.Positivity"));
        assert!(lean.contains("some citation"));
        assert!(lean.contains("abs nonneg"));
        assert!(!lean.contains("sorry"));
    }

    #[test]
    fn generate_pr_body_shape() {
        let rec = sample_record();
        let md = generate_pr_body(&rec, "some citation", "abs nonneg");
        assert!(md.contains("`nt_003`"));
        assert!(md.contains("positivity"));
        assert!(md.contains("some citation"));
    }

    #[test]
    fn write_pr_artifacts_roundtrip() {
        let dir = std::env::temp_dir().join("tpt_publish_test");
        let _ = std::fs::remove_dir_all(&dir);
        let cfg = ArtifactConfig {
            out_dir: dir.clone(),
            module: "Algebra.Order".to_string(),
        };
        let rec = sample_record();
        let art = write_pr_artifacts(&cfg, &rec, "cite", "informal").unwrap();
        assert!(art.lean_path.exists());
        assert!(art.md_path.exists());
        // Module path honored: Mathlib/Algebra/Order/nt_003.lean
        assert!(art.lean_path.to_string_lossy().contains("Mathlib"));
        assert!(art.lean_path.to_string_lossy().contains("Algebra"));
        assert!(art.lean_path.to_string_lossy().contains("Order"));
        assert!(art.lean_path.to_string_lossy().ends_with("nt_003.lean"));
        let written = std::fs::read_to_string(&art.lean_path).unwrap();
        assert!(written.contains("theorem nt_003"));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
