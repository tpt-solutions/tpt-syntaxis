use anyhow::Result;
use serde::{Deserialize, Serialize};
use std::path::Path;
use walkdir::WalkDir;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SorryEntry {
    pub file_path: String,
    pub line_number: usize,
    pub theorem_name: Option<String>,
    pub theorem_statement: String,
    pub surrounding_context: String,
    /// `import` lines from the top of the source file — needed to elaborate
    /// `goal` standalone (outside its original file's own module context).
    pub imports: Vec<String>,
    /// The theorem's own binders folded into the type itself (e.g.
    /// `∀ (a b : Nat), a + b = b + a` instead of
    /// `theorem foo (a b : Nat) : a + b = b + a`), so it's a closed
    /// proposition usable directly as a search/verify goal. `None` when the
    /// signature couldn't be parsed (e.g. spans unusual syntax) — callers
    /// must not fall back to pasting `theorem_statement` as a goal, since
    /// that still has `theorem`/name/`:= by` syntax that's malformed
    /// wherever a bare proposition is expected (`verify.rs::build_source`).
    pub goal: Option<String>,
}

/// Scan a directory for Lean files containing `sorry`.
pub fn scan_sorries(root: impl AsRef<Path>) -> Result<Vec<SorryEntry>> {
    let mut entries = Vec::new();

    for entry in WalkDir::new(root)
        .into_iter()
        .filter_map(|e| e.ok())
        .filter(|e| e.path().extension().is_some_and(|ext| ext == "lean"))
    {
        let path = entry.path();
        let content = std::fs::read_to_string(path)?;
        let sorry_entries = extract_sorries(path, &content);
        entries.extend(sorry_entries);
    }

    Ok(entries)
}

fn extract_sorries(file_path: &Path, content: &str) -> Vec<SorryEntry> {
    let mut entries = Vec::new();
    let lines: Vec<&str> = content.lines().collect();
    let imports = extract_imports(&lines);

    for (idx, line) in lines.iter().enumerate() {
        if line.contains("sorry") && !line.trim().starts_with("--") {
            let theorem_name = find_enclosing_theorem(&lines, idx);
            let statement = extract_theorem_statement(&lines, idx);
            let context = extract_surrounding_context(&lines, idx, 5);
            let goal = find_enclosing_theorem_line(&lines, idx)
                .and_then(|theorem_line| isolate_goal(&lines, theorem_line));

            entries.push(SorryEntry {
                file_path: file_path.display().to_string(),
                line_number: idx + 1,
                theorem_name,
                theorem_statement: statement,
                surrounding_context: context,
                imports: imports.clone(),
                goal,
            });
        }
    }

    entries
}

fn extract_imports(lines: &[&str]) -> Vec<String> {
    lines
        .iter()
        .map(|l| l.trim())
        .filter(|l| l.starts_with("import "))
        .map(|l| l.to_string())
        .collect()
}

fn find_enclosing_theorem_line(lines: &[&str], sorry_line: usize) -> Option<usize> {
    (0..=sorry_line).rev().find(|&i| {
        let line = lines[i].trim();
        line.starts_with("theorem ") || line.starts_with("lemma ") || line.starts_with("def ")
    })
}

fn find_enclosing_theorem(lines: &[&str], sorry_line: usize) -> Option<String> {
    for i in (0..sorry_line).rev() {
        let line = lines[i].trim();
        if line.starts_with("theorem ") || line.starts_with("lemma ") || line.starts_with("def ") {
            let name = line
                .split_whitespace()
                .nth(1)?
                .split(|c: char| c.is_whitespace() || c == '(')
                .next()?
                .to_string();
            return Some(name);
        }
    }
    None
}

fn extract_theorem_statement(lines: &[&str], sorry_line: usize) -> String {
    for i in (0..=sorry_line).rev() {
        let line = lines[i].trim();
        if line.starts_with("theorem ") || line.starts_with("lemma ") || line.starts_with("def ") {
            // Collect from theorem declaration to sorry
            let mut stmt = String::new();
            for line in lines.iter().take(sorry_line + 1).skip(i) {
                stmt.push_str(line);
                stmt.push('\n');
            }
            return stmt.trim().to_string();
        }
    }
    String::new()
}

fn extract_surrounding_context(lines: &[&str], target: usize, window: usize) -> String {
    let start = target.saturating_sub(window);
    let end = (target + window + 1).min(lines.len());
    lines[start..end].join("\n")
}

/// Turns `theorem NAME <binders> : <type> := by ...` into the closed
/// proposition `∀ <binders>, <type>` (or just `<type>` if there are no
/// binders). Returns `None` if the signature doesn't match this shape
/// closely enough to isolate reliably (e.g. no `:=` found within a
/// reasonable number of lines) — a caller should treat that as "can't
/// build a goal for this sorry" rather than guess.
fn isolate_goal(lines: &[&str], theorem_line: usize) -> Option<String> {
    let mut signature = String::new();
    for line in lines.iter().skip(theorem_line).take(20) {
        if !signature.is_empty() {
            signature.push(' ');
        }
        signature.push_str(line.trim());
        if signature.contains(":=") {
            break;
        }
    }

    let before_assign = signature.split(":=").next()?.trim();
    let without_keyword = before_assign
        .trim_start_matches("theorem ")
        .trim_start_matches("lemma ")
        .trim_start_matches("def ")
        .trim();
    // Drop the declaration name itself, keeping only "<binders> : <type>".
    let after_name = {
        let name_end = without_keyword.find(|c: char| c.is_whitespace() || c == '(' || c == ':')?;
        without_keyword[name_end..].trim_start()
    };

    let (binders_text, return_type) = split_at_top_level_colon(after_name)?;
    let return_type = return_type.trim();
    if return_type.is_empty() {
        return None;
    }

    let groups = split_binder_groups(binders_text.trim());
    if groups.is_empty() {
        Some(return_type.to_string())
    } else {
        Some(format!("∀ {}, {}", groups.join(" "), return_type))
    }
}

/// Splits `"(a : Nat) (h : P a) : Q a"` into `("(a : Nat) (h : P a)", "Q a")`
/// by scanning for the last `:` that sits outside any bracket group —
/// binder types themselves may contain `:` only inside brackets (they
/// don't, in practice, but nested `Set.image (fun x : Nat => ...)`-style
/// expressions in the return type can contain stray `:` too, so this scans
/// from the end to find the separator immediately after the binder groups
/// rather than the first `:` anywhere).
fn split_at_top_level_colon(text: &str) -> Option<(&str, &str)> {
    let mut depth: i32 = 0;
    let mut last_top_level_colon = None;
    for (byte_idx, ch) in text.char_indices() {
        match ch {
            '(' | '{' | '[' => depth += 1,
            ')' | '}' | ']' => depth -= 1,
            ':' if depth == 0 => last_top_level_colon = Some(byte_idx),
            _ => {}
        }
    }
    let idx = last_top_level_colon?;
    Some((&text[..idx], &text[idx + 1..]))
}

/// Splits a run of bracketed binder groups (`"(a b : Nat) {n : Type}"`) into
/// its individual groups (`["(a b : Nat)", "{n : Type}"]`), respecting
/// nested brackets within a group.
fn split_binder_groups(text: &str) -> Vec<String> {
    let mut groups = Vec::new();
    let mut depth: i32 = 0;
    let mut current = String::new();

    for ch in text.chars() {
        match ch {
            '(' | '{' | '[' => {
                depth += 1;
                current.push(ch);
            }
            ')' | '}' | ']' => {
                depth -= 1;
                current.push(ch);
                if depth == 0 {
                    groups.push(current.trim().to_string());
                    current.clear();
                }
            }
            _ if depth == 0 => {
                // Whitespace between groups at top level — ignore.
            }
            _ => current.push(ch),
        }
    }

    groups
}

/// Replaces the `sorry` at `entry.line_number` with `proof` (one tactic per
/// line, indented to match the original `sorry` line), leaving the rest of
/// the file untouched. Only ever called after `proof` has kernel-verified
/// against the isolated goal — this does not re-verify anything itself.
pub fn apply_fix(entry: &SorryEntry, proof: &[String]) -> Result<()> {
    let content = std::fs::read_to_string(&entry.file_path)?;
    let mut lines: Vec<String> = content.lines().map(|l| l.to_string()).collect();

    let line_idx = entry.line_number.saturating_sub(1);
    let original_line = lines.get(line_idx).ok_or_else(|| {
        anyhow::anyhow!(
            "line {} out of range in {}",
            entry.line_number,
            entry.file_path
        )
    })?;
    let indent: String = original_line
        .chars()
        .take_while(|c| c.is_whitespace())
        .collect();

    let replacement: Vec<String> = proof
        .iter()
        .map(|tactic| format!("{indent}{tactic}"))
        .collect();

    lines.splice(line_idx..=line_idx, replacement);

    let mut new_content = lines.join("\n");
    new_content.push('\n');
    std::fs::write(&entry.file_path, new_content)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_extract_sorries() {
        let content = r#"
theorem add_zero (a : Nat) : a + 0 = a := by
  sorry

theorem mul_one (a : Nat) : a * 1 = a := by
  exact Nat.mul_one a
"#;
        let entries = extract_sorries(Path::new("test.lean"), content);
        assert_eq!(entries.len(), 1);
        assert_eq!(entries[0].theorem_name.as_deref(), Some("add_zero"));
        assert_eq!(entries[0].goal.as_deref(), Some("∀ (a : Nat), a + 0 = a"));
    }

    #[test]
    fn test_find_enclosing_theorem() {
        let lines = vec!["theorem foo : 1 = 1 := by", "  have h := 2", "  sorry"];
        assert_eq!(find_enclosing_theorem(&lines, 2).as_deref(), Some("foo"));
    }

    #[test]
    fn test_isolate_goal_no_binders() {
        let lines = vec!["theorem foo : 1 + 1 = 2 := by", "  sorry"];
        assert_eq!(isolate_goal(&lines, 0).as_deref(), Some("1 + 1 = 2"));
    }

    #[test]
    fn test_isolate_goal_multiple_binders() {
        let lines = vec![
            "theorem add_comm_demo (a b : Nat) : a + b = b + a := by",
            "  sorry",
        ];
        assert_eq!(
            isolate_goal(&lines, 0).as_deref(),
            Some("∀ (a b : Nat), a + b = b + a")
        );
    }

    #[test]
    fn test_isolate_goal_hypothesis_binder() {
        let lines = vec![
            "theorem pos_of_gt_zero (a : Nat) (h : a > 0) : a ≥ 1 := by",
            "  sorry",
        ];
        assert_eq!(
            isolate_goal(&lines, 0).as_deref(),
            Some("∀ (a : Nat) (h : a > 0), a ≥ 1")
        );
    }

    #[test]
    fn test_isolate_goal_signature_spanning_lines() {
        let lines = vec![
            "theorem long_one (a : Nat)",
            "    (b : Nat) : a + b = b + a := by",
            "  sorry",
        ];
        assert_eq!(
            isolate_goal(&lines, 0).as_deref(),
            Some("∀ (a : Nat) (b : Nat), a + b = b + a")
        );
    }

    #[test]
    fn test_extract_imports() {
        let lines = vec![
            "import Mathlib.Tactic",
            "",
            "theorem foo : 1 = 1 := by",
            "  sorry",
        ];
        assert_eq!(
            extract_imports(&lines),
            vec!["import Mathlib.Tactic".to_string()]
        );
    }

    #[test]
    fn test_apply_fix_replaces_sorry_line() {
        let dir = std::env::temp_dir().join("tpt_sorry_scanner_test");
        std::fs::create_dir_all(&dir).unwrap();
        let file_path = dir.join("apply_fix_test.lean");
        std::fs::write(
            &file_path,
            "theorem foo (a b : Nat) : a + b = b + a := by\n  sorry\n",
        )
        .unwrap();

        let entry = SorryEntry {
            file_path: file_path.display().to_string(),
            line_number: 2,
            theorem_name: Some("foo".to_string()),
            theorem_statement: String::new(),
            surrounding_context: String::new(),
            imports: vec![],
            goal: Some("∀ (a b : Nat), a + b = b + a".to_string()),
        };

        apply_fix(&entry, &["exact Nat.add_comm a b".to_string()]).unwrap();

        let updated = std::fs::read_to_string(&file_path).unwrap();
        assert_eq!(
            updated,
            "theorem foo (a b : Nat) : a + b = b + a := by\n  exact Nat.add_comm a b\n"
        );

        std::fs::remove_file(&file_path).ok();
    }
}
