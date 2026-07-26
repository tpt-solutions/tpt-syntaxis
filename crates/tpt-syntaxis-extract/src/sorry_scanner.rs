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
}

/// Scan a directory for Lean files containing `sorry`.
pub fn scan_sorries(root: impl AsRef<Path>) -> Result<Vec<SorryEntry>> {
    let mut entries = Vec::new();

    for entry in WalkDir::new(root)
        .into_iter()
        .filter_map(|e| e.ok())
        .filter(|e| {
            e.path().extension().is_some_and(|ext| ext == "lean")
        })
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

    for (idx, line) in lines.iter().enumerate() {
        if line.contains("sorry") && !line.trim().starts_with("--") {
            let theorem_name = find_enclosing_theorem(&lines, idx);
            let statement = extract_theorem_statement(&lines, idx);
            let context = extract_surrounding_context(&lines, idx, 5);

            entries.push(SorryEntry {
                file_path: file_path.display().to_string(),
                line_number: idx + 1,
                theorem_name,
                theorem_statement: statement,
                surrounding_context: context,
            });
        }
    }

    entries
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
    }

    #[test]
    fn test_find_enclosing_theorem() {
        let lines = vec![
            "theorem foo : 1 = 1 := by",
            "  have h := 2",
            "  sorry",
        ];
        assert_eq!(
            find_enclosing_theorem(&lines, 2).as_deref(),
            Some("foo")
        );
    }
}
