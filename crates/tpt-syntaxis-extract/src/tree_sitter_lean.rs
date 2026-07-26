use anyhow::Result;
use serde::{Deserialize, Serialize};
use std::path::Path;

/// Lean AST node representation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeanAstNode {
    pub kind: String,
    pub text: String,
    pub start_line: usize,
    pub end_line: usize,
    pub children: Vec<LeanAstNode>,
}

/// Lean AST representation of a file.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeanAst {
    pub root: LeanAstNode,
    pub file_path: String,
}

/// Lean AST parser using tree-sitter grammar.
///
/// When the `tree-sitter-lean` crate is available, uses it for full AST parsing.
/// Falls back to regex-based extraction for basic structures.
pub struct LeanParser;

impl Default for LeanParser {
    fn default() -> Self {
        Self::new()
    }
}

impl LeanParser {
    pub fn new() -> Self {
        Self
    }

    pub fn parse_file(&self, path: impl AsRef<Path>) -> Result<LeanAst> {
        let content = std::fs::read_to_string(path.as_ref())?;
        let root = self.parse_content(&content);

        Ok(LeanAst {
            root,
            file_path: path.as_ref().display().to_string(),
        })
    }

    pub fn parse_content(&self, content: &str) -> LeanAstNode {
        let mut children = Vec::new();

        for (idx, line) in content.lines().enumerate() {
            let trimmed = line.trim();

            if trimmed.starts_with("theorem ") || trimmed.starts_with("lemma ") {
                children.push(self.parse_theorem(trimmed, idx));
            } else if trimmed.starts_with("def ") {
                children.push(self.parse_def(trimmed, idx));
            } else if trimmed.starts_with("namespace ") {
                children.push(LeanAstNode {
                    kind: "namespace".to_string(),
                    text: trimmed.to_string(),
                    start_line: idx,
                    end_line: idx,
                    children: vec![],
                });
            } else if trimmed.starts_with("import ") {
                children.push(LeanAstNode {
                    kind: "import".to_string(),
                    text: trimmed.to_string(),
                    start_line: idx,
                    end_line: idx,
                    children: vec![],
                });
            } else if trimmed == "sorry" {
                children.push(LeanAstNode {
                    kind: "sorry".to_string(),
                    text: "sorry".to_string(),
                    start_line: idx,
                    end_line: idx,
                    children: vec![],
                });
            } else if trimmed.starts_with("by") {
                children.push(LeanAstNode {
                    kind: "by_block".to_string(),
                    text: trimmed.to_string(),
                    start_line: idx,
                    end_line: idx,
                    children: vec![],
                });
            }
        }

        LeanAstNode {
            kind: "file".to_string(),
            text: content.to_string(),
            start_line: 0,
            end_line: content.lines().count(),
            children,
        }
    }

    fn parse_theorem(&self, line: &str, line_num: usize) -> LeanAstNode {
        let name = line
            .split_whitespace()
            .nth(1)
            .unwrap_or("unknown")
            .split(|c: char| c.is_whitespace() || c == ':' || c == '(')
            .next()
            .unwrap_or("unknown")
            .to_string();

        LeanAstNode {
            kind: "theorem".to_string(),
            text: line.to_string(),
            start_line: line_num,
            end_line: line_num,
            children: vec![LeanAstNode {
                kind: "name".to_string(),
                text: name,
                start_line: line_num,
                end_line: line_num,
                children: vec![],
            }],
        }
    }

    fn parse_def(&self, line: &str, line_num: usize) -> LeanAstNode {
        LeanAstNode {
            kind: "def".to_string(),
            text: line.to_string(),
            start_line: line_num,
            end_line: line_num,
            children: vec![],
        }
    }

    /// Extract all theorem names from an AST.
    pub fn theorem_names(ast: &LeanAst) -> Vec<String> {
        Self::collect_names(&ast.root, "theorem")
    }

    /// Extract all sorry locations from an AST.
    pub fn sorry_locations(ast: &LeanAst) -> Vec<usize> {
        Self::collect_sorry_lines(&ast.root)
    }

    fn collect_names(node: &LeanAstNode, kind: &str) -> Vec<String> {
        let mut names = Vec::new();
        if node.kind == kind {
            for child in &node.children {
                if child.kind == "name" {
                    names.push(child.text.clone());
                }
            }
        }
        for child in &node.children {
            names.extend(Self::collect_names(child, kind));
        }
        names
    }

    fn collect_sorry_lines(node: &LeanAstNode) -> Vec<usize> {
        let mut lines = Vec::new();
        if node.kind == "sorry" {
            lines.push(node.start_line);
        }
        for child in &node.children {
            lines.extend(Self::collect_sorry_lines(child));
        }
        lines
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_theorems() {
        let content = r#"
import Mathlib.Init

theorem add_zero (a : Nat) : a + 0 = a := by
  sorry

theorem mul_one (a : Nat) : a * 1 = a := by
  exact Nat.mul_one a
"#;
        let parser = LeanParser::new();
        let ast = parser.parse_content(content);

        let names = LeanParser::theorem_names(&LeanAst {
            root: ast,
            file_path: "test.lean".to_string(),
        });

        assert_eq!(names, vec!["add_zero", "mul_one"]);
    }

    #[test]
    fn test_sorry_locations() {
        let content = r#"
theorem a : True := by
  sorry
theorem b : True := by
  trivial
"#;
        let parser = LeanParser::new();
        let ast = parser.parse_content(content);

        let lines = LeanParser::sorry_locations(&LeanAst {
            root: ast,
            file_path: "test.lean".to_string(),
        });

        assert_eq!(lines, vec![2]);
    }
}
