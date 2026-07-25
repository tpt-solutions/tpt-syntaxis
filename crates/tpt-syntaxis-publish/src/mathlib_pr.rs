use anyhow::Result;
use reqwest::Client;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PrResult {
    pub pr_number: Option<u64>,
    pub pr_url: Option<String>,
    pub success: bool,
    pub message: String,
}

pub struct MathlibPrCreator {
    client: Client,
    github_token: String,
    mathlib_repo: String,
}

impl MathlibPrCreator {
    pub fn new(github_token: &str, mathlib_repo: &str) -> Self {
        Self {
            client: Client::new(),
            github_token: github_token.to_string(),
            mathlib_repo: mathlib_repo.to_string(),
        }
    }

    pub async fn create_pr(
        &self,
        branch_name: &str,
        title: &str,
        body: &str,
        file_changes: &[(String, String)], // (path, content)
    ) -> Result<PrResult> {
        // Step 1: Create a new branch
        self.create_branch(branch_name).await?;

        // Step 2: Commit file changes
        for (path, content) in file_changes {
            self.commit_file(branch_name, path, content).await?;
        }

        // Step 3: Create PR via GitHub API
        let pr = self.open_pr(branch_name, title, body).await?;

        Ok(pr)
    }

    async fn create_branch(&self, branch_name: &str) -> Result<()> {
        let base_sha = self.get_default_branch_sha().await?;

        let url = format!(
            "https://api.github.com/repos/{}/git/refs",
            self.mathlib_repo
        );

        self.client
            .post(&url)
            .header("Authorization", format!("token {}", self.github_token))
            .header("Accept", "application/vnd.github.v3+json")
            .json(&json!({
                "ref": format!("refs/heads/{}", branch_name),
                "sha": base_sha
            }))
            .send()
            .await?;

        Ok(())
    }

    async fn get_default_branch_sha(&self) -> Result<String> {
        let url = format!(
            "https://api.github.com/repos/{}",
            self.mathlib_repo
        );

        let resp: Value = self
            .client
            .get(&url)
            .header("Authorization", format!("token {}", self.github_token))
            .send()
            .await?
            .json()
            .await?;

        Ok(resp["default_branch"].as_str().unwrap_or("main").to_string())
    }

    async fn commit_file(&self, branch: &str, path: &str, content: &str) -> Result<()> {
        let url = format!(
            "https://api.github.com/repos/{}/contents/{}",
            self.mathlib_repo, path
        );

        let encoded = base64::encode(content.as_bytes());

        self.client
            .put(&url)
            .header("Authorization", format!("token {}", self.github_token))
            .json(&json!({
                "message": format!("TPT Syntaxis: add {}", path),
                "content": encoded,
                "branch": branch
            }))
            .send()
            .await?;

        Ok(())
    }

    async fn open_pr(&self, branch: &str, title: &str, body: &str) -> Result<PrResult> {
        let url = format!(
            "https://api.github.com/repos/{}/pulls",
            self.mathlib_repo
        );

        let resp: Value = self
            .client
            .post(&url)
            .header("Authorization", format!("token {}", self.github_token))
            .json(&json!({
                "title": title,
                "body": body,
                "head": branch,
                "base": "master"
            }))
            .send()
            .await?
            .json()
            .await?;

        Ok(PrResult {
            pr_number: resp["number"].as_u64(),
            pr_url: resp["html_url"].as_str().map(|s| s.to_string()),
            success: resp["number"].is_number(),
            message: if resp["number"].is_number() {
                format!("PR #{} created successfully", resp["number"])
            } else {
                format!(
                    "PR creation failed: {}",
                    resp["message"].as_str().unwrap_or("unknown error")
                )
            },
        })
    }

    pub fn format_pr_body(
        &self,
        theorem_name: &str,
        statement: &str,
        proof: &str,
        significance: &str,
    ) -> String {
        format!(
            r#"## Resolved: `{theorem_name}`

**Statement:** `{statement}`

### Proof

```lean
{proof}
```

### Significance

{significance}

---

*Proof generated and verified by TPT Syntaxis.*
*Automated discovery engine combining Lean 4 kernel verification with symbolic and AI-guided search.*"#
        )
    }
}

// Simple base64 encoding (no dependency needed for this)
mod base64 {
    pub fn encode(data: &[u8]) -> String {
        const CHARS: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        let mut result = String::new();
        for chunk in data.chunks(3) {
            let b0 = chunk[0] as u32;
            let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
            let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
            let triple = (b0 << 16) | (b1 << 8) | b2;

            result.push(CHARS[((triple >> 18) & 0x3F) as usize] as char);
            result.push(CHARS[((triple >> 12) & 0x3F) as usize] as char);
            if chunk.len() > 1 {
                result.push(CHARS[((triple >> 6) & 0x3F) as usize] as char);
            } else {
                result.push('=');
            }
            if chunk.len() > 2 {
                result.push(CHARS[(triple & 0x3F) as usize] as char);
            } else {
                result.push('=');
            }
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_format_pr_body() {
        let creator = MathlibPrCreator::new("test", "test/repo");
        let body = creator.format_pr_body(
            "add_zero",
            "theorem add_zero (a : Nat) : a + 0 = a",
            "simp [Nat.add_zero]",
            "Trivial",
        );
        assert!(body.contains("add_zero"));
        assert!(body.contains("TPT Syntaxis"));
    }
}
