use anyhow::Result;
use base64::Engine as _;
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

/// Describes the target GitHub repository and base branch a PR is opened
/// against. For Mathlib4 this is normally a *community fork* (you cannot push
/// branches to `leanprover-community/mathlib4` directly) and the base branch is
/// `master`.
#[derive(Debug, Clone)]
pub struct MathlibPrTarget {
    /// `owner/repo` of the fork to push the branch to and open the PR from.
    pub repo: String,
    /// Base branch the PR targets (defaults to `master` for Mathlib4).
    pub base_branch: String,
}

impl MathlibPrTarget {
    pub fn new(repo: &str) -> Self {
        Self {
            repo: repo.to_string(),
            base_branch: "master".to_string(),
        }
    }
}

pub struct MathlibPrCreator {
    client: Client,
    github_token: String,
    target: MathlibPrTarget,
}

impl MathlibPrCreator {
    pub fn new(github_token: &str, target: MathlibPrTarget) -> Self {
        Self {
            client: Client::new(),
            github_token: github_token.to_string(),
            target,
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

        let url = format!("https://api.github.com/repos/{}/git/refs", self.target.repo);

        self.client
            .post(&url)
            .header("Authorization", format!("token {}", self.github_token))
            .header("Accept", "application/vnd.github.v3+json")
            .header("User-Agent", "tpt-syntaxis-publish")
            .json(&json!({
                "ref": format!("refs/heads/{}", branch_name),
                "sha": base_sha
            }))
            .send()
            .await?;

        Ok(())
    }

    async fn get_default_branch_sha(&self) -> Result<String> {
        let url = format!("https://api.github.com/repos/{}", self.target.repo);

        let resp: Value = self
            .client
            .get(&url)
            .header("Authorization", format!("token {}", self.github_token))
            .header("User-Agent", "tpt-syntaxis-publish")
            .send()
            .await?
            .json()
            .await?;

        Ok(resp["default_branch"]
            .as_str()
            .unwrap_or(&self.target.base_branch)
            .to_string())
    }

    async fn commit_file(&self, branch: &str, path: &str, content: &str) -> Result<()> {
        let url = format!(
            "https://api.github.com/repos/{}/contents/{}",
            self.target.repo, path
        );

        let encoded = base64::engine::general_purpose::STANDARD.encode(content.as_bytes());

        self.client
            .put(&url)
            .header("Authorization", format!("token {}", self.github_token))
            .header("User-Agent", "tpt-syntaxis-publish")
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
        let url = format!("https://api.github.com/repos/{}/pulls", self.target.repo);

        let resp: Value = self
            .client
            .post(&url)
            .header("Authorization", format!("token {}", self.github_token))
            .header("User-Agent", "tpt-syntaxis-publish")
            .json(&json!({
                "title": title,
                "body": body,
                "head": branch,
                "base": self.target.base_branch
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
*Autoformalization pipeline: the human/LLM proposes, the Lean 4 kernel disposes.*"#
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_format_pr_body() {
        let creator = MathlibPrCreator::new("test", MathlibPrTarget::new("test/repo"));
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
