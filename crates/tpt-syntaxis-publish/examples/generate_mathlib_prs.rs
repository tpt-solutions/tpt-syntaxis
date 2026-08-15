//! Generate Mathlib-PR-ready artifacts from the verified autoformalization
//! results recorded in `data/discoveries.jsonl`.
//!
//! Run with no args to write `.lean`/`.md` files into `data/mathlib_pr/`:
//!
//! ```sh
//! cargo run -p tpt-syntaxis-publish --example generate_mathlib_prs
//! ```
//!
//! To also attempt opening PRs against a Mathlib community fork, set the
//! environment variables `GITHUB_TOKEN` (a token with write access to the fork)
//! and `MATHLIB_FORK` (`owner/repo` of your fork), and pass `--submit`:
//!
//! ```sh
//! GITHUB_TOKEN=ghp_xxx MATHLIB_FORK=you/mathlib4 \
//!   cargo run -p tpt-syntaxis-publish --example generate_mathlib_prs -- --submit
//! ```

use std::collections::HashMap;
use std::path::PathBuf;

use tpt_syntaxis_publish::mathlib_artifact::{
    read_discoveries, write_pr_artifacts, ArtifactConfig,
};
use tpt_syntaxis_publish::mathlib_pr::{MathlibPrCreator, MathlibPrTarget};

#[tokio::main]
async fn main() -> anyhow::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let submit = args.iter().any(|a| a == "--submit");

    let root = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let discoveries_path = root.join("data/discoveries.jsonl");
    let corpus_path = root.join("data/corpus/starter.json");

    let records = read_discoveries(&discoveries_path)?;
    let corpus = tpt_syntaxis_corpus::Corpus::from_path(&corpus_path)?;

    // Map corpus id -> (informal_statement, source_citation).
    let mut meta: HashMap<String, (String, String)> = HashMap::new();
    for e in &corpus.entries {
        meta.insert(
            e.id.clone(),
            (e.informal_statement.clone(), e.source_citation.clone()),
        );
    }

    let cfg = ArtifactConfig {
        out_dir: root.join("data/mathlib_pr"),
        module: "Autoformalized".to_string(),
    };

    let fork = std::env::var("MATHLIB_FORK").ok();
    let token = std::env::var("GITHUB_TOKEN").ok();
    let creator = match (&token, &fork) {
        (Some(t), Some(r)) => Some(MathlibPrCreator::new(t, MathlibPrTarget::new(r))),
        _ => None,
    };

    let mut emitted = 0usize;
    for rec in &records {
        if rec.significance != "Autoformalized" {
            continue;
        }
        // The discovery `name` holds the corpus id (forge records
        // `item.corpus_id` as the theorem name), which is the key into the
        // corpus for citation + informal statement. The corpus `formal_target`
        // also carries a descriptive Lean theorem name we prefer for the PR.
        let meta = meta.get(&rec.name).cloned();
        let (informal, citation) = meta
            .clone()
            .unwrap_or_else(|| (rec.statement.clone(), "n/a".to_string()));
        let descriptive = corpus_entry_name(&corpus, &rec.name);

        // Clone the record so we can swap in the descriptive theorem name
        // (the corpus id is preserved in the `Original corpus id` comment via
        // `rec.id`).
        let mut record = rec.clone();
        if let Some(name) = descriptive {
            record.name = name;
        }

        let art = write_pr_artifacts(&cfg, &record, &citation, &informal)?;
        println!(
            "wrote {} (corpus {})",
            art.lean_path.file_name().unwrap().to_string_lossy(),
            rec.name
        );
        emitted += 1;

        if submit {
            if let Some(creator) = &creator {
                let branch = format!("tpt-auto-{}", rec.name);
                let title = format!("[autoformalized] {}", rec.name);
                let rel = art
                    .lean_path
                    .strip_prefix(&root)
                    .unwrap_or(&art.lean_path)
                    .to_string_lossy()
                    .to_string();
                let pr = creator
                    .create_pr(&branch, &title, &art.md, &[(rel, art.lean.clone())])
                    .await?;
                println!("  PR: {}", pr.message);
            } else {
                println!("  (skipping submit: set GITHUB_TOKEN and MATHLIB_FORK to open a PR)");
            }
        }
    }

    println!("Generated {emitted} Mathlib PR artifact(s) under data/mathlib_pr/");
    Ok(())
}

/// Extract the descriptive theorem name from a corpus `formal_target`, e.g.
/// `theorem int_abs_nonneg (a : Int) : …` → `int_abs_nonneg`.
fn corpus_entry_name(corpus: &tpt_syntaxis_corpus::Corpus, corpus_id: &str) -> Option<String> {
    let entry = corpus.entries.iter().find(|e| e.id == corpus_id)?;
    let ft = entry.formal_target.as_ref()?;
    let rest = ft.trim().strip_prefix("theorem ")?.trim();
    let name: String = rest.chars().take_while(|c| !c.is_whitespace()).collect();
    if name.is_empty() {
        None
    } else {
        Some(name)
    }
}
