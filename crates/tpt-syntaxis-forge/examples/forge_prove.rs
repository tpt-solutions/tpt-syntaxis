use std::path::Path;

use tpt_syntaxis_corpus::{Corpus, Worklist, WorklistItem};
use tpt_syntaxis_forge::{forge_one, forge_worklist_resumable, ForgeConfig};

/// Autoformalize + prove starter statements through the Lean kernel, with an
/// optional durable checkpoint for resumable / interruptible runs.
///
/// Usage:
///   cargo run -p tpt-syntaxis-forge --example forge_prove [CORPUS_ID] [--emit] [--checkpoint PATH]
///
/// With --checkpoint PATH, progress is persisted after each item; re-running the
/// same command resumes from the last checkpoint instead of recomputing.
#[tokio::main]
async fn main() {
    // Structured logging of pipeline state.
    tracing_subscriber::fmt()
        .with_env_filter(std::env::var("RUST_LOG").unwrap_or_else(|_| "info".to_string()))
        .with_target(false)
        .init();

    let args: Vec<String> = std::env::args().collect();
    let id_filter = args.get(1).filter(|a| !a.starts_with("--")).cloned();
    let emit = args.iter().any(|a| a == "--emit");
    let checkpoint_arg = args
        .iter()
        .position(|a| a == "--checkpoint")
        .and_then(|i| args.get(i + 1).cloned());

    let worklist = Worklist::read("data/worklist.jsonl")
        .or_else(|_| {
            let corpus = Corpus::from_path("data/corpus/starter.json")?;
            Ok::<_, anyhow::Error>(corpus.to_worklist())
        })
        .expect("need data/worklist.jsonl or data/corpus/starter.json");

    let easy = ["nt-002", "real-001", "alg-002", "alg-001", "nt-003"];
    let targets: Vec<WorklistItem> = worklist
        .items
        .into_iter()
        .filter(|it| match &id_filter {
            Some(id) => &it.corpus_id == id,
            None => easy.contains(&it.corpus_id.as_str()),
        })
        .collect();

    let root = Path::new(".");
    let config = ForgeConfig {
        data_dir: if emit {
            Some(Path::new("data").to_path_buf())
        } else {
            None
        },
        ..Default::default()
    };

    let outcomes = match &checkpoint_arg {
        Some(cp) => forge_worklist_resumable(root, &targets, &config, Path::new(cp))
            .await
            .expect("checkpointed forge run"),
        None => {
            let mut out = Vec::with_capacity(targets.len());
            for item in &targets {
                out.push(forge_one(root, item, &config).await);
            }
            out
        }
    };

    let mut verified = 0;
    for outcome in &outcomes {
        if outcome.verified {
            verified += 1;
            println!(
                "[VERIFIED] {} — proof: {}",
                outcome.corpus_id,
                outcome.proof.clone().unwrap().join("; ")
            );
        } else if !outcome.faithful {
            println!(
                "[REJECTED at correspondence gate] {}",
                outcome
                    .correspondence_issues
                    .iter()
                    .map(|i| format!("{:?}", i.kind))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
        } else {
            println!("[UNPROVED] {}", outcome.log.lines().next().unwrap_or(""));
        }
    }

    println!(
        "\nMilestone check: {}/{} target(s) formally proved and kernel-verified.",
        verified,
        outcomes.len()
    );
}
