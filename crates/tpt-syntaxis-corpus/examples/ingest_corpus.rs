use anyhow::Context;
use tpt_syntaxis_corpus::Corpus;

/// Ingest a domain-agnostic corpus and emit a worklist of candidate statements.
///
/// Usage:
///   cargo run -p tpt-syntaxis-corpus --example ingest_corpus [CORPUS] [WORKLIST]
///
/// Defaults: data/corpus/starter.json -> data/worklist.jsonl
fn main() -> anyhow::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let corpus_path = args
        .get(1)
        .cloned()
        .unwrap_or_else(|| "data/corpus/starter.json".to_string());
    let worklist_path = args
        .get(2)
        .cloned()
        .unwrap_or_else(|| "data/worklist.jsonl".to_string());

    let corpus = Corpus::from_path(&corpus_path)
        .with_context(|| format!("failed to load corpus from {}", corpus_path))?;
    corpus
        .validate()
        .context("corpus failed validation; see errors above")?;

    println!(
        "Loaded corpus: {} entries from {}",
        corpus.entries.len(),
        corpus_path
    );
    println!("By domain:");
    for (domain, count) in corpus.domain_counts() {
        let label = if domain.is_empty() {
            "(untagged)"
        } else {
            &domain
        };
        println!("  {:>3}  {}", count, label);
    }

    let worklist = corpus.to_worklist();
    let (t, f, u) = worklist.truth_counts();
    worklist
        .write(&worklist_path)
        .with_context(|| format!("failed to write worklist to {}", worklist_path))?;
    println!(
        "Wrote worklist: {} items (truth: {} true, {} false, {} unknown) -> {}",
        worklist.items.len(),
        t,
        f,
        u,
        worklist_path
    );

    Ok(())
}
