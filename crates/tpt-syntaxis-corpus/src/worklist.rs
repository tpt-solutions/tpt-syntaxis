use std::path::Path;

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};

use crate::corpus::{Corpus, CorpusEntry, ExpectedTruth};

/// One executable unit handed to the autoformalization pipeline (Phase 2/3).
///
/// A worklist item is a flattened, pipeline-ready view of a [`CorpusEntry`]:
/// everything a later stage needs to attempt formalization, with no optional
/// ambiguity about what to prove (`expected_truth`) or where it came from
/// (`source_citation`, for human review).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WorklistItem {
    pub corpus_id: String,
    pub domain: String,
    pub informal_statement: String,
    pub source_citation: String,
    pub expected_truth: ExpectedTruth,
    #[serde(default)]
    pub formal_target: Option<String>,
    #[serde(default)]
    pub notes: String,
}

impl WorklistItem {
    pub fn from_entry(entry: &CorpusEntry) -> Self {
        Self {
            corpus_id: entry.id.clone(),
            domain: entry.domain.clone(),
            informal_statement: entry.informal_statement.clone(),
            source_citation: entry.source_citation.clone(),
            expected_truth: entry.expected_truth,
            formal_target: entry.formal_target.clone(),
            notes: entry.notes.clone(),
        }
    }
}

/// A worklist: the ordered set of candidate statements to process.
///
/// Serializes to JSONL (one [`WorklistItem`] per line) so it can be appended to,
/// resumed from, and inspected like the rest of the project's `.jsonl` artifacts.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct Worklist {
    pub items: Vec<WorklistItem>,
}

impl Worklist {
    /// Build a worklist containing every entry in `corpus`.
    pub fn from_corpus(corpus: &Corpus) -> Self {
        Self {
            items: corpus
                .entries
                .iter()
                .map(WorklistItem::from_entry)
                .collect(),
        }
    }

    /// Build a worklist restricted to the given domains (exact match).
    /// An empty `domains` slice selects everything.
    pub fn from_corpus_domains(corpus: &Corpus, domains: &[String]) -> Self {
        if domains.is_empty() {
            return Self::from_corpus(corpus);
        }
        Self {
            items: corpus
                .entries
                .iter()
                .filter(|e| domains.iter().any(|d| d == &e.domain))
                .map(WorklistItem::from_entry)
                .collect(),
        }
    }

    /// Serialize to JSONL (blank string if empty).
    pub fn to_jsonl(&self) -> Result<String> {
        let mut out = String::new();
        for item in &self.items {
            let line = serde_json::to_string(item).context("serializing worklist item")?;
            out.push_str(&line);
            out.push('\n');
        }
        Ok(out)
    }

    /// Write the worklist as JSONL to `path`.
    pub fn write(&self, path: impl AsRef<Path>) -> Result<()> {
        let path = path.as_ref();
        let data = self.to_jsonl()?;
        std::fs::write(path, data)
            .with_context(|| format!("writing worklist to {}", path.display()))?;
        Ok(())
    }

    /// Read a worklist previously written with [`Worklist::write`].
    pub fn read(path: impl AsRef<Path>) -> Result<Self> {
        let path = path.as_ref();
        let raw = std::fs::read_to_string(path)
            .with_context(|| format!("reading worklist {}", path.display()))?;
        Self::from_jsonl(&raw)
    }

    /// Parse a worklist from JSONL text (blank lines ignored).
    pub fn from_jsonl(s: &str) -> Result<Self> {
        let mut items = Vec::new();
        for (i, line) in s.lines().enumerate() {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            let item: WorklistItem = serde_json::from_str(line)
                .with_context(|| format!("parsing worklist line {}", i + 1))?;
            items.push(item);
        }
        Ok(Self { items })
    }

    /// Counts of items per `expected_truth`, for pipeline reporting.
    pub fn truth_counts(&self) -> (usize, usize, usize) {
        let mut true_n = 0;
        let mut false_n = 0;
        let mut unknown_n = 0;
        for item in &self.items {
            match item.expected_truth {
                ExpectedTruth::True => true_n += 1,
                ExpectedTruth::False => false_n += 1,
                ExpectedTruth::Unknown => unknown_n += 1,
            }
        }
        (true_n, false_n, unknown_n)
    }
}
