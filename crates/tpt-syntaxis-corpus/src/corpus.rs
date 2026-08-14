use std::collections::HashSet;
use std::path::Path;

use anyhow::{bail, Context, Result};
use serde::{Deserialize, Serialize};

/// Whether a corpus statement is believed true, false, or open/unknown.
///
/// In autoformalization we translate *known-true* results, so most entries are
/// `True`. `False` and `Unknown` are supported so the corpus can also carry
/// adversarial or open cases that later phases must treat differently.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(rename_all = "lowercase")]
pub enum ExpectedTruth {
    True,
    False,
    #[default]
    Unknown,
}

/// A single informal statement plus the metadata needed to autoformalize it.
///
/// Domain-agnostic by design: every field other than `informal_statement` and
/// `source_citation` is optional, and `domain` is a free-form tag (not a fixed
/// enum) so the corpus is not hardcoded to one mathematical area.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CorpusEntry {
    /// Stable, unique id within the corpus (e.g. `nt-001`).
    pub id: String,
    /// Free-form domain tag used for grouping/filtering (e.g. `lists`).
    #[serde(default)]
    pub domain: String,
    /// The natural-language statement to be formalized.
    pub informal_statement: String,
    /// Where the statement comes from (textbook exercise, public-domain work, etc.).
    pub source_citation: String,
    /// What the statement is believed to be. Defaults to `Unknown`.
    #[serde(default)]
    pub expected_truth: ExpectedTruth,
    /// Optional Lean skeleton (`theorem name : stmt := by sorry`) giving a
    /// head-start formal target. Left to later phases (`correspond`, `forge`)
    /// to verify or refine.
    #[serde(default)]
    pub formal_target: Option<String>,
    /// Optional free-text notes (proof strategy hints, caveats, etc.).
    #[serde(default)]
    pub notes: String,
}

/// A parsed, in-memory corpus of [`CorpusEntry`] values.
#[derive(Debug, Clone, Default)]
pub struct Corpus {
    pub entries: Vec<CorpusEntry>,
}

impl Corpus {
    /// Load a corpus from a file, auto-detecting JSON array vs JSONL layout.
    pub fn from_path(path: impl AsRef<Path>) -> Result<Self> {
        let path = path.as_ref();
        let raw = std::fs::read_to_string(path)
            .with_context(|| format!("reading corpus file {}", path.display()))?;
        Self::parse_str(&raw).with_context(|| format!("parsing corpus file {}", path.display()))
    }

    /// Parse a corpus from a string.
    ///
    /// A leading `[` is treated as a single JSON array; anything else is parsed
    /// line-by-line as JSONL (blank lines ignored).
    pub fn parse_str(s: &str) -> Result<Self> {
        let trimmed = s.trim_start();
        if trimmed.starts_with('[') {
            Self::from_json_array(s)
        } else {
            Self::from_jsonl(s)
        }
    }

    /// Parse a single JSON array of entries.
    pub fn from_json_array(s: &str) -> Result<Self> {
        let entries: Vec<CorpusEntry> =
            serde_json::from_str(s).context("parsing corpus JSON array")?;
        Ok(Self { entries })
    }

    /// Parse newline-delimited JSON, skipping blank lines.
    pub fn from_jsonl(s: &str) -> Result<Self> {
        let mut entries = Vec::new();
        for (i, line) in s.lines().enumerate() {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            let entry: CorpusEntry = serde_json::from_str(line)
                .with_context(|| format!("parsing corpus JSONL line {}", i + 1))?;
            entries.push(entry);
        }
        Ok(Self { entries })
    }

    /// Validate structural invariants: non-empty required fields and unique ids.
    pub fn validate(&self) -> Result<()> {
        let mut seen = HashSet::new();
        for entry in &self.entries {
            if entry.id.trim().is_empty() {
                bail!("corpus entry has an empty id");
            }
            if entry.informal_statement.trim().is_empty() {
                bail!("corpus entry {} has an empty informal_statement", entry.id);
            }
            if entry.source_citation.trim().is_empty() {
                bail!("corpus entry {} has an empty source_citation", entry.id);
            }
            if !seen.insert(entry.id.clone()) {
                bail!("duplicate corpus id: {}", entry.id);
            }
        }
        Ok(())
    }

    /// Entries whose `domain` matches `domain` (exact, case-sensitive).
    pub fn by_domain(&self, domain: &str) -> Vec<&CorpusEntry> {
        self.entries.iter().filter(|e| e.domain == domain).collect()
    }

    /// Count of entries per domain.
    pub fn domain_counts(&self) -> Vec<(String, usize)> {
        let mut counts: Vec<(String, usize)> = Vec::new();
        for entry in &self.entries {
            match counts.iter_mut().find(|(d, _)| d == &entry.domain) {
                Some((_, n)) => *n += 1,
                None => counts.push((entry.domain.clone(), 1)),
            }
        }
        counts.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
        counts
    }

    /// Convert every entry into a [`Worklist`].
    pub fn to_worklist(&self) -> crate::worklist::Worklist {
        crate::worklist::Worklist::from_corpus(self)
    }
}
