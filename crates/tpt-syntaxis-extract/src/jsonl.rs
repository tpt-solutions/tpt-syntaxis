use anyhow::Result;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;

/// Write JSONL records to a file.
pub fn write_jsonl(path: impl AsRef<Path>, records: &[String]) -> Result<()> {
    let mut file = std::fs::File::create(path)?;
    for record in records {
        writeln!(file, "{}", record)?;
    }
    Ok(())
}

/// Read JSONL records from a file.
pub fn read_jsonl(path: impl AsRef<Path>) -> Result<Vec<String>> {
    let file = std::fs::File::open(path)?;
    let reader = BufReader::new(file);
    let records: Vec<String> = reader.lines().filter_map(|l| l.ok()).collect();
    Ok(records)
}

/// Append a JSONL record to a file.
pub fn append_jsonl(path: impl AsRef<Path>, record: &str) -> Result<()> {
    let mut file = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)?;
    writeln!(file, "{}", record)?;
    Ok(())
}

/// Count records in a JSONL file.
pub fn count_jsonl(path: impl AsRef<Path>) -> Result<usize> {
    let file = std::fs::File::open(path)?;
    let reader = BufReader::new(file);
    Ok(reader.lines().count())
}
