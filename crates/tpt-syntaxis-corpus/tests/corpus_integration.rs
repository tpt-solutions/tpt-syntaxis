use tpt_syntaxis_corpus::{Corpus, ExpectedTruth, Worklist, WorklistItem};

const SAMPLE_ARRAY: &str = r#"[
  {
    "id": "a-1",
    "domain": "numbers",
    "informal_statement": "Every natural is less than 2^n.",
    "source_citation": "some book",
    "expected_truth": "true",
    "formal_target": "theorem a1 : True := by sorry"
  },
  {
    "id": "a-2",
    "domain": "numbers",
    "informal_statement": "Addition commutes.",
    "source_citation": "some book",
    "expected_truth": "false"
  }
]"#;

const SAMPLE_JSONL: &str = r#"
{"id":"j-1","domain":"lists","informal_statement":"rev rev xs = xs","source_citation":"notes"}
{"id":"j-2","domain":"lists","informal_statement":"length (rev xs) = length xs","source_citation":"notes","expected_truth":"true"}
"#;

#[test]
fn parses_json_array_layout() {
    let corpus = Corpus::parse_str(SAMPLE_ARRAY).expect("should parse array");
    assert_eq!(corpus.entries.len(), 2);
    assert_eq!(corpus.entries[0].domain, "numbers");
    assert_eq!(corpus.entries[0].expected_truth, ExpectedTruth::True);
    assert_eq!(corpus.entries[1].expected_truth, ExpectedTruth::False);
    // Optional fields default correctly.
    assert_eq!(corpus.entries[1].formal_target, None);
    assert_eq!(corpus.entries[1].notes, "");
}

#[test]
fn parses_jsonl_layout() {
    let corpus = Corpus::parse_str(SAMPLE_JSONL).expect("should parse jsonl");
    assert_eq!(corpus.entries.len(), 2);
    assert_eq!(corpus.entries[0].expected_truth, ExpectedTruth::Unknown);
    assert_eq!(corpus.entries[1].expected_truth, ExpectedTruth::True);
}

#[test]
fn validation_rejects_empty_required_fields() {
    let bad = r#"[{"id":"","domain":"x","informal_statement":"","source_citation":""}]"#;
    let corpus = Corpus::parse_str(bad).unwrap();
    assert!(corpus.validate().is_err());
}

#[test]
fn validation_rejects_duplicate_ids() {
    let dup = r#"[
      {"id":"d","domain":"x","informal_statement":"s1","source_citation":"c"},
      {"id":"d","domain":"x","informal_statement":"s2","source_citation":"c"}
    ]"#;
    let corpus = Corpus::parse_str(dup).unwrap();
    let err = corpus.validate().expect_err("duplicate ids must fail");
    assert!(err.to_string().contains("duplicate"));
}

#[test]
fn by_domain_filters_entries() {
    let corpus = Corpus::parse_str(SAMPLE_ARRAY).unwrap();
    let numbers = corpus.by_domain("numbers");
    assert_eq!(numbers.len(), 2);
    assert!(corpus.by_domain("lists").is_empty());
}

#[test]
fn worklist_round_trips_through_jsonl() {
    let corpus = Corpus::parse_str(SAMPLE_ARRAY).unwrap();
    let worklist = Worklist::from_corpus(&corpus);
    assert_eq!(worklist.items.len(), 2);

    let jsonl = worklist.to_jsonl().expect("serialize");
    assert_eq!(jsonl.lines().count(), 2);

    let restored = Worklist::from_jsonl(&jsonl).expect("parse jsonl");
    assert_eq!(restored.items.len(), 2);
    assert_eq!(restored.items[0].corpus_id, "a-1");
    assert_eq!(restored.items[0].expected_truth, ExpectedTruth::True);
    assert_eq!(restored.items[1].formal_target, None);
}

#[test]
fn worklist_filters_by_domain() {
    let corpus = Corpus::parse_str(SAMPLE_ARRAY).unwrap();
    let domains = vec!["numbers".to_string()];
    let worklist = Worklist::from_corpus_domains(&corpus, &domains);
    assert_eq!(worklist.items.len(), 2);

    let empty: Vec<String> = vec![];
    let all = Worklist::from_corpus_domains(&corpus, &empty);
    assert_eq!(all.items.len(), 2);
}

#[test]
fn worklist_item_carries_expected_truth_and_source() {
    let corpus = Corpus::parse_str(SAMPLE_ARRAY).unwrap();
    let item = WorklistItem::from_entry(&corpus.entries[0]);
    assert_eq!(item.corpus_id, "a-1");
    assert_eq!(
        item.informal_statement,
        corpus.entries[0].informal_statement
    );
    assert_eq!(item.source_citation, corpus.entries[0].source_citation);
    assert_eq!(item.expected_truth, ExpectedTruth::True);
}

#[test]
fn loads_real_starter_corpus_and_emits_worklist() {
    let manifest = env!("CARGO_MANIFEST_DIR");
    let path = std::path::Path::new(manifest)
        .join("..")
        .join("..")
        .join("data")
        .join("corpus")
        .join("starter.json");
    assert!(path.exists(), "starter corpus missing at {:?}", path);

    let corpus = Corpus::from_path(&path).expect("load starter corpus");
    corpus.validate().expect("starter corpus must validate");

    assert!(
        corpus.entries.len() >= 10,
        "expected a non-trivial starter corpus, got {}",
        corpus.entries.len()
    );

    // Ensure the corpus is genuinely domain-agnostic (more than one domain).
    let domains: std::collections::HashSet<_> =
        corpus.entries.iter().map(|e| e.domain.clone()).collect();
    assert!(
        domains.len() >= 3,
        "starter corpus should span multiple domains, got {:?}",
        domains
    );

    let worklist = corpus.to_worklist();
    assert_eq!(worklist.items.len(), corpus.entries.len());
    assert_eq!(worklist.truth_counts().0, corpus.entries.len());
}

#[test]
fn loads_phase6_domain_expansion() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("data")
        .join("corpus")
        .join("domains.json");
    let corpus = Corpus::from_path(&path).expect("load domain expansion corpus");
    corpus
        .validate()
        .expect("domain expansion corpus must validate");

    let domains: std::collections::HashSet<_> =
        corpus.entries.iter().map(|e| e.domain.as_str()).collect();
    for expected in ["logic", "sets", "combinatorics", "inequalities"] {
        assert!(domains.contains(expected), "missing domain {expected}");
    }
    assert!(corpus.entries.iter().all(|e| e.formal_target.is_some()));
    assert!(corpus
        .entries
        .iter()
        .all(|e| e.expected_truth == tpt_syntaxis_corpus::ExpectedTruth::True));
}
