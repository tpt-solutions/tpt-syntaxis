use std::path::Path;

use tpt_syntaxis_corpus::WorklistItem;
use tpt_syntaxis_forge::{
    candidate_scripts, extract_goal, forge_one, forge_worklist_resumable, goal_imports, goal_to_pi,
    load_checkpoint, save_checkpoint, Checkpoint, ForgeConfig,
};

#[test]
fn extract_goal_strips_header_and_sorry() {
    let goal = extract_goal("theorem foo (n : Nat) : n < 2 ^ n := by sorry");
    assert_eq!(goal, "(n : Nat) : n < 2 ^ n");
    assert!(!goal.contains("theorem"));
    assert!(!goal.contains("sorry"));
}

#[test]
fn goal_to_pi_converts_binder_colon_to_arrow() {
    assert_eq!(
        goal_to_pi("(n : Nat) : n < 2 ^ n"),
        "(n : Nat) -> n < 2 ^ n"
    );
    assert_eq!(
        goal_to_pi("(a b : Int) : a + b = b + a"),
        "(a b : Int) -> a + b = b + a"
    );
    // No binders: unchanged.
    assert_eq!(goal_to_pi("1 + 1 = 2"), "1 + 1 = 2");
}

#[test]
fn candidate_scripts_are_ordered_and_nonempty() {
    let scripts = candidate_scripts();
    assert!(!scripts.is_empty());
    // Atomic `decide` (prefixed with `intros`) should be attempted before combos.
    assert_eq!(scripts[0], vec!["intros".to_string(), "decide".to_string()]);
    // Every script is non-empty.
    assert!(scripts.iter().all(|s| !s.is_empty()));
}

#[test]
fn goal_imports_detect_real_and_list() {
    let real = goal_imports("(a b : Real) : a + b = b + a");
    assert!(real.contains(&"Mathlib.Data.Real.Basic"));
    let plain = goal_imports("(n : Nat) : n < 2 ^ n");
    assert!(!plain.contains(&"Mathlib.Data.Real.Basic"));
}

#[test]
fn unfaithful_formalization_is_rejected_before_kernel() {
    // An item whose formalization altered the relation must fail the
    // correspondence gate and never reach the Lean kernel (fast, no lake).
    let item = WorklistItem {
        corpus_id: "bad-1".into(),
        domain: "test".into(),
        informal_statement: "For every natural number n, n is strictly less than 2 to the power n."
            .into(),
        source_citation: "test".into(),
        expected_truth: tpt_syntaxis_corpus::ExpectedTruth::True,
        formal_target: Some("theorem bad (n : Nat) : n = 2 ^ n := by sorry".into()),
        notes: String::new(),
    };
    let rt = tokio::runtime::Runtime::new().unwrap();
    let outcome = rt.block_on(forge_one(Path::new("."), &item, &ForgeConfig::default()));
    assert!(!outcome.faithful);
    assert!(!outcome.verified);
    assert!(!outcome.correspondence_issues.is_empty());
}

// --- Phase 4: checkpointing + resumable runs ---

fn temp_checkpoint() -> std::path::PathBuf {
    let name = format!(
        "tpt_forge_ckpt_{}_{}.json",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    );
    std::env::temp_dir().join(name)
}

fn bad_item(id: &str) -> WorklistItem {
    WorklistItem {
        corpus_id: id.into(),
        domain: "test".into(),
        informal_statement: "For every natural number n, n is strictly less than 2 to the power n."
            .into(),
        source_citation: "test".into(),
        expected_truth: tpt_syntaxis_corpus::ExpectedTruth::True,
        formal_target: Some(format!("theorem {id} (n : Nat) : n = 2 ^ n := by sorry")),
        notes: String::new(),
    }
}

#[test]
fn checkpoint_round_trips() {
    let path = temp_checkpoint();
    let mut cp = Checkpoint::default();
    cp.processed.insert(
        "x".into(),
        tpt_syntaxis_forge::ItemOutcome {
            corpus_id: "x".into(),
            domain: "d".into(),
            faithful: true,
            verified: true,
            proof: Some(vec!["intros".into(), "ring".into()]),
            log: "ok".into(),
        },
    );
    cp.order.push("x".into());
    save_checkpoint(&path, &cp).unwrap();
    let loaded = load_checkpoint(&path)
        .unwrap()
        .expect("checkpoint should load");
    assert_eq!(loaded.processed.len(), 1);
    assert!(loaded.processed.get("x").unwrap().verified);
    let _ = std::fs::remove_file(&path);
}

#[test]
fn resumable_run_skips_already_processed_items() {
    // Three unfaithful items (gate fails fast, no lake call) so the test is quick.
    let items = vec![bad_item("r-1"), bad_item("r-2"), bad_item("r-3")];
    let cp = temp_checkpoint();

    // Simulate an interruption: only process the first two items.
    let rt = tokio::runtime::Runtime::new().unwrap();
    let first = rt
        .block_on(forge_worklist_resumable(
            Path::new("."),
            &items[..2],
            &ForgeConfig::default(),
            &cp,
        ))
        .unwrap();
    assert_eq!(first.len(), 2);
    let after_first = load_checkpoint(&cp).unwrap().unwrap();
    assert_eq!(after_first.processed.len(), 2);
    assert_eq!(after_first.order, vec!["r-1", "r-2"]);

    // Resume over all three: r-1 and r-2 must be reconstructed from the checkpoint
    // (skipped), and only r-3 should be newly forged.
    let resumed = rt
        .block_on(forge_worklist_resumable(
            Path::new("."),
            &items,
            &ForgeConfig::default(),
            &cp,
        ))
        .unwrap();
    assert_eq!(resumed.len(), 3);
    assert!(!resumed[0].verified && !resumed[0].faithful);
    assert!(!resumed[1].verified && !resumed[1].faithful);

    let final_cp = load_checkpoint(&cp).unwrap().unwrap();
    assert_eq!(final_cp.processed.len(), 3);
    assert_eq!(final_cp.order, vec!["r-1", "r-2", "r-3"]);

    // The two originally-processed items must be unchanged by the resume.
    assert_eq!(final_cp.processed.get("r-1").unwrap().corpus_id, "r-1");
    assert!(!final_cp.processed.get("r-1").unwrap().verified);
    let _ = std::fs::remove_file(&cp);
}

// Live, kernel-backed test. Gated behind TPT_LIVE_LEAN so `cargo test` does not
// shell out to `lake env lean` (slow, requires the Mathlib cache). Run with:
//   TPT_LIVE_LEAN=1 cargo test -p tpt-syntaxis-forge --test forge_test live
#[test]
fn live_kernel_proves_an_easy_statement() {
    if std::env::var("TPT_LIVE_LEAN").is_err() {
        eprintln!("skipping live kernel test (set TPT_LIVE_LEAN=1 to run)");
        return;
    }
    let item = WorklistItem {
        corpus_id: "int_sq_nonneg".into(),
        domain: "elementary_number_theory".into(),
        informal_statement: "For every integer a, a squared is non-negative.".into(),
        source_citation: "curated".into(),
        expected_truth: tpt_syntaxis_corpus::ExpectedTruth::True,
        formal_target: Some("theorem int_sq_nonneg (a : Int) : 0 <= a * a := by sorry".into()),
        notes: String::new(),
    };
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..");
    let rt = tokio::runtime::Runtime::new().unwrap();
    let outcome = rt.block_on(forge_one(&root, &item, &ForgeConfig::default()));
    assert!(
        outcome.verified,
        "expected kernel verification of int_sq_nonneg; log:\n{}",
        outcome.log
    );
}

#[test]
fn domain_scripts_are_tried_before_generic_candidates() {
    use tpt_syntaxis_forge::candidate_scripts_for;
    let scripts = candidate_scripts_for("sets");
    assert_eq!(
        scripts[0],
        vec![
            "intros".to_string(),
            "exact Set.inter_subset_left".to_string()
        ]
    );
    // Generic candidates still follow the domain-specific ones.
    let generic = tpt_syntaxis_forge::candidate_scripts();
    assert!(scripts.ends_with(&generic));
    // An unknown domain gets only the generic list.
    assert_eq!(candidate_scripts_for("unknown-domain"), generic);
}

#[test]
fn goal_imports_cover_phase6_domains() {
    let sums = goal_imports("(n : Nat) : (∑ i in Finset.range n, i) * 2 = n * (n - 1)");
    assert!(sums.contains(&"Mathlib.Algebra.BigOperators.Intervals"));
    let choose = goal_imports("(n : Nat) : ∑ k in Finset.range (n + 1), Nat.choose n k = 2 ^ n");
    assert!(choose.contains(&"Mathlib.Data.Nat.Choose.Sum"));
    let sets = goal_imports("{α : Type} (A B : Set α) : A ∩ B ⊆ A");
    assert!(sets.contains(&"Mathlib.Data.Set.Basic"));
    let plain = goal_imports("(a b : Nat) : a ≤ a + b");
    assert!(plain.is_empty());
}

#[test]
fn goal_to_pi_arrows_every_binder_group() {
    assert_eq!(
        goal_to_pi("{α : Type} (A B : Set α) : A ∩ B ⊆ A"),
        "{α : Type} -> (A B : Set α) -> A ∩ B ⊆ A"
    );
    assert_eq!(
        goal_to_pi("(α : Type) [Inhabited α] (xs : List α) : xs.reverse.reverse = xs"),
        "(α : Type) -> [Inhabited α] -> (xs : List α) -> xs.reverse.reverse = xs"
    );
}
