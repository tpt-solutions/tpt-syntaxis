use tpt_syntaxis_publish::{
    ArxivFormatter, BountyEntry, BountyStatus, MathlibPrCreator, MathlibPrTarget, SorryBountyBoard,
};

#[test]
fn test_pr_body_format() {
    let creator = MathlibPrCreator::new(
        "test_token",
        MathlibPrTarget::new("leanprover-community/mathlib4"),
    );
    let body = creator.format_pr_body(
        "add_zero",
        "theorem add_zero (a : Nat) : a + 0 = a",
        "simp [Nat.add_zero]",
        "Trivial",
    );

    assert!(body.contains("add_zero"));
    assert!(body.contains("TPT Syntaxis"));
    assert!(body.contains("Lean 4 kernel"));
}

#[test]
fn test_arxiv_format() {
    let formatter = ArxivFormatter::new();
    let paper = tpt_syntaxis_publish::arxiv::ArxivPaper {
        title: "Novel Theorems Discovered by TPT Syntaxis".to_string(),
        authors: vec!["TPT Syntaxis Contributors".to_string()],
        abstract_text: "We present theorems discovered automatically.".to_string(),
        categories: vec!["cs.LO".to_string(), "math.LO".to_string()],
        content: "theorem test : 1 + 1 = 2 := by norm_num".to_string(),
    };

    let latex = formatter.format(&paper);
    assert!(latex.contains("\\documentclass"));
    assert!(latex.contains("Novel Theorems"));
    assert!(latex.contains("cs.LO"));
}

#[test]
fn test_sorry_bounty_board() {
    let mut board = SorryBountyBoard::new();

    board.register_bounty(BountyEntry {
        id: "bounty-1".to_string(),
        theorem_name: "lattice_comm".to_string(),
        file_path: "Mathlib/Order/Lattice.lean".to_string(),
        statement: "theorem lattice_comm (a b : Prop) : a ⊔ b = b ⊔ a".to_string(),
        author: Some("mathlib_dev".to_string()),
        status: BountyStatus::Open,
        created_at: "2026-01-01".to_string(),
        resolved_at: None,
        proof: None,
    });

    assert_eq!(board.open_bounties().len(), 1);

    board.resolve_bounty("bounty-1", "simp [sup_comm]").unwrap();
    assert_eq!(board.open_bounties().len(), 0);

    let stats = board.stats();
    assert_eq!(stats.resolved, 1);
    assert_eq!(stats.total, 1);
}
