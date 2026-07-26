# tpt-syntaxis-publish

Publication pipeline for TPT Syntaxis — Mathlib PR automation, arXiv preprints, journal formatting, and the Sorry Bounty Board.

## Overview

`tpt-syntaxis-publish` automates the submission of discovered theorems to the formal mathematics community. It handles formatting, PR creation, and the Sorry Bounty workflow for tracking Mathlib `sorry` resolutions.

## Modules

### Mathlib PR Creator (`mathlib_pr.rs`)
- Creates GitHub Pull Requests via the GitHub API
- Branch creation, file commits, PR body formatting
- Standard PR template: theorem statement, proof, significance, TPT Syntaxis attribution

### arXiv Formatter (`arxiv.rs`)
- Generates LaTeX preprints formatted for cs.LO / math.LO categories
- Includes theorem statement, proof, verification details, and citations

### Journal Formatter (`journal.rs`)
- Templates for JFR (Journal of Formalized Reasoning), LMCS, JAR
- Adapts formatting to each journal's requirements

### Sorry Bounty Board (`sorry_bounty.rs`)
- Registry of open sorry statements with metadata
- Status tracking: `Open` → `InProgress` → `Resolved` | `Failed`
- Auto-notification of original authors on resolution
- JSON serialization for persistence

## Quick Start

```rust
use tpt_syntaxis_publish::{MathlibPrCreator, ArxivFormatter, SorryBountyBoard};

// Create a Mathlib PR
let creator = MathlibPrCreator::new("github_token", "leanprover-community/mathlib4");
let body = creator.format_pr_body(
    "add_zero",
    "theorem add_zero (a : Nat) : a + 0 = a",
    "simp [Nat.add_zero]",
    "Trivial",
);

// Format arXiv paper
let formatter = ArxivFormatter::new();
let paper = ArxivFormatter::arxiv_paper(/* ... */);
let latex = formatter.format(&paper);

// Manage bounties
let mut board = SorryBountyBoard::load("bounties.json")?;
board.resolve_bounty("bounty-1", "simp [sup_comm]")?;
```

## License

MIT OR Apache-2.0
