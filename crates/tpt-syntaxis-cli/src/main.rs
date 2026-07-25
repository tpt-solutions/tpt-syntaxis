use anyhow::Result;
use clap::{Parser, Subcommand};
use tracing_subscriber::EnvFilter;

#[derive(Parser)]
#[command(name = "tpt", about = "TPT Syntaxis — AI-Optional Mathematical Discovery Engine")]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Solve a theorem goal using the symbolic backend
    Solve {
        /// The theorem statement to prove
        #[arg(short, long)]
        goal: String,

        /// Backend mode: symbolic, ai, hybrid
        #[arg(short, long, default_value = "symbolic")]
        mode: String,
    },

    /// Search a Mathlib index for theorems
    Search {
        /// Search query
        query: String,

        /// Search mode: name, semantic, hybrid
        #[arg(short, long, default_value = "hybrid")]
        mode: String,

        /// Max results
        #[arg(short, long, default_value = "10")]
        top_k: usize,
    },

    /// Minimize a proof
    Minimize {
        /// Path to a Lean file containing the proof
        #[arg(short, long)]
        file: String,
    },

    /// Audit a proof for axiom safety
    Audit {
        /// Theorem name
        name: String,

        /// Axioms used (comma-separated)
        #[arg(short, long, default_value = "")]
        axioms: String,

        /// Whether this resolves a sorry
        #[arg(long)]
        sorry_resolution: bool,
    },

    /// Check sorry bounties
    Bounties {
        /// Path to the bounty registry file
        #[arg(short, long, default_value = "bounties.json")]
        file: String,
    },

    /// Show version information
    Version,
}

#[tokio::main]
async fn main() -> Result<()> {
    tracing_subscriber::fmt()
        .with_env_filter(
            EnvFilter::try_from_default_env().unwrap_or_else(|_| EnvFilter::new("info")),
        )
        .init();

    let cli = Cli::parse();

    match cli.command {
        Commands::Solve { goal, mode } => {
            println!("Solving: {}", goal);
            println!("Mode: {}", mode);

            use tpt_syntaxis_core::backend::{backend_from_mode, DiscoveryBackend};
            use tpt_syntaxis_core::config::BackendMode;
            use tpt_syntaxis_bridge::LeanTacticState;

            let backend_mode = match mode.as_str() {
                "ai" => BackendMode::Ai,
                "hybrid" => BackendMode::Hybrid,
                _ => BackendMode::Symbolic,
            };

            let backend = backend_from_mode(&backend_mode);
            let state = LeanTacticState {
                goals: vec![tpt_syntaxis_bridge::LeanGoal {
                    name: None,
                    hypothesis: vec![],
                    target: goal,
                }],
                messages: vec![],
                tactic_pos: None,
            };

            let suggestions = backend.suggest_tactics(&state, 5).await?;
            println!("\nSuggested tactics:");
            for (i, tactic) in suggestions.iter().enumerate() {
                println!("  {}. {}", i + 1, tactic);
            }
        }

        Commands::Search { query, mode, top_k } => {
            println!("Search: '{}' (mode: {}, top_k: {})", query, mode, top_k);

            let mut index = tpt_syntaxis_extract::MathlibIndex::new();
            // In real usage, load from a file
            println!("(No index loaded — use --file to specify a Mathlib index)");
        }

        Commands::Minimize { file } => {
            println!("Minimizing proof in: {}", file);
            let content = std::fs::read_to_string(&file)?;
            let proof = tpt_syntaxis_minimize::TacticProof::parse(&content);
            let minimizer = tpt_syntaxis_minimize::Minimizer::new();
            let result = minimizer.minimize(&proof)?;

            println!("\nOriginal: {} steps", result.original_steps);
            println!("Minimized: {} steps", result.minimized_steps);
            println!(
                "Compression: {:.0}%",
                (1.0 - result.compression_ratio) * 100.0
            );
            println!("\nMinimized proof:\n{}", result.compressed_proof.to_lean());
        }

        Commands::Audit {
            name,
            axioms,
            sorry_resolution,
        } => {
            let axiom_list: Vec<String> = if axioms.is_empty() {
                vec![]
            } else {
                axioms.split(',').map(|s| s.trim().to_string()).collect()
            };

            let auditor = tpt_syntaxis_audit::Auditor::new();
            let result = auditor.audit(
                &name,
                &format!("theorem {}", name),
                "",
                &axiom_list,
                1,
                sorry_resolution,
                true,
            );

            println!("Audit: {}", name);
            println!("  Passed: {}", result.passed);
            println!("  Significance: {}", result.audit.significance);
            println!("  Axioms: {:?}", result.audit.axiom_report.axioms_used);
            if !result.issues.is_empty() {
                println!("  Issues:");
                for issue in &result.issues {
                    println!("    - {}", issue);
                }
            }
        }

        Commands::Bounties { file } => {
            println!("Sorry Bounty Board: {}", file);
            let board = if std::path::Path::new(&file).exists() {
                tpt_syntaxis_publish::SorryBountyBoard::load(&file)?
            } else {
                println!("No bounty file found. Creating new board.");
                tpt_syntaxis_publish::SorryBountyBoard::new()
            };

            let stats = board.stats();
            println!("\nStats:");
            println!("  Total: {}", stats.total);
            println!("  Open: {}", stats.open);
            println!("  In Progress: {}", stats.in_progress);
            println!("  Resolved: {}", stats.resolved);
            println!("  Failed: {}", stats.failed);

            let open = board.open_bounties();
            if !open.is_empty() {
                println!("\nOpen bounties:");
                for bounty in open {
                    println!("  - {} ({})", bounty.theorem_name, bounty.file_path);
                }
            }
        }

        Commands::Version => {
            println!("TPT Syntaxis v{}", env!("CARGO_PKG_VERSION"));
            println!("AI-Optional Mathematical Discovery Engine");
            println!("License: MIT OR Apache-2.0");
        }
    }

    Ok(())
}
