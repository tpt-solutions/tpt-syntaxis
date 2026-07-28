use tpt_syntaxis_minimize::TacticProof;
/// Example: Profile tactic execution times.
///
/// Usage: cargo run --example tactic_profile
use tpt_syntaxis_profile::{Profiler, ProofStatsReport};

fn main() {
    // Profile a proof
    let code = r#"theorem test : 1 + 1 = 2 := by
  have h := 1
  norm_num
  exact h
  done"#;

    let proof = TacticProof::parse(code);
    let profiler = Profiler::from_proof(&proof);

    // Simulate timing data
    let mut profiler_with_timing = Profiler::new(&proof.theorem_name);
    profiler_with_timing.record_step("have h := 1", 2.5, 2, 2, true);
    profiler_with_timing.record_step("norm_num", 15.3, 2, 1, true);
    profiler_with_timing.record_step("exact h", 0.8, 1, 0, true);

    let profile = profiler_with_timing.build_profile();

    println!("=== Proof Profile ===\n");
    println!("  Theorem: {}", profile.theorem_name);
    println!("  Total time: {:.1}ms", profile.total_time_ms);
    println!("  Steps: {}", profile.steps.len());
    println!("  Success rate: {:.0}%", profile.success_rate() * 100.0);
    println!("  Goals reduced: {}", profile.goals_reduced());

    println!("\n=== Tactic Breakdown ===\n");
    for (tactic, count) in &profile.tactic_frequency {
        println!("  {}: {} calls", tactic, count);
    }

    println!("\n=== Slowest Steps ===\n");
    for step in profile.slowest_steps(3) {
        println!("  {} — {:.1}ms", step.tactic, step.execution_time_ms);
    }

    // Aggregate stats across multiple proofs
    let profile2 = profiler.build_profile();
    let report = ProofStatsReport::from_profiles(vec![profile, profile2]);

    println!("\n=== Aggregate Stats ===\n");
    println!("  Total proofs: {}", report.total_proofs);
    println!("  Total time: {:.1}ms", report.total_time_ms);
    println!(
        "  Overall success rate: {:.0}%",
        report.overall_success_rate * 100.0
    );
    println!("  Unique tactics: {}", report.tactic_stats.len());
}
