use axum::extract::Path;
use axum::http::StatusCode;
use axum::response::{Html, IntoResponse};
use serde::{Deserialize, Serialize};

use crate::templates;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Theorem {
    pub id: String,
    pub name: String,
    pub statement: String,
    pub proof: String,
    pub significance: String,
    pub status: String,
    pub created_at: String,
}

// Placeholder data store - in production, this would be a database
fn mock_theorems() -> Vec<Theorem> {
    vec![
        Theorem {
            id: "1".to_string(),
            name: "add_zero".to_string(),
            statement: "theorem add_zero (a : Nat) : a + 0 = a".to_string(),
            proof: "simp [Nat.add_zero]".to_string(),
            significance: "Trivial".to_string(),
            status: "pending".to_string(),
            created_at: "2026-07-25".to_string(),
        },
        Theorem {
            id: "2".to_string(),
            name: "mul_one".to_string(),
            statement: "theorem mul_one (a : Nat) : a * 1 = a".to_string(),
            proof: "simp [Nat.mul_one]".to_string(),
            significance: "Trivial".to_string(),
            status: "pending".to_string(),
            created_at: "2026-07-25".to_string(),
        },
        Theorem {
            id: "3".to_string(),
            name: "sorry_resolved_1".to_string(),
            statement: "theorem lattice_antisymm (a b : Prop) (h1 : a → b) (h2 : b → a) : a ↔ b".to_string(),
            proof: "constructor\n  exact h1\n  exact h2".to_string(),
            significance: "Open Problem".to_string(),
            status: "pending".to_string(),
            created_at: "2026-07-25".to_string(),
        },
    ]
}

pub async fn index() -> impl IntoResponse {
    let theorems = mock_theorems();
    let stats = crate::handlers::compute_stats(&theorems);
    Html(templates::index_page(&theorems, &stats))
}

pub async fn theorems() -> impl IntoResponse {
    let theorems = mock_theorems();
    Html(templates::theorems_page(&theorems))
}

pub async fn theorem_detail(Path(id): Path<String>) -> Result<impl IntoResponse, StatusCode> {
    let theorems = mock_theorems();
    let theorem = theorems
        .iter()
        .find(|t| t.id == id)
        .ok_or(StatusCode::NOT_FOUND)?;
    Ok(Html(templates::theorem_detail_page(theorem)))
}

pub async fn accept_theorem(Path(id): Path<String>) -> Result<impl IntoResponse, StatusCode> {
    // In production, this would update the database
    tracing::info!("Accepted theorem {}", id);
    Ok::<_, StatusCode>((
        StatusCode::SEE_OTHER,
        [("HX-Redirect", format!("/theorems/{}", id))],
    ))
}

pub async fn reject_theorem(Path(id): Path<String>) -> Result<impl IntoResponse, StatusCode> {
    tracing::info!("Rejected theorem {}", id);
    Ok::<_, StatusCode>((
        StatusCode::SEE_OTHER,
        [("HX-Redirect", format!("/theorems/{}", id))],
    ))
}

pub async fn flag_for_submission(Path(id): Path<String>) -> Result<impl IntoResponse, StatusCode> {
    tracing::info!("Flagged theorem {} for submission", id);
    Ok::<_, StatusCode>((
        StatusCode::SEE_OTHER,
        [("HX-Redirect", format!("/theorems/{}", id))],
    ))
}

pub async fn stats() -> impl IntoResponse {
    let theorems = mock_theorems();
    let stats = compute_stats(&theorems);
    Html(templates::stats_page(&stats))
}

pub async fn minimized_proof(Path(id): Path<String>) -> Result<Html<String>, StatusCode> {
    let theorems = mock_theorems();
    let theorem = theorems
        .iter()
        .find(|t| t.id == id)
        .ok_or(StatusCode::NOT_FOUND)?;

    // Run minimizer on the proof
    let proof = tpt_syntaxis_minimize::TacticProof::parse(&format!(
        "{} := by\n{}",
        theorem.statement, theorem.proof
    ));
    let minimizer = tpt_syntaxis_minimize::Minimizer::new();
    let result = minimizer.minimize(&proof).map_err(|_| StatusCode::INTERNAL_SERVER_ERROR)?;

    Ok(Html(format!(
        "<div style=\"font-size:0.85rem;color:#94a3b8;margin-bottom:0.5rem\">{}/{} steps ({:.0}% compressed)</div><pre style=\"margin:0;white-space:pre-wrap\">{}</pre>",
        result.minimized_steps,
        result.original_steps,
        (1.0 - result.compression_ratio) * 100.0,
        result.compressed_proof.to_lean(),
    )))
}

pub async fn mathlib_diff(Path(id): Path<String>) -> Result<Html<String>, StatusCode> {
    let theorems = mock_theorems();
    let theorem = theorems
        .iter()
        .find(|t| t.id == id)
        .ok_or(StatusCode::NOT_FOUND)?;

    // Show diff: what would be added/changed
    let diff_html = format!(
        r#"<div style="font-family:monospace;font-size:0.85rem">
<div style="color:#4ade80">+ theorem {} := by</div>
<div style="color:#4ade80">+   {}</div>
<div style="color:#94a3b8;margin-top:0.5rem">Not yet present in Mathlib</div>
</div>"#,
        theorem.name,
        theorem.proof.replace('\n', "\n+   "),
    );

    Ok(Html(diff_html))
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DashboardStats {
    pub total: usize,
    pub pending: usize,
    pub accepted: usize,
    pub rejected: usize,
    pub flagged: usize,
    pub trivial: usize,
    pub novel: usize,
    pub open_problem: usize,
}

fn compute_stats(theorems: &[Theorem]) -> DashboardStats {
    DashboardStats {
        total: theorems.len(),
        pending: theorems.iter().filter(|t| t.status == "pending").count(),
        accepted: theorems.iter().filter(|t| t.status == "accepted").count(),
        rejected: theorems.iter().filter(|t| t.status == "rejected").count(),
        flagged: theorems.iter().filter(|t| t.status == "flagged").count(),
        trivial: theorems
            .iter()
            .filter(|t| t.significance == "Trivial")
            .count(),
        novel: theorems
            .iter()
            .filter(|t| t.significance.contains("Novel"))
            .count(),
        open_problem: theorems
            .iter()
            .filter(|t| t.significance == "Open Problem")
            .count(),
    }
}

pub async fn theorem_profile(Path(id): Path<String>) -> Result<Html<String>, StatusCode> {
    let theorems = mock_theorems();
    let theorem = theorems
        .iter()
        .find(|t| t.id == id)
        .ok_or(StatusCode::NOT_FOUND)?;

    let proof = tpt_syntaxis_minimize::TacticProof::parse(&format!(
        "{} := by\n{}",
        theorem.statement, theorem.proof
    ));
    let profiler = tpt_syntaxis_profile::Profiler::from_proof(&proof);
    let profile = profiler.build_profile();

    let steps_html: String = profile
        .steps
        .iter()
        .map(|s| {
            format!(
                r#"<tr>
<td style="padding:0.5rem;border-bottom:1px solid #334155">{}</td>
<td style="padding:0.5rem;border-bottom:1px solid #334155;text-align:right">{:.1}ms</td>
<td style="padding:0.5rem;border-bottom:1px solid #334155;text-align:center">{}</td>
<td style="padding:0.5rem;border-bottom:1px solid #334155;text-align:center">{}</td>
</tr>"#,
                s.tactic, s.execution_time_ms, s.goals_before, s.goals_after
            )
        })
        .collect();

    Ok(Html(format!(
        r#"<div style="font-family:monospace;font-size:0.85rem">
<div style="margin-bottom:1rem;color:#94a3b8">Total: {:.1}ms | Steps: {} | Success: {:.0}%</div>
<table style="width:100%;border-collapse:collapse">
<tr style="border-bottom:2px solid #475569">
<th style="padding:0.5rem;text-align:left">Tactic</th>
<th style="padding:0.5rem;text-align:right">Time</th>
<th style="padding:0.5rem;text-align:center">Goals Before</th>
<th style="padding:0.5rem;text-align:center">Goals After</th>
</tr>
{}
</table>
</div>"#,
        profile.total_time_ms,
        profile.steps.len(),
        profile.success_rate() * 100.0,
        steps_html
    )))
}

pub async fn proof_tree(Path(id): Path<String>) -> Result<Html<String>, StatusCode> {
    let theorems = mock_theorems();
    let theorem = theorems
        .iter()
        .find(|t| t.id == id)
        .ok_or(StatusCode::NOT_FOUND)?;

    let proof = tpt_syntaxis_minimize::TacticProof::parse(&format!(
        "{} := by\n{}",
        theorem.statement, theorem.proof
    ));
    let tree = tpt_syntaxis_viz::ProofTree::from_tactic_proof(&proof);
    let ascii = tree.to_ascii();

    Ok(Html(format!(
        r#"<pre style="font-family:monospace;font-size:0.85rem;color:#e2e8f0;white-space:pre-wrap">{}</pre>"#,
        ascii.replace('<', "&lt;").replace('>', "&gt;")
    )))
}

pub async fn tactic_suggestions(Path(id): Path<String>) -> Result<Html<String>, StatusCode> {
    let theorems = mock_theorems();
    let theorem = theorems
        .iter()
        .find(|t| t.id == id)
        .ok_or(StatusCode::NOT_FOUND)?;

    let mut index = tpt_syntaxis_extract::MathlibIndex::new();
    for t in &theorems {
        index.add_entry(tpt_syntaxis_extract::IndexEntry {
            name: t.name.clone(),
            file: format!("Mathlib/{}.lean", t.name.replace('.', "/")),
            line: 0,
            statement: t.statement.clone(),
            imports: vec![],
            tags: vec![],
        });
    }
    index.build_vector_index();

    let recommender = tpt_syntaxis_suggest::Recommender::new(&index);
    let ctx = tpt_syntaxis_suggest::RecommendationContext {
        goal_target: theorem.statement.clone(),
        hypothesis: vec![],
        current_proof: vec![],
    };
    let recs = recommender.recommend(&ctx, 5);

    let recs_html: String = recs
        .iter()
        .map(|r| {
            format!(
                r#"<div style="padding:0.75rem;border-bottom:1px solid #334155">
<span style="color:#38bdf8;font-weight:bold">{}</span>
<span style="color:#94a3b8;margin-left:0.5rem">({:.0}% confidence)</span>
<div style="color:#64748b;font-size:0.85rem;margin-top:0.25rem">{}</div>
</div>"#,
                r.tactic,
                r.confidence * 100.0,
                r.reason
            )
        })
        .collect();

    Ok(Html(format!(
        r#"<div style="font-size:0.85rem">
<h3 style="color:#38bdf8;margin-bottom:0.5rem">Suggested Tactics</h3>
{}
</div>"#,
        if recs_html.is_empty() {
            "<div style='color:#94a3b8'>No suggestions available</div>".to_string()
        } else {
            recs_html
        }
    )))
}

pub async fn coverage() -> impl IntoResponse {
    let index = tpt_syntaxis_extract::MathlibIndex::new();
    let analyzer = tpt_syntaxis_coverage::CoverageAnalyzer::new(&index, vec![]);
    let report = analyzer.analyze();

    Html(format!(
        r#"<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Coverage - TPT Syntaxis</title>
    <style>
        * {{ margin: 0; padding: 0; box-sizing: border-box; }}
        body {{ font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif; background: #0f172a; color: #e2e8f0; }}
        .container {{ max-width: 800px; margin: 0 auto; padding: 2rem; }}
        h1 {{ color: #38bdf8; margin-bottom: 1rem; }}
        .card {{ background: #1e293b; padding: 1.5rem; border-radius: 8px; margin-bottom: 1rem; }}
        .stat-row {{ display: flex; justify-content: space-between; padding: 0.5rem 0; border-bottom: 1px solid #334155; }}
        a {{ color: #38bdf8; text-decoration: none; }}
    </style>
</head>
<body>
    <div class="container">
        <a href="/">&larr; Back to Dashboard</a>
        <h1>Mathlib Coverage</h1>
        <div class="card">
            <div class="stat-row"><span>Total Theorems</span><span>{}</span></div>
            <div class="stat-row"><span>Proven</span><span>{}</span></div>
            <div class="stat-row"><span>Sorry Count</span><span>{}</span></div>
            <div class="stat-row"><span>Coverage</span><span>{:.1}%</span></div>
        </div>
        <p style="color:#94a3b8;margin-top:1rem">Coverage data will be populated when Mathlib is scanned.</p>
    </div>
</body>
</html>"#,
        report.total_theorems,
        report.proven_theorems,
        report.sorry_count,
        report.overall_coverage_pct
    ))
}
