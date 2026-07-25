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
