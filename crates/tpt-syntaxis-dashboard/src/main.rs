mod handlers;
mod templates;

use anyhow::Result;
use axum::{routing::get, Router};
use tracing_subscriber::EnvFilter;
use tpt_syntaxis_core::Config;

#[tokio::main]
async fn main() -> Result<()> {
    tracing_subscriber::fmt()
        .with_env_filter(
            EnvFilter::try_from_default_env().unwrap_or_else(|_| EnvFilter::new("info")),
        )
        .init();

    let config = if std::path::Path::new("config.toml").exists() {
        Config::load("config.toml")?.expand_env()
    } else {
        Config::default()
    };

    let host = &config.dashboard.host;
    let port = config.dashboard.port;

    let app = Router::new()
        .route("/", get(handlers::index))
        .route("/theorems", get(handlers::theorems))
        .route("/theorems/:id", get(handlers::theorem_detail))
        .route("/theorems/:id/accept", get(handlers::accept_theorem))
        .route("/theorems/:id/reject", get(handlers::reject_theorem))
        .route("/theorems/:id/flag", get(handlers::flag_for_submission))
        .route("/theorems/:id/minimized", get(handlers::minimized_proof))
        .route("/theorems/:id/diff", get(handlers::mathlib_diff))
        .route("/theorems/:id/profile", get(handlers::theorem_profile))
        .route("/theorems/:id/tree", get(handlers::proof_tree))
        .route("/theorems/:id/suggest", get(handlers::tactic_suggestions))
        .route("/coverage", get(handlers::coverage))
        .route("/stats", get(handlers::stats));

    let addr = format!("{}:{}", host, port);
    tracing::info!("Dashboard listening on http://{}", addr);

    let listener = tokio::net::TcpListener::bind(&addr).await?;
    axum::serve(listener, app).await?;

    Ok(())
}
