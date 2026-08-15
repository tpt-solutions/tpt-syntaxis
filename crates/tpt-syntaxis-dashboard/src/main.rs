mod data_store;
mod handlers;
mod models;
mod search_controller;
mod security;
mod templates;

use anyhow::Result;
use axum::{
    routing::{get, post},
    Router,
};
use std::sync::Arc;
use tpt_syntaxis_core::Config;
use tracing_subscriber::EnvFilter;

use crate::data_store::DataStore;
use crate::handlers::{AppState, AppStateInner};
use crate::models::{ModelCatalog, ModelStore};
use crate::search_controller::SearchController;
use crate::security::ApiKeyStore;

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

    let data_dir = std::path::Path::new("data");
    let store = DataStore::new(data_dir);
    let api_key = ApiKeyStore::new(data_dir);
    let search = SearchController::new();
    let models = ModelStore::new(data_dir);
    let catalog = ModelCatalog::new();
    let state: AppState = Arc::new(AppStateInner {
        store,
        api_key,
        search,
        config,
        models,
        catalog,
    });

    let host = &state.config.dashboard.host.clone();
    let port = state.config.dashboard.port;

    let app = Router::new()
        // Pages
        .route("/", get(handlers::index))
        .route("/theorems", get(handlers::theorems))
        .route("/theorems/:id", get(handlers::theorem_detail))
        .route("/forge", get(handlers::forge_worklist_page))
        .route("/forge/run", post(handlers::run_forge))
        .route("/submissions", get(handlers::mathlib_submissions))
        .route("/settings", get(handlers::settings_page))
        .route("/coverage", get(handlers::coverage))
        .route("/stats", get(handlers::stats))
        // Actions
        .route("/theorems/:id/accept", post(handlers::accept_theorem))
        .route("/theorems/:id/reject", post(handlers::reject_theorem))
        .route("/theorems/:id/flag", post(handlers::flag_for_submission))
        .route("/theorems/:id/mathlib", post(handlers::generate_mathlib_pr))
        .route("/settings/api-key", post(handlers::update_api_key))
        .route("/settings/models/search", get(handlers::search_models))
        .route("/settings/models/select", post(handlers::select_model))
        // Search control
        .route("/search/start", post(handlers::start_search))
        .route("/search/stop", post(handlers::stop_search))
        .route("/search/random", post(handlers::start_random_search))
        // HTMX fragments
        .route("/theorems/:id/minimized", get(handlers::minimized_proof))
        .route("/theorems/:id/diff", get(handlers::mathlib_diff))
        .route("/theorems/:id/profile", get(handlers::theorem_profile))
        .route("/theorems/:id/tree", get(handlers::proof_tree))
        .route("/theorems/:id/tree/svg", get(handlers::proof_tree_svg))
        .route("/theorems/:id/suggest", get(handlers::tactic_suggestions))
        // Live update fragments (no page reload!)
        .route("/theorems/fragment", get(handlers::theorems_fragment))
        .route("/progress/fragment", get(handlers::progress_fragment))
        // API
        .route("/api/progress", get(handlers::progress))
        .with_state(state);

    let addr = format!("{}:{}", host, port);
    tracing::info!("Dashboard listening on http://{}", addr);

    let listener = tokio::net::TcpListener::bind(&addr).await?;
    axum::serve(listener, app)
        .with_graceful_shutdown(shutdown_signal())
        .await?;

    Ok(())
}

async fn shutdown_signal() {
    let ctrl_c = async {
        tokio::signal::ctrl_c()
            .await
            .expect("failed to install Ctrl+C handler");
    };

    #[cfg(unix)]
    let terminate = async {
        tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate())
            .expect("failed to install SIGTERM handler")
            .recv()
            .await;
    };

    #[cfg(not(unix))]
    let terminate = std::future::pending::<()>();

    tokio::select! {
        _ = ctrl_c => {},
        _ = terminate => {},
    }

    tracing::info!("Shutdown signal received, closing dashboard");
}
