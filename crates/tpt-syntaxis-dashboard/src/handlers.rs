use axum::extract::{Path, Query, State};
use axum::http::StatusCode;
use axum::response::{Html, IntoResponse, Redirect};
use axum::Form;
use serde::{Deserialize, Serialize};
use std::path::Path as StdPath;
use std::sync::Arc;
use tpt_syntaxis_core::{BackendMode, Config};
use tpt_syntaxis_extract::sorry_scanner::scan_sorries;

use crate::data_store::DataStore;
use crate::search_controller::SearchController;
use crate::security::ApiKeyStore;
use crate::templates;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Theorem {
    pub id: String,
    pub name: String,
    pub statement: String,
    pub proof: String,
    pub significance: String,
    pub status: String,
    pub created_at: u64,
}

pub type AppState = Arc<(DataStore, ApiKeyStore, SearchController, Config)>;

fn find_theorem(store: &DataStore, id: &str) -> Option<Theorem> {
    store.find_theorem(id)
}

/// Rejected discoveries stay in `discoveries.jsonl` (so the detail page and
/// stats can still reference them) but should never show up in a listing —
/// "reject" is meant to dismiss it, not just badge it.
fn visible_theorems(store: &DataStore) -> Vec<Theorem> {
    store
        .load_theorems()
        .into_iter()
        .filter(|t| t.status != "rejected")
        .collect()
}

// ── Pages ──

#[derive(Deserialize)]
pub struct IndexQuery {
    goal: Option<String>,
}

pub async fn index(
    State(state): State<AppState>,
    Query(query): Query<IndexQuery>,
) -> impl IntoResponse {
    let (store, api_key, _, _) = &*state;
    let stats = compute_stats(&store.load_theorems());
    let theorems = visible_theorems(store);
    let progress = store.get_progress();
    let key_masked = api_key.masked_key();
    let key_configured = api_key.is_configured();
    Html(templates::index_page(
        &theorems,
        &stats,
        &progress,
        &key_masked,
        key_configured,
        query.goal.as_deref(),
    ))
}

pub async fn theorems(State(state): State<AppState>) -> impl IntoResponse {
    let theorems = visible_theorems(&state.0);
    Html(templates::theorems_page(&theorems))
}

pub async fn theorem_detail(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<impl IntoResponse, StatusCode> {
    let theorem = find_theorem(&state.0, &id).ok_or(StatusCode::NOT_FOUND)?;
    Ok(Html(templates::theorem_detail_page(&theorem)))
}

// ── Search Control ──

#[derive(Deserialize)]
pub struct SearchForm {
    pub backend: String,
    pub goal: String,
}

pub async fn start_search(
    State(state): State<AppState>,
    Form(form): Form<SearchForm>,
) -> Result<Redirect, (StatusCode, String)> {
    if form.goal.trim().is_empty() {
        return Err((
            StatusCode::BAD_REQUEST,
            "Enter a goal to search for — there is no default.".to_string(),
        ));
    }

    let (store, _, search, base_config) = &*state;

    let mode = match form.backend.as_str() {
        "symbolic" => BackendMode::Symbolic,
        "ai" => BackendMode::Ai,
        "hybrid" => BackendMode::Hybrid,
        _ => BackendMode::Symbolic,
    };

    let mode_name = form.backend.clone();
    let mut config = base_config.clone();
    config.discovery.backend = mode;
    config.search.initial_goal = form.goal;

    let max_iter = config.search.max_branches * 100;
    let mut progress = store.get_progress();
    progress.running = true;
    progress.mode = mode_name;
    progress.iterations = 0;
    progress.max_iterations = max_iter;
    progress.states_explored = 0;
    progress.branches_pruned = 0;
    store.update_progress(progress);

    search.start(config).await;
    Ok(Redirect::to("/"))
}

pub async fn stop_search(State(state): State<AppState>) -> Redirect {
    let (store, _, search, _) = &*state;
    search.stop().await;
    let mut progress = store.get_progress();
    progress.running = false;
    store.update_progress(progress);
    Redirect::to("/")
}

/// Picks a goal from the curated library for users who don't know what to search for.
/// Weighted toward easy/medium difficulty; open problems are excluded since they aren't
/// provable and would just look like a failed search to someone unfamiliar with the domain.
/// If `category` is given, restricts the pool to that category (matched by name).
fn pick_random_goal(category: Option<&str>) -> String {
    use std::time::{SystemTime, UNIX_EPOCH};

    let mut pool: Vec<&str> = Vec::new();
    for (cat_name, goals) in crate::templates::GOAL_CATEGORIES {
        if let Some(wanted) = category {
            if *cat_name != wanted {
                continue;
            }
        }
        for &(goal, _desc, difficulty) in goals.iter() {
            let weight = match difficulty {
                "easy" => 3,
                "medium" => 2,
                "hard" => 1,
                _ => 0,
            };
            for _ in 0..weight {
                pool.push(goal);
            }
        }
    }

    // A category made entirely of "open" goals would leave the pool empty; fall
    // back to the full library rather than panicking on an empty index.
    if pool.is_empty() {
        return pick_random_goal(None);
    }

    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .subsec_nanos() as usize;
    pool[nanos % pool.len()].to_string()
}

#[derive(Deserialize)]
pub struct RandomSearchForm {
    #[serde(default)]
    pub category: Option<String>,
}

pub async fn start_random_search(
    State(state): State<AppState>,
    Form(form): Form<RandomSearchForm>,
) -> Redirect {
    let (store, _, search, base_config) = &*state;

    let mut config = base_config.clone();
    config.discovery.backend = BackendMode::Symbolic;
    config.search.initial_goal = pick_random_goal(form.category.as_deref());

    let max_iter = config.search.max_branches * 100;
    let mut progress = store.get_progress();
    progress.running = true;
    progress.mode = "symbolic".to_string();
    progress.iterations = 0;
    progress.max_iterations = max_iter;
    progress.states_explored = 0;
    progress.branches_pruned = 0;
    store.update_progress(progress);

    search.start(config).await;
    Redirect::to("/")
}

// ── Actions ──

pub async fn accept_theorem(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<Redirect, StatusCode> {
    state.0.update_theorem_status(&id, "accepted");
    Ok(Redirect::to(&format!("/theorems/{}", id)))
}

pub async fn reject_theorem(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<Redirect, StatusCode> {
    state.0.update_theorem_status(&id, "rejected");
    Ok(Redirect::to(&format!("/theorems/{}", id)))
}

pub async fn flag_for_submission(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<Redirect, StatusCode> {
    state.0.update_theorem_status(&id, "flagged");
    Ok(Redirect::to(&format!("/theorems/{}", id)))
}

// ── HTMX Fragments ──

pub async fn theorems_fragment(State(state): State<AppState>) -> impl IntoResponse {
    let theorems = visible_theorems(&state.0);
    Html(templates::theorems_fragment(&theorems))
}

pub async fn progress_fragment(State(state): State<AppState>) -> impl IntoResponse {
    let (store, api_key, _, _) = &*state;
    let progress = store.get_progress();
    Html(templates::progress_fragment(
        &progress,
        api_key.is_configured(),
    ))
}

pub async fn minimized_proof(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<Html<String>, StatusCode> {
    let theorem = find_theorem(&state.0, &id).ok_or(StatusCode::NOT_FOUND)?;
    let proof = tpt_syntaxis_minimize::TacticProof::parse(&format!(
        "{} := by\n{}",
        theorem.statement, theorem.proof
    ));
    let minimizer = tpt_syntaxis_minimize::Minimizer::new();
    let result = minimizer
        .minimize(&proof)
        .map_err(|_| StatusCode::INTERNAL_SERVER_ERROR)?;

    Ok(Html(format!(
        r#"<div style="font-size:0.85rem;color:#94a3b8;margin-bottom:0.5rem">{}→{} steps ({:.0}% compressed)</div><pre style="margin:0;white-space:pre-wrap">{}</pre>"#,
        result.original_steps,
        result.minimized_steps,
        (1.0 - result.compression_ratio) * 100.0,
        result.compressed_proof.to_lean(),
    )))
}

pub async fn mathlib_diff(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<Html<String>, StatusCode> {
    let theorem = find_theorem(&state.0, &id).ok_or(StatusCode::NOT_FOUND)?;
    Ok(Html(format!(
        r#"<div style="font-family:monospace;font-size:0.85rem">
<div style="color:#4ade80">+ theorem {} := by</div>
<div style="color:#4ade80">+   {}</div>
<div style="color:#94a3b8;margin-top:0.5rem">Not yet present in Mathlib</div>
</div>"#,
        theorem.name,
        theorem.proof.replace('\n', "\n+   "),
    )))
}

pub async fn theorem_profile(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<Html<String>, StatusCode> {
    let theorem = find_theorem(&state.0, &id).ok_or(StatusCode::NOT_FOUND)?;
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

pub async fn proof_tree(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<Html<String>, StatusCode> {
    let theorem = find_theorem(&state.0, &id).ok_or(StatusCode::NOT_FOUND)?;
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

pub async fn tactic_suggestions(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<Html<String>, StatusCode> {
    let theorem = find_theorem(&state.0, &id).ok_or(StatusCode::NOT_FOUND)?;
    let theorems = state.0.load_theorems();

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

    Ok(Html(if recs_html.is_empty() {
        "<div style='color:#94a3b8;padding:1rem'>No suggestions available — add more theorems to the index</div>".to_string()
    } else {
        format!(
            r#"<div style="font-size:0.85rem"><h3 style="color:#38bdf8;margin-bottom:0.5rem">Suggested Tactics</h3>{}</div>"#,
            recs_html
        )
    }))
}

pub async fn coverage() -> impl IntoResponse {
    let index = tpt_syntaxis_extract::MathlibIndex::new();
    let analyzer = tpt_syntaxis_coverage::CoverageAnalyzer::new(&index, vec![]);
    let report = analyzer.analyze();
    Html(templates::coverage_page(&report))
}

pub async fn stats(State(state): State<AppState>) -> impl IntoResponse {
    let theorems = state.0.load_theorems();
    let stats = compute_stats(&theorems);
    Html(templates::stats_page(&stats))
}

// ── Progress ──

pub async fn progress(State(state): State<AppState>) -> impl IntoResponse {
    let progress = state.0.get_progress();
    Json(progress)
}

struct Json<T: Serialize>(T);

impl<T: Serialize> IntoResponse for Json<T> {
    fn into_response(self) -> axum::response::Response {
        let body = serde_json::to_string(&self.0).unwrap_or_default();
        ([("content-type", "application/json")], body).into_response()
    }
}

// ── Settings ──

#[derive(Deserialize)]
pub struct ApiKeyForm {
    pub api_key: String,
}

pub async fn settings_page(State(state): State<AppState>) -> impl IntoResponse {
    let (_, api_key, _, _) = &*state;
    let key_masked = api_key.masked_key();
    let key_configured = api_key.is_configured();
    Html(templates::settings_page(&key_masked, key_configured))
}

pub async fn update_api_key(
    State(state): State<AppState>,
    Form(form): Form<ApiKeyForm>,
) -> Result<Redirect, (StatusCode, String)> {
    let (_, api_key, _, _) = &*state;
    api_key
        .set_key(&form.api_key)
        .map_err(|e| (StatusCode::BAD_REQUEST, e))?;
    Ok(Redirect::to("/settings"))
}

// ── Discover Goals Page ──

pub async fn discover_goals() -> impl IntoResponse {
    Html(templates::discover_goals_page())
}

// ── Sorry Hunt Page ──

pub async fn sorry_hunt() -> impl IntoResponse {
    // Scan the lean-src directory for sorries
    let lean_src = StdPath::new("lean-src");
    let sorries = scan_sorries(lean_src).unwrap_or_default();
    Html(templates::sorry_hunt_page(&sorries))
}

// ── Helpers ──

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

pub fn compute_stats(theorems: &[Theorem]) -> DashboardStats {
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
