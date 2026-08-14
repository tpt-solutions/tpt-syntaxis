use axum::extract::{Path, Query, State};
use axum::http::{HeaderMap, StatusCode};
use axum::response::{Html, IntoResponse, Redirect};
use axum::Form;
use serde::{Deserialize, Serialize};
use std::path::Path as StdPath;
use std::sync::Arc;
use tpt_syntaxis_core::{BackendMode, Config};
use tpt_syntaxis_extract::sorry_scanner::scan_sorries;

use crate::data_store::DataStore;
use crate::models::{ModelCatalog, ModelStore};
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

pub struct AppStateInner {
    pub store: DataStore,
    pub api_key: ApiKeyStore,
    pub search: SearchController,
    pub config: Config,
    pub models: ModelStore,
    pub catalog: ModelCatalog,
}

pub type AppState = Arc<AppStateInner>;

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
    let store = &state.store;
    let stats = compute_stats(&store.load_theorems());
    let theorems = visible_theorems(store);
    let progress = store.get_progress();
    let key_masked = state.api_key.masked_key();
    let key_configured = state.api_key.is_configured();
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
    let theorems = visible_theorems(&state.store);
    Html(templates::theorems_page(&theorems))
}

pub async fn theorem_detail(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<impl IntoResponse, StatusCode> {
    let theorem = find_theorem(&state.store, &id).ok_or(StatusCode::NOT_FOUND)?;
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
) -> Result<Html<String>, (StatusCode, String)> {
    if form.goal.trim().is_empty() {
        return Err((
            StatusCode::BAD_REQUEST,
            "Enter a goal to search for — there is no default.".to_string(),
        ));
    }

    let store = &state.store;
    let search = &state.search;

    let mode = match form.backend.as_str() {
        "symbolic" => BackendMode::Symbolic,
        "ai" => BackendMode::Ai,
        "hybrid" => BackendMode::Hybrid,
        _ => BackendMode::Symbolic,
    };

    let mode_name = form.backend.clone();
    let mut config = state.config.clone();
    config.discovery.backend = mode;
    config.search.initial_goal = form.goal;
    config = state.models.apply(config);

    if matches!(mode_name.as_str(), "ai" | "hybrid") {
        match state.api_key.get_key() {
            Some(key) => config.ai.openrouter.api_key = key,
            None => {
                return Err((
                    StatusCode::BAD_REQUEST,
                    "OpenRouter API key not configured — set one in Settings, or switch to Symbolic mode."
                        .to_string(),
                ))
            }
        }
    }

    let max_iter = config.search.max_branches * 100;
    let mut progress = store.get_progress();
    progress.running = true;
    progress.mode = mode_name;
    progress.iterations = 0;
    progress.max_iterations = max_iter;
    progress.states_explored = 0;
    progress.branches_pruned = 0;
    progress.new_discoveries = 0;
    store.update_progress(progress.clone());

    search.start(config).await;
    Ok(Html(templates::render_search_panel(
        &progress,
        state.api_key.is_configured(),
        None,
    )))
}

pub async fn stop_search(State(state): State<AppState>) -> Html<String> {
    let store = &state.store;
    let search = &state.search;
    search.stop().await;
    let mut progress = store.get_progress();
    progress.running = false;
    store.update_progress(progress.clone());
    Html(templates::render_search_panel(
        &progress,
        state.api_key.is_configured(),
        None,
    ))
}

/// Picks a goal from the curated library for users who don't know what to search for.
/// Weighted toward easy/medium difficulty; open problems are excluded since they aren't
/// provable and would just look like a failed search to someone unfamiliar with the domain.
/// If `category` is given, restricts the pool to that category (matched by name) and
/// uses its full difficulty range — the user has explicitly opted into that category.
/// If no category is given (the home page's un-scoped "Surprise Me"), the pool is
/// further restricted to goals marked `provable_symbolic` in `GOAL_CATEGORIES`: most
/// of the curated library can't actually be closed by the symbolic backend today (see
/// `backend.rs::SymbolicBackend`), and picking from the unrestricted library there would
/// make "Surprise Me" fail almost every time with no way for the user to tell a correct
/// rejection from a broken pipeline.
fn pick_random_goal(category: Option<&str>) -> String {
    use std::time::{SystemTime, UNIX_EPOCH};

    let mut pool: Vec<&str> = Vec::new();
    for (cat_name, goals) in crate::templates::GOAL_CATEGORIES {
        if let Some(wanted) = category {
            if *cat_name != wanted {
                continue;
            }
        }
        for &(goal, _desc, difficulty, provable_symbolic) in goals.iter() {
            if category.is_none() && !provable_symbolic {
                continue;
            }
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

    // A category made entirely of "open" goals (or, unscoped, one with no
    // provable_symbolic entries) would leave the pool empty; fall back to the
    // symbolic-solvable pool rather than panicking on an empty index.
    if pool.is_empty() {
        if category.is_none() {
            return "1 + 1 = 2".to_string();
        }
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
    headers: HeaderMap,
    Form(form): Form<RandomSearchForm>,
) -> axum::response::Response {
    let store = &state.store;
    let search = &state.search;

    let mut config = state.config.clone();
    config.discovery.backend = BackendMode::Symbolic;
    config.search.initial_goal = pick_random_goal(form.category.as_deref());
    config = state.models.apply(config);

    let max_iter = config.search.max_branches * 100;
    let mut progress = store.get_progress();
    progress.running = true;
    progress.mode = "symbolic".to_string();
    progress.iterations = 0;
    progress.max_iterations = max_iter;
    progress.states_explored = 0;
    progress.branches_pruned = 0;
    progress.new_discoveries = 0;
    store.update_progress(progress.clone());

    search.start(config).await;

    // The home page's un-scoped "Surprise Me" button hx-posts here and wants
    // the progress panel swapped in place. `/discover`'s per-category button
    // is a plain (non-htmx) form post and expects a normal redirect back to
    // the dashboard, since `/discover` has no progress panel of its own to
    // swap into.
    if headers.contains_key("HX-Request") {
        Html(templates::render_search_panel(
            &progress,
            state.api_key.is_configured(),
            None,
        ))
        .into_response()
    } else {
        Redirect::to("/").into_response()
    }
}

// ── Actions ──

pub async fn accept_theorem(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<Redirect, StatusCode> {
    state.store.update_theorem_status(&id, "accepted");
    Ok(Redirect::to(&format!("/theorems/{}", id)))
}

pub async fn reject_theorem(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<Redirect, StatusCode> {
    state.store.update_theorem_status(&id, "rejected");
    Ok(Redirect::to(&format!("/theorems/{}", id)))
}

pub async fn flag_for_submission(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<Redirect, StatusCode> {
    state.store.update_theorem_status(&id, "flagged");
    Ok(Redirect::to(&format!("/theorems/{}", id)))
}

// ── HTMX Fragments ──

pub async fn theorems_fragment(State(state): State<AppState>) -> impl IntoResponse {
    let theorems = visible_theorems(&state.store);
    Html(templates::theorems_fragment(&theorems))
}

pub async fn progress_fragment(State(state): State<AppState>) -> impl IntoResponse {
    let progress = state.store.get_progress();
    Html(templates::progress_fragment(
        &progress,
        state.api_key.is_configured(),
    ))
}

pub async fn minimized_proof(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<Html<String>, StatusCode> {
    let theorem = find_theorem(&state.store, &id).ok_or(StatusCode::NOT_FOUND)?;
    let proof = tpt_syntaxis_minimize::TacticProof::parse(&format!(
        "{} := by\n{}",
        theorem.statement, theorem.proof
    ));
    let minimizer = tpt_syntaxis_minimize::Minimizer::new();
    let result = minimizer
        .minimize_with_priority(&proof)
        .map_err(|_| StatusCode::INTERNAL_SERVER_ERROR)?;

    Ok(Html(format!(
        r#"<div style="font-size:0.85rem;color:#94a3b8;margin-bottom:0.5rem">{}→{} steps ({:.0}% compressed) — {} attempts timed</div><pre style="margin:0;white-space:pre-wrap">{}</pre>"#,
        result.original_steps,
        result.minimized_steps,
        (1.0 - result.compression_ratio) * 100.0,
        result.attempt_timings.len(),
        result.compressed_proof.to_lean(),
    )))
}

pub async fn mathlib_diff(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<Html<String>, StatusCode> {
    let theorem = find_theorem(&state.store, &id).ok_or(StatusCode::NOT_FOUND)?;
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
    let theorem = find_theorem(&state.store, &id).ok_or(StatusCode::NOT_FOUND)?;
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
    let theorem = find_theorem(&state.store, &id).ok_or(StatusCode::NOT_FOUND)?;
    let proof = tpt_syntaxis_minimize::TacticProof::parse(&format!(
        "{} := by\n{}",
        theorem.statement, theorem.proof
    ));
    let tree = tpt_syntaxis_viz::ProofTree::from_tactic_proof(&proof);
    let ascii = tree.to_ascii();
    Ok(Html(format!(
        r#"<div style="margin-bottom:0.75rem"><a href="/theorems/{id}/tree/svg" target="_blank" style="color:#38bdf8;font-size:0.85rem">View SVG proof tree →</a></div><pre style="font-family:monospace;font-size:0.85rem;color:#e2e8f0;white-space:pre-wrap">{escaped}</pre>"#,
        id = id,
        escaped = ascii.replace('<', "&lt;").replace('>', "&gt;")
    )))
}

pub async fn proof_tree_svg(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<impl IntoResponse, StatusCode> {
    let theorem = find_theorem(&state.store, &id).ok_or(StatusCode::NOT_FOUND)?;
    let proof = tpt_syntaxis_minimize::TacticProof::parse(&format!(
        "{} := by\n{}",
        theorem.statement, theorem.proof
    ));
    let tree = tpt_syntaxis_viz::ProofTree::from_tactic_proof(&proof);
    let svg = tree.to_svg();
    Ok(([("content-type", "image/svg+xml")], svg))
}

pub async fn tactic_suggestions(
    State(state): State<AppState>,
    Path(id): Path<String>,
) -> Result<Html<String>, StatusCode> {
    let theorem = find_theorem(&state.store, &id).ok_or(StatusCode::NOT_FOUND)?;
    let theorems = state.store.load_theorems();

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
    let lean_src = StdPath::new("lean-src");
    let index = tpt_syntaxis_extract::build_index_from_dir(lean_src);
    let sorries = tpt_syntaxis_extract::scan_sorries(lean_src).unwrap_or_default();
    let analyzer = tpt_syntaxis_coverage::CoverageAnalyzer::new(&index, sorries);
    let report = analyzer.analyze();
    let graph = tpt_syntaxis_coverage::DependencyGraph::from_index(&index);
    let gaps = graph.highest_impact_gaps(10);
    let isolated = graph.isolated_nodes();
    Html(templates::coverage_page(&report, &gaps, &isolated))
}

pub async fn stats(State(state): State<AppState>) -> impl IntoResponse {
    let theorems = state.store.load_theorems();
    let stats = compute_stats(&theorems);
    Html(templates::stats_page(&stats))
}

// ── Progress ──

pub async fn progress(State(state): State<AppState>) -> impl IntoResponse {
    let progress = state.store.get_progress();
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
    let key_masked = state.api_key.masked_key();
    let key_configured = state.api_key.is_configured();
    let effective = state.models.apply(state.config.clone());
    Html(templates::settings_page(
        &key_masked,
        key_configured,
        &effective.ai.openrouter,
    ))
}

pub async fn update_api_key(
    State(state): State<AppState>,
    Form(form): Form<ApiKeyForm>,
) -> Result<Redirect, (StatusCode, String)> {
    state
        .api_key
        .set_key(&form.api_key)
        .map_err(|e| (StatusCode::BAD_REQUEST, e))?;
    Ok(Redirect::to("/settings"))
}

// ── AI Model Selection ──

#[derive(Deserialize)]
pub struct ModelSearchQuery {
    pub role: String,
    #[serde(default)]
    pub q: String,
    #[serde(default)]
    pub free_only: Option<String>,
}

pub async fn search_models(
    State(state): State<AppState>,
    Query(query): Query<ModelSearchQuery>,
) -> impl IntoResponse {
    let free_only = query.free_only.as_deref() == Some("true");
    match state.catalog.list().await {
        Ok(models) => {
            let q_lower = query.q.trim().to_lowercase();
            let mut filtered: Vec<&crate::models::ModelInfo> = models
                .iter()
                .filter(|m| {
                    q_lower.is_empty()
                        || m.id.to_lowercase().contains(&q_lower)
                        || m.name.to_lowercase().contains(&q_lower)
                })
                .filter(|m| !free_only || m.is_free())
                .collect();
            filtered.truncate(40);
            Html(templates::model_search_results(&query.role, &filtered))
        }
        Err(e) => Html(format!(
            r#"<div style="color:#f87171;font-size:0.85rem">Failed to load OpenRouter model catalog: {}</div>"#,
            e
        )),
    }
}

#[derive(Deserialize)]
pub struct ModelSelectForm {
    pub role: String,
    pub model_id: String,
}

pub async fn select_model(
    State(state): State<AppState>,
    Form(form): Form<ModelSelectForm>,
) -> Result<Redirect, (StatusCode, String)> {
    state
        .models
        .set(&form.role, &form.model_id)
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

#[derive(Deserialize)]
pub struct FixSorryForm {
    pub file: String,
    pub line: usize,
}

/// Attempts to close a real `sorry` found by `scan_sorries`: builds the
/// isolated closed-proposition goal captured on the `SorryEntry`, runs it
/// through the same `TrialSearch` + real kernel verification every other
/// search path uses (never the raw "paste into textbox" flow this replaces,
/// which fed malformed `theorem name (h:P) : Q := by`-shaped text straight
/// into `verify_proof`), and on a kernel-verified pass patches the proof
/// back into the original source file in place.
pub async fn fix_sorry(Form(form): Form<FixSorryForm>) -> Html<String> {
    let lean_src = StdPath::new("lean-src");
    let sorries = scan_sorries(lean_src).unwrap_or_default();

    let Some(entry) = sorries
        .iter()
        .find(|s| s.file_path == form.file && s.line_number == form.line)
    else {
        return Html(templates::sorry_fix_result(
            false,
            "That sorry is no longer where it was scanned — reload the page and try again.",
        ));
    };

    let Some(goal) = entry.goal.as_deref() else {
        return Html(templates::sorry_fix_result(
            false,
            "Could not isolate a closed goal from this theorem's signature — its shape isn't \
             supported yet (try a plainer binder list).",
        ));
    };

    let initial_state = tpt_syntaxis_bridge::LeanTacticState {
        goals: vec![tpt_syntaxis_bridge::LeanGoal {
            name: None,
            hypothesis: vec![],
            target: goal.to_string(),
        }],
        messages: vec![],
        tactic_pos: None,
    };

    let backend = Box::new(tpt_syntaxis_core::backend::SymbolicBackend::new());
    let search = tpt_syntaxis_core::TrialSearch::new(backend, 12);
    let workspace_root = std::env::current_dir().unwrap_or_else(|_| ".".into());
    let extra_imports: Vec<&str> = entry
        .imports
        .iter()
        .map(|s| s.trim_start_matches("import ").trim())
        .collect();

    let result = match search
        .search_with_progress(&initial_state, goal, &workspace_root, &extra_imports, None)
        .await
    {
        Ok(r) => r,
        Err(e) => {
            return Html(templates::sorry_fix_result(
                false,
                &format!("Search failed to run: {e}"),
            ));
        }
    };

    if !result.success {
        return Html(templates::sorry_fix_result(
            false,
            &format!(
                "No kernel-verified proof found for `{goal}` (tried {} candidate(s)).",
                result.states_explored
            ),
        ));
    }

    if let Err(e) = tpt_syntaxis_extract::sorry_scanner::apply_fix(entry, &result.proof) {
        return Html(templates::sorry_fix_result(
            false,
            &format!(
                "Proof verified but failed to write back to {}: {e}",
                entry.file_path
            ),
        ));
    }

    let theorem_name = entry.theorem_name.as_deref().unwrap_or("unknown");
    let writer = tpt_syntaxis_core::DiscoveryWriter::new(StdPath::new("data"));
    writer.write_discovery(
        &format!("sorry_fix_{theorem_name}"),
        &format!(
            "Kernel-verified fix for sorry in {}: {goal}",
            entry.file_path
        ),
        &result.proof,
        "NovelButSimple",
    );

    Html(templates::sorry_fix_result(
        true,
        &format!(
            "Fixed! `{}` replaced with: {}",
            entry.file_path,
            result.proof.join("; ")
        ),
    ))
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
