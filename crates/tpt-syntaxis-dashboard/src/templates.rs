use crate::data_store::SearchProgress;
use crate::handlers::{DashboardStats, Theorem};

pub fn index_page(
    theorems: &[Theorem],
    stats: &DashboardStats,
    progress: &SearchProgress,
    _key_masked: &str,
    key_configured: bool,
) -> String {
    let progress_bar = if progress.running {
        let pct = if progress.max_iterations > 0 {
            (progress.iterations as f64 / progress.max_iterations as f64 * 100.0) as u32
        } else {
            0
        };
        format!(
            r#"<div style="background:#1e293b;border-radius:8px;padding:1rem;margin-bottom:1.5rem;border-left:4px solid #38bdf8">
<div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:0.5rem">
<div>
<span style="color:#38bdf8;font-weight:bold">Search Running</span>
<span style="color:#94a3b8;margin-left:0.5rem">{} mode</span>
</div>
<form method="post" action="/search/stop" style="display:inline">
<button type="submit" class="btn" style="background:#dc2626;color:white;padding:0.3rem 0.8rem;font-size:0.8rem">Stop</button>
</form>
</div>
<div style="background:#0f172a;border-radius:4px;height:8px;margin-bottom:0.75rem">
<div style="background:#38bdf8;height:100%;border-radius:4px;width:{}%;transition:width 0.3s"></div>
</div>
<div style="display:grid;grid-template-columns:repeat(4,1fr);gap:1rem;font-size:0.85rem">
<div><span style="color:#94a3b8">Iterations</span><br><b>{}</b>/{}</div>
<div><span style="color:#94a3b8">Explored</span><br><b>{}</b></div>
<div><span style="color:#94a3b8">Pruned</span><br><b>{}</b></div>
<div><span style="color:#94a3b8">Discoveries</span><br><b style="color:#4ade80">{}</b></div>
</div>
</div>"#,
            progress.mode,
            pct,
            progress.iterations,
            progress.max_iterations,
            progress.states_explored,
            progress.branches_pruned,
            progress.discoveries,
        )
    } else if progress.iterations > 0 {
        let result_color = if progress.discoveries > 0 { "#4ade80" } else { "#94a3b8" };
        let result_text = if progress.discoveries > 0 {
            format!("{} discoveries found", progress.discoveries)
        } else {
            "No discoveries this run".to_string()
        };
        format!(
            r#"<div style="background:#1e293b;border-radius:8px;padding:1rem;margin-bottom:1.5rem;border-left:4px solid #475569">
<div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:0.5rem">
<div>
<span style="color:#94a3b8;font-weight:bold">Search Complete</span>
<span style="color:#94a3b8;margin-left:0.5rem">{} mode</span>
</div>
<span style="color:{};font-size:0.9rem">{}</span>
</div>
<div style="display:grid;grid-template-columns:repeat(4,1fr);gap:1rem;font-size:0.85rem;margin-top:0.5rem">
<div><span style="color:#94a3b8">Iterations</span><br><b>{}</b>/{}</div>
<div><span style="color:#94a3b8">Explored</span><br><b>{}</b></div>
<div><span style="color:#94a3b8">Pruned</span><br><b>{}</b></div>
<div><span style="color:#94a3b8">Elapsed</span><br><b>{:.1}s</b></div>
</div>
</div>"#,
            progress.mode,
            result_color,
            result_text,
            progress.iterations,
            progress.max_iterations,
            progress.states_explored,
            progress.branches_pruned,
            progress.elapsed_ms as f64 / 1000.0,
        )
    } else {
        let ai_warning = if !key_configured {
            r#"<div style="color:#94a3b8;font-size:0.8rem;margin-top:0.5rem">⚠ AI/Hybrid modes require an API key. <a href="/settings">Configure →</a></div>"#
        } else {
            ""
        };
        let last_mode = progress.mode.as_str();
        let sym_selected = if last_mode == "symbolic" { "selected" } else { "" };
        let hyb_selected = if last_mode == "hybrid" || last_mode.is_empty() { "selected" } else { "" };
        let ai_selected = if last_mode == "ai" { "selected" } else { "" };
        format!(
            r#"<div style="background:#1e293b;border-radius:8px;padding:1rem;margin-bottom:1.5rem;border-left:4px solid #475569">
<div style="display:flex;justify-content:space-between;align-items:center">
<span style="color:#94a3b8">Search idle — {} discoveries found</span>
</div>
<form method="post" action="/search/start" style="display:flex;flex-wrap:wrap;align-items:end;gap:0.75rem;margin-top:0.75rem">
<div style="flex:1;min-width:300px">
<label style="color:#94a3b8;font-size:0.85rem;display:block;margin-bottom:0.25rem">Goal to prove</label>
<input type="text" name="goal" value="1 + 1 = 2" placeholder="e.g. 1 + 1 = 2, Nat.zero_add" style="width:100%;padding:0.4rem;border:1px solid #334155;border-radius:4px;background:#0f172a;color:#e2e8f0;font-family:monospace;font-size:0.85rem">
</div>
<div>
<label style="color:#94a3b8;font-size:0.85rem;display:block;margin-bottom:0.25rem">Mode</label>
<select name="backend" style="padding:0.4rem;border:1px solid #334155;border-radius:4px;background:#0f172a;color:#e2e8f0;font-size:0.85rem">
<option value="symbolic" {sym_selected}>symbolic</option>
<option value="hybrid" {hyb_selected}>hybrid</option>
<option value="ai" {ai_selected}>ai</option>
</select>
</div>
<button type="submit" class="btn" style="background:#38bdf8;color:#0f172a;padding:0.4rem 1rem;height:fit-content">Start Search</button>
</form>
{}
</div>"#,
            stats.total,
            ai_warning,
        )
    };

    let api_banner = if !key_configured {
        r#"<div style="background:#3a1e1e;border-radius:8px;padding:1rem;margin-bottom:1.5rem;border-left:4px solid #f87171">
<span style="color:#f87171;font-weight:bold">API Key Not Configured</span>
<span style="color:#94a3b8;margin-left:0.5rem">AI mode disabled. </span>
<a href="/settings" style="color:#38bdf8;margin-left:0.25rem">Configure →</a>
</div>"#
    } else {
        ""
    };

    let theorems_html: String = if theorems.is_empty() {
        r#"<div style="color:#94a3b8;padding:2rem;text-align:center">No discoveries yet. Start the search engine to begin.</div>"#.to_string()
    } else {
        theorems.iter().map(|t| theorem_card(t)).collect::<Vec<_>>().join("\n")
    };

    format!(
        r#"<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>TPT Syntaxis Dashboard</title>
    <script src="https://unpkg.com/htmx.org@1.9.10"></script>
    <style>
        * {{ margin: 0; padding: 0; box-sizing: border-box; }}
        body {{ font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif; background: #0f172a; color: #e2e8f0; line-height: 1.6; }}
        .container {{ max-width: 1200px; margin: 0 auto; padding: 2rem; }}
        header {{ display: flex; justify-content: space-between; align-items: center; padding: 1.5rem 0; border-bottom: 1px solid #334155; margin-bottom: 1.5rem; }}
        h1 {{ font-size: 1.75rem; color: #38bdf8; }}
        .stats {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(130px, 1fr)); gap: 0.75rem; margin-bottom: 1.5rem; }}
        .stat {{ background: #1e293b; padding: 1rem; border-radius: 8px; text-align: center; }}
        .stat-number {{ font-size: 1.75rem; font-weight: bold; color: #38bdf8; }}
        .stat-label {{ font-size: 0.8rem; color: #94a3b8; }}
        .theorem-list {{ display: grid; gap: 0.75rem; }}
        .theorem {{ background: #1e293b; padding: 1.25rem; border-radius: 8px; border-left: 4px solid #38bdf8; }}
        .theorem-header {{ display: flex; justify-content: space-between; align-items: center; margin-bottom: 0.5rem; }}
        .theorem-name {{ font-weight: bold; color: #38bdf8; }}
        .significance {{ padding: 0.2rem 0.6rem; border-radius: 9999px; font-size: 0.75rem; font-weight: bold; }}
        .sig-trivial {{ background: #1e3a5f; color: #38bdf8; }}
        .sig-novel {{ background: #1e3a2f; color: #4ade80; }}
        .sig-open {{ background: #3a1e1e; color: #f87171; }}
        .theorem-statement {{ font-family: monospace; color: #94a3b8; margin: 0.5rem 0; font-size: 0.9rem; }}
        .actions {{ display: flex; gap: 0.5rem; margin-top: 0.75rem; }}
        .btn {{ padding: 0.4rem 0.8rem; border: none; border-radius: 4px; cursor: pointer; font-weight: bold; font-size: 0.85rem; }}
        .btn-accept {{ background: #16a34a; color: white; }}
        .btn-reject {{ background: #dc2626; color: white; }}
        .btn-flag {{ background: #d97706; color: white; }}
        .btn:hover {{ opacity: 0.85; }}
        a {{ color: #38bdf8; text-decoration: none; }}
        a:hover {{ text-decoration: underline; }}
        nav {{ display: flex; gap: 1.5rem; align-items: center; }}
        nav a {{ color: #94a3b8; font-size: 0.9rem; }}
        nav a:hover {{ color: #38bdf8; text-decoration: none; }}
    </style>
</head>
<body>
    <div class="container">
        <header>
            <div>
                <h1>TPT Syntaxis</h1>
                <p style="color:#94a3b8;font-size:0.9rem">Mathematical Discovery Engine</p>
            </div>
            <nav>
                <a href="/">Dashboard</a>
                <a href="/coverage">Coverage</a>
                <a href="/stats">Stats</a>
                <a href="/settings">Settings</a>
            </nav>
        </header>

        {api_banner}
        {progress_bar}

        <div class="stats">
            <div class="stat">
                <div class="stat-number">{total}</div>
                <div class="stat-label">Total</div>
            </div>
            <div class="stat">
                <div class="stat-number">{pending}</div>
                <div class="stat-label">Pending</div>
            </div>
            <div class="stat">
                <div class="stat-number" style="color:#4ade80">{novel}</div>
                <div class="stat-label">Novel</div>
            </div>
            <div class="stat">
                <div class="stat-number" style="color:#f87171">{open_problem}</div>
                <div class="stat-label">Open Problems</div>
            </div>
            <div class="stat">
                <div class="stat-number">{accepted}</div>
                <div class="stat-label">Accepted</div>
            </div>
            <div class="stat">
                <div class="stat-number">{flagged}</div>
                <div class="stat-label">Flagged</div>
            </div>
        </div>

        <h2 style="margin-bottom: 0.75rem">Discoveries</h2>
        <div class="theorem-list">
            {theorems_html}
        </div>
    </div>
    <script>
        let lastRunning = {running};
        setInterval(async () => {{
            try {{
                const resp = await fetch('/api/progress');
                const p = await resp.json();
                if (p.running !== lastRunning) {{
                    location.reload();
                }}
            }} catch(e) {{}}
        }}, 1500);
    </script>
</body>
</html>"#,
        total = stats.total,
        pending = stats.pending,
        novel = stats.novel,
        open_problem = stats.open_problem,
        accepted = stats.accepted,
        flagged = stats.flagged,
        theorems_html = theorems_html,
        running = progress.running,
    )
}

fn theorem_card(t: &Theorem) -> String {
    let sig_class = match t.significance.as_str() {
        "Trivial" => "sig-trivial",
        s if s.contains("Novel") => "sig-novel",
        "Open Problem" => "sig-open",
        _ => "sig-trivial",
    };

    let status_badge = match t.status.as_str() {
        "accepted" => r#"<span style="color:#4ade80;font-size:0.8rem">✓ Accepted</span>"#,
        "rejected" => r#"<span style="color:#f87171;font-size:0.8rem">✗ Rejected</span>"#,
        "flagged" => r#"<span style="color:#d97706;font-size:0.8rem">⚑ Flagged</span>"#,
        _ => "",
    };

    format!(
        r#"<div class="theorem">
    <div class="theorem-header">
        <a href="/theorems/{id}" class="theorem-name">{name}</a>
        <div style="display:flex;align-items:center;gap:0.5rem">
            {status_badge}
            <span class="significance {sig_class}">{significance}</span>
        </div>
    </div>
    <div class="theorem-statement">{statement}</div>
    <div class="actions">
        <form method="post" action="/theorems/{id}/accept" style="display:inline">
            <button type="submit" class="btn btn-accept">Accept</button>
        </form>
        <form method="post" action="/theorems/{id}/reject" style="display:inline">
            <button type="submit" class="btn btn-reject">Reject</button>
        </form>
        <form method="post" action="/theorems/{id}/flag" style="display:inline">
            <button type="submit" class="btn btn-flag">Flag</button>
        </form>
    </div>
</div>"#,
        id = t.id,
        name = t.name,
        significance = t.significance,
        sig_class = sig_class,
        statement = t.statement,
        status_badge = status_badge,
    )
}

pub fn theorem_detail_page(t: &Theorem) -> String {
    let sig_class = match t.significance.as_str() {
        "Trivial" => "sig-trivial",
        s if s.contains("Novel") => "sig-novel",
        "Open Problem" => "sig-open",
        _ => "sig-trivial",
    };

    format!(
        r#"<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{name} — TPT Syntaxis</title>
    <script src="https://unpkg.com/htmx.org@1.9.10"></script>
    <style>
        * {{ margin: 0; padding: 0; box-sizing: border-box; }}
        body {{ font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif; background: #0f172a; color: #e2e8f0; }}
        .container {{ max-width: 800px; margin: 0 auto; padding: 2rem; }}
        h1 {{ color: #38bdf8; margin-bottom: 0.5rem; }}
        .card {{ background: #1e293b; padding: 1.5rem; border-radius: 8px; margin-bottom: 1rem; }}
        .label {{ color: #94a3b8; font-size: 0.85rem; margin-bottom: 0.25rem; }}
        .value {{ font-family: monospace; color: #e2e8f0; padding: 1rem; background: #0f172a; border-radius: 4px; overflow-x: auto; white-space: pre-wrap; }}
        .significance {{ display: inline-block; padding: 0.4rem 0.8rem; border-radius: 9999px; font-weight: bold; margin-bottom: 1rem; }}
        .sig-trivial {{ background: #1e3a5f; color: #38bdf8; }}
        .sig-novel {{ background: #1e3a2f; color: #4ade80; }}
        .sig-open {{ background: #3a1e1e; color: #f87171; }}
        .actions {{ display: flex; gap: 0.5rem; margin-top: 1rem; }}
        .btn {{ padding: 0.6rem 1.2rem; border: none; border-radius: 4px; cursor: pointer; font-weight: bold; font-size: 0.9rem; }}
        .btn-accept {{ background: #16a34a; color: white; }}
        .btn-reject {{ background: #dc2626; color: white; }}
        .btn-flag {{ background: #d97706; color: white; }}
        a {{ color: #38bdf8; text-decoration: none; }}
    </style>
</head>
<body>
    <div class="container">
        <a href="/">&larr; Back</a>
        <h1>{name}</h1>
        <span class="significance {sig_class}">{significance}</span>

        <div class="card">
            <div class="label">Statement</div>
            <div class="value">{statement}</div>
        </div>

        <div class="card">
            <div class="label">Proof</div>
            <div class="value">{proof}</div>
        </div>

        <div class="card">
            <div class="label">Minimized Proof</div>
            <div id="minimized-proof" hx-get="/theorems/{id}/minimized" hx-trigger="load" hx-swap="innerHTML">Loading...</div>
        </div>

        <div class="card">
            <div class="label">Diff Against Mathlib</div>
            <div id="mathlib-diff" hx-get="/theorems/{id}/diff" hx-trigger="load" hx-swap="innerHTML">Loading...</div>
        </div>

        <div class="card">
            <div class="label">Proof Tree</div>
            <div id="proof-tree" hx-get="/theorems/{id}/tree" hx-trigger="load" hx-swap="innerHTML">Loading...</div>
        </div>

        <div class="card">
            <div class="label">Tactic Profile</div>
            <div id="tactic-profile" hx-get="/theorems/{id}/profile" hx-trigger="load" hx-swap="innerHTML">Loading...</div>
        </div>

        <div class="card">
            <div class="label">Suggested Tactics</div>
            <div id="tactic-suggest" hx-get="/theorems/{id}/suggest" hx-trigger="load" hx-swap="innerHTML">Loading...</div>
        </div>

        <div class="actions">
            <form method="post" action="/theorems/{id}/accept" style="display:inline">
                <button type="submit" class="btn btn-accept">Accept</button>
            </form>
            <form method="post" action="/theorems/{id}/reject" style="display:inline">
                <button type="submit" class="btn btn-reject">Reject</button>
            </form>
            <form method="post" action="/theorems/{id}/flag" style="display:inline">
                <button type="submit" class="btn btn-flag">Flag for Submission</button>
            </form>
        </div>
    </div>
</body>
</html>"#,
        id = t.id,
        name = t.name,
        significance = t.significance,
        sig_class = sig_class,
        statement = t.statement,
        proof = t.proof,
    )
}

pub fn theorems_page(theorems: &[Theorem]) -> String {
    let list: String = theorems.iter().map(|t| {
        format!(r#"<div class="theorem"><a href="/theorems/{}" class="theorem-name">{}</a><div class="theorem-statement">{}</div></div>"#,
            t.id, t.name, t.statement)
    }).collect::<Vec<_>>().join("\n");

    format!(
        r#"<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><title>Theorems</title>
<style>
*{{margin:0;padding:0;box-sizing:border-box}}
body{{font-family:sans-serif;background:#0f172a;color:#e2e8f0}}
.c{{max-width:1200px;margin:0 auto;padding:2rem}}
h1{{color:#38bdf8;margin-bottom:1rem}}
.theorem{{background:#1e293b;padding:1rem;border-radius:8px;margin-bottom:0.5rem;border-left:4px solid #38bdf8}}
.theorem-name{{font-weight:bold;color:#38bdf8}}
.theorem-statement{{font-family:monospace;color:#94a3b8;font-size:0.9rem;margin-top:0.25rem}}
a{{color:#38bdf8;text-decoration:none}}
</style></head><body>
<div class="c"><a href="/">Dashboard</a><h1>All Theorems</h1>{}</div>
</body></html>"#,
        list
    )
}

pub fn settings_page(key_masked: &str, key_configured: bool) -> String {
    let status = if key_configured {
        r#"<span style="color:#4ade80">✓ Configured</span>"#
    } else {
        r#"<span style="color:#f87171">✗ Not configured</span>"#
    };

    format!(
        r#"<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><title>Settings — TPT Syntaxis</title>
<style>
*{{margin:0;padding:0;box-sizing:border-box}}
body{{font-family:sans-serif;background:#0f172a;color:#e2e8f0}}
.c{{max-width:600px;margin:0 auto;padding:2rem}}
h1{{color:#38bdf8;margin-bottom:1.5rem}}
.card{{background:#1e293b;padding:1.5rem;border-radius:8px;margin-bottom:1rem}}
label{{display:block;color:#94a3b8;margin-bottom:0.25rem;font-size:0.85rem}}
input[type=text],input[type=password]{{width:100%;padding:0.6rem;border:1px solid #334155;border-radius:4px;background:#0f172a;color:#e2e8f0;font-family:monospace;font-size:0.9rem}}
button{{margin-top:0.75rem;padding:0.6rem 1.5rem;background:#38bdf8;color:#0f172a;border:none;border-radius:4px;font-weight:bold;cursor:pointer}}
button:hover{{opacity:0.9}}
a{{color:#38bdf8;text-decoration:none}}
.secure{{font-size:0.8rem;color:#94a3b8;margin-top:0.5rem}}
</style></head><body>
<div class="c"><a href="/">&larr; Dashboard</a>
<h1>Settings</h1>

<div class="card">
<h3 style="margin-bottom:1rem">OpenRouter API Key</h3>
<p style="margin-bottom:0.75rem">Status: {}</p>
<p style="color:#94a3b8;font-size:0.85rem;margin-bottom:0.75rem">Current key: <code>{}</code></p>
<form method="post" action="/settings/api-key">
<label for="api_key">New API Key</label>
<input type="password" id="api_key" name="api_key" placeholder="sk-or-v1-..." autocomplete="off">
<button type="submit">Save Key</button>
</form>
<p class="secure">Key is stored locally in <code>data/.api_key</code> with restricted file permissions. Never committed to git.</p>
</div>

<div class="card">
<h3 style="margin-bottom:0.5rem">Environment Variable</h3>
<p style="color:#94a3b8;font-size:0.85rem">You can also set <code>OPENROUTER_API_KEY</code> as an environment variable. Env var takes priority over the file.</p>
</div>

</div></body></html>"#,
        status,
        key_masked
    )
}

pub fn coverage_page(report: &tpt_syntaxis_coverage::CoverageReport) -> String {
    format!(
        r#"<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><title>Coverage</title>
<style>
*{{margin:0;padding:0;box-sizing:border-box}}
body{{font-family:sans-serif;background:#0f172a;color:#e2e8f0}}
.c{{max-width:800px;margin:0 auto;padding:2rem}}
h1{{color:#38bdf8;margin-bottom:1rem}}
.card{{background:#1e293b;padding:1.5rem;border-radius:8px;margin-bottom:1rem}}
.row{{display:flex;justify-content:space-between;padding:0.5rem 0;border-bottom:1px solid #334155}}
a{{color:#38bdf8;text-decoration:none}}
</style></head><body>
<div class="c"><a href="/">Dashboard</a>
<h1>Coverage</h1>
<div class="card">
<div class="row"><span>Total Theorems</span><span>{}</span></div>
<div class="row"><span>Proven</span><span>{}</span></div>
<div class="row"><span>Sorry Count</span><span>{}</span></div>
<div class="row"><span>Coverage</span><span>{:.1}%</span></div>
</div>
</div></body></html>"#,
        report.total_theorems, report.proven_theorems, report.sorry_count, report.overall_coverage_pct
    )
}

pub fn stats_page(stats: &DashboardStats) -> String {
    format!(
        r#"<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><title>Stats</title>
<style>
*{{margin:0;padding:0;box-sizing:border-box}}
body{{font-family:sans-serif;background:#0f172a;color:#e2e8f0}}
.c{{max-width:600px;margin:0 auto;padding:2rem}}
h1{{color:#38bdf8;margin-bottom:1.5rem}}
.g{{display:grid;grid-template-columns:repeat(2,1fr);gap:0.75rem}}
.s{{background:#1e293b;padding:1.5rem;border-radius:8px;text-align:center}}
.n{{font-size:2.5rem;font-weight:bold;color:#38bdf8}}
.l{{color:#94a3b8;margin-top:0.25rem}}
a{{color:#38bdf8;text-decoration:none}}
</style></head><body>
<div class="c"><a href="/">&larr; Dashboard</a>
<h1>Stats</h1>
<div class="g">
<div class="s"><div class="n">{}</div><div class="l">Total</div></div>
<div class="s"><div class="n">{}</div><div class="l">Pending</div></div>
<div class="s"><div class="n">{}</div><div class="l">Accepted</div></div>
<div class="s"><div class="n">{}</div><div class="l">Rejected</div></div>
<div class="s"><div class="n">{}</div><div class="l">Flagged</div></div>
<div class="s"><div class="n">{}</div><div class="l">Trivial</div></div>
<div class="s"><div class="n" style="color:#4ade80">{}</div><div class="l">Novel</div></div>
<div class="s"><div class="n" style="color:#f87171">{}</div><div class="l">Open Problems</div></div>
</div>
</div></body></html>"#,
        stats.total, stats.pending, stats.accepted, stats.rejected,
        stats.flagged, stats.trivial, stats.novel, stats.open_problem
    )
}
