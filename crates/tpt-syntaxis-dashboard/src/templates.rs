use crate::handlers::{DashboardStats, Theorem};

pub fn index_page(theorems: &[Theorem], stats: &DashboardStats) -> String {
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
        header {{ text-align: center; padding: 2rem 0; border-bottom: 1px solid #334155; margin-bottom: 2rem; }}
        h1 {{ font-size: 2rem; color: #38bdf8; }}
        .stats {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(150px, 1fr)); gap: 1rem; margin-bottom: 2rem; }}
        .stat {{ background: #1e293b; padding: 1.5rem; border-radius: 8px; text-align: center; }}
        .stat-number {{ font-size: 2rem; font-weight: bold; color: #38bdf8; }}
        .stat-label {{ font-size: 0.875rem; color: #94a3b8; }}
        .theorem-list {{ display: grid; gap: 1rem; }}
        .theorem {{ background: #1e293b; padding: 1.5rem; border-radius: 8px; border-left: 4px solid #38bdf8; }}
        .theorem-header {{ display: flex; justify-content: space-between; align-items: center; margin-bottom: 0.5rem; }}
        .theorem-name {{ font-weight: bold; color: #38bdf8; }}
        .significance {{ padding: 0.25rem 0.75rem; border-radius: 9999px; font-size: 0.75rem; font-weight: bold; }}
        .sig-trivial {{ background: #1e3a5f; color: #38bdf8; }}
        .sig-novel {{ background: #1e3a2f; color: #4ade80; }}
        .sig-open {{ background: #3a1e1e; color: #f87171; }}
        .theorem-statement {{ font-family: monospace; color: #94a3b8; margin: 0.5rem 0; }}
        .actions {{ display: flex; gap: 0.5rem; margin-top: 1rem; }}
        .btn {{ padding: 0.5rem 1rem; border: none; border-radius: 4px; cursor: pointer; font-weight: bold; }}
        .btn-accept {{ background: #16a34a; color: white; }}
        .btn-reject {{ background: #dc2626; color: white; }}
        .btn-flag {{ background: #d97706; color: white; }}
        .btn:hover {{ opacity: 0.9; }}
        a {{ color: #38bdf8; text-decoration: none; }}
        a:hover {{ text-decoration: underline; }}
    </style>
</head>
<body>
    <div class="container">
        <header>
            <h1>TPT Syntaxis Dashboard</h1>
            <p>AI-Optional Mathematical Discovery Engine</p>
        </header>

        <div class="stats">
            <div class="stat">
                <div class="stat-number">{total}</div>
                <div class="stat-label">Total Theorems</div>
            </div>
            <div class="stat">
                <div class="stat-number">{pending}</div>
                <div class="stat-label">Pending Review</div>
            </div>
            <div class="stat">
                <div class="stat-number">{novel}</div>
                <div class="stat-label">Novel Discoveries</div>
            </div>
            <div class="stat">
                <div class="stat-number">{open_problem}</div>
                <div class="stat-label">Open Problems</div>
            </div>
        </div>

        <h2 style="margin-bottom: 1rem;">Recent Discoveries</h2>
        <div class="theorem-list">
            {theorems_html}
        </div>
    </div>
</body>
</html>"#,
        total = stats.total,
        pending = stats.pending,
        novel = stats.novel,
        open_problem = stats.open_problem,
        theorems_html = theorems
            .iter()
            .map(|t| theorem_card(t))
            .collect::<Vec<_>>()
            .join("\n"),
    )
}

fn theorem_card(t: &Theorem) -> String {
    let sig_class = match t.significance.as_str() {
        "Trivial" => "sig-trivial",
        s if s.contains("Novel") => "sig-novel",
        "Open Problem" => "sig-open",
        _ => "sig-trivial",
    };

    format!(
        r#"<div class="theorem">
    <div class="theorem-header">
        <a href="/theorems/{id}" class="theorem-name">{name}</a>
        <span class="significance {sig_class}">{significance}</span>
    </div>
    <div class="theorem-statement">{statement}</div>
    <div class="actions">
        <button class="btn btn-accept" hx-get="/theorems/{id}/accept" hx-swap="none">Accept</button>
        <button class="btn btn-reject" hx-get="/theorems/{id}/reject" hx-swap="none">Reject</button>
        <button class="btn btn-flag" hx-get="/theorems/{id}/flag" hx-swap="none">Flag for Submission</button>
    </div>
</div>"#,
        id = t.id,
        name = t.name,
        significance = t.significance,
        sig_class = sig_class,
        statement = t.statement,
    )
}

pub fn theorems_page(theorems: &[Theorem]) -> String {
    format!(
        r#"<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Theorems - TPT Syntaxis</title>
    <script src="https://unpkg.com/htmx.org@1.9.10"></script>
    <style>
        * {{ margin: 0; padding: 0; box-sizing: border-box; }}
        body {{ font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif; background: #0f172a; color: #e2e8f0; }}
        .container {{ max-width: 1200px; margin: 0 auto; padding: 2rem; }}
        h1 {{ color: #38bdf8; margin-bottom: 1rem; }}
        .theorem {{ background: #1e293b; padding: 1.5rem; border-radius: 8px; margin-bottom: 1rem; border-left: 4px solid #38bdf8; }}
        .theorem-name {{ font-weight: bold; color: #38bdf8; font-size: 1.25rem; }}
        .theorem-statement {{ font-family: monospace; color: #94a3b8; margin: 0.5rem 0; }}
        a {{ color: #38bdf8; text-decoration: none; }}
        a:hover {{ text-decoration: underline; }}
    </style>
</head>
<body>
    <div class="container">
        <h1>All Theorems</h1>
        {theorems_html}
        <p><a href="/">Back to Dashboard</a></p>
    </div>
</body>
</html>"#,
        theorems_html = theorems
            .iter()
            .map(|t| format!(
                r#"<div class="theorem"><a href="/theorems/{id}" class="theorem-name">{name}</a><div class="theorem-statement">{stmt}</div></div>"#,
                id = t.id,
                name = t.name,
                stmt = t.statement,
            ))
            .collect::<Vec<_>>()
            .join("\n"),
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
    <title>{name} - TPT Syntaxis</title>
    <script src="https://unpkg.com/htmx.org@1.9.10"></script>
    <style>
        * {{ margin: 0; padding: 0; box-sizing: border-box; }}
        body {{ font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif; background: #0f172a; color: #e2e8f0; }}
        .container {{ max-width: 800px; margin: 0 auto; padding: 2rem; }}
        h1 {{ color: #38bdf8; margin-bottom: 1rem; }}
        .card {{ background: #1e293b; padding: 2rem; border-radius: 8px; margin-bottom: 1rem; }}
        .label {{ color: #94a3b8; font-size: 0.875rem; margin-bottom: 0.25rem; }}
        .value {{ font-family: monospace; color: #e2e8f0; padding: 1rem; background: #0f172a; border-radius: 4px; overflow-x: auto; white-space: pre-wrap; }}
        .significance {{ display: inline-block; padding: 0.5rem 1rem; border-radius: 9999px; font-weight: bold; margin-bottom: 1rem; }}
        .sig-trivial {{ background: #1e3a5f; color: #38bdf8; }}
        .sig-novel {{ background: #1e3a2f; color: #4ade80; }}
        .sig-open {{ background: #3a1e1e; color: #f87171; }}
        .actions {{ display: flex; gap: 0.5rem; margin-top: 1rem; }}
        .btn {{ padding: 0.75rem 1.5rem; border: none; border-radius: 4px; cursor: pointer; font-weight: bold; font-size: 1rem; }}
        .btn-accept {{ background: #16a34a; color: white; }}
        .btn-reject {{ background: #dc2626; color: white; }}
        .btn-flag {{ background: #d97706; color: white; }}
        a {{ color: #38bdf8; text-decoration: none; }}
    </style>
</head>
<body>
    <div class="container">
        <a href="/">&larr; Back to Dashboard</a>
        <h1>{name}</h1>
        <span class="significance {sig_class}">{significance}</span>

        <div class="card">
            <div class="label">Statement</div>
            <div class="value">{statement}</div>
        </div>

        <div class="card">
            <div class="label">Proof (Original)</div>
            <div class="value">{proof}</div>
        </div>

        <div class="card">
            <div class="label">Minimized Proof</div>
            <div class="value" id="minimized-proof" hx-get="/theorems/{id}/minimized" hx-trigger="load" hx-swap="innerHTML">Loading...</div>
        </div>

        <div class="card">
            <div class="label">Diff Against Mathlib</div>
            <div class="value" id="mathlib-diff" hx-get="/theorems/{id}/diff" hx-trigger="load" hx-swap="innerHTML">Loading...</div>
        </div>

        <div class="card">
            <div class="label">Status</div>
            <div class="value">{status}</div>
        </div>

        <div class="card">
            <div class="label">Discovered</div>
            <div class="value">{created_at}</div>
        </div>

        <div class="actions">
            <button class="btn btn-accept" hx-get="/theorems/{id}/accept" hx-swap="none">Accept</button>
            <button class="btn btn-reject" hx-get="/theorems/{id}/reject" hx-swap="none">Reject</button>
            <button class="btn btn-flag" hx-get="/theorems/{id}/flag" hx-swap="none">Flag for Submission</button>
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
        status = t.status,
        created_at = t.created_at,
    )
}

pub fn stats_page(stats: &DashboardStats) -> String {
    format!(
        r#"<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Stats - TPT Syntaxis</title>
    <style>
        * {{ margin: 0; padding: 0; box-sizing: border-box; }}
        body {{ font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif; background: #0f172a; color: #e2e8f0; }}
        .container {{ max-width: 800px; margin: 0 auto; padding: 2rem; }}
        h1 {{ color: #38bdf8; margin-bottom: 2rem; }}
        .stat-grid {{ display: grid; grid-template-columns: repeat(2, 1fr); gap: 1rem; }}
        .stat {{ background: #1e293b; padding: 2rem; border-radius: 8px; text-align: center; }}
        .stat-number {{ font-size: 3rem; font-weight: bold; color: #38bdf8; }}
        .stat-label {{ color: #94a3b8; margin-top: 0.5rem; }}
        a {{ color: #38bdf8; text-decoration: none; }}
    </style>
</head>
<body>
    <div class="container">
        <a href="/">&larr; Back to Dashboard</a>
        <h1>Statistics</h1>
        <div class="stat-grid">
            <div class="stat"><div class="stat-number">{total}</div><div class="stat-label">Total</div></div>
            <div class="stat"><div class="stat-number">{pending}</div><div class="stat-label">Pending</div></div>
            <div class="stat"><div class="stat-number">{accepted}</div><div class="stat-label">Accepted</div></div>
            <div class="stat"><div class="stat-number">{rejected}</div><div class="stat-label">Rejected</div></div>
            <div class="stat"><div class="stat-number">{flagged}</div><div class="stat-label">Flagged</div></div>
            <div class="stat"><div class="stat-number">{trivial}</div><div class="stat-label">Trivial</div></div>
            <div class="stat"><div class="stat-number">{novel}</div><div class="stat-label">Novel</div></div>
            <div class="stat"><div class="stat-number">{open_problem}</div><div class="stat-label">Open Problems</div></div>
        </div>
    </div>
</body>
</html>"#,
        total = stats.total,
        pending = stats.pending,
        accepted = stats.accepted,
        rejected = stats.rejected,
        flagged = stats.flagged,
        trivial = stats.trivial,
        novel = stats.novel,
        open_problem = stats.open_problem,
    )
}
