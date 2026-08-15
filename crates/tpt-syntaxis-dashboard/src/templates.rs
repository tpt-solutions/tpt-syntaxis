use crate::data_store::SearchProgress;
use crate::handlers::{DashboardStats, Theorem};

/// (goal, description, difficulty, provable by today's symbolic backend)
///
/// `provable_symbolic` is not a difficulty rating — it's a factual claim about
/// `SymbolicBackend::suggest_from_simp` (`tpt-syntaxis-core/src/backend.rs`),
/// which only ever suggests a fixed list of ~20 simp-lemma names matched by
/// substring against the goal text, plus `norm_num`/`ring`/`omega`/`linarith`/
/// `aesop` as fallbacks. Only goals closable by that narrow set should be
/// marked `true` — everything else will reliably fail real Lean kernel
/// verification in symbolic mode regardless of how "easy" it looks to a human.
type Goal = (&'static str, &'static str, &'static str, bool);
/// (category name, goals)
type GoalCategory = (&'static str, &'static [Goal]);

/// Common mathematical goals organized by category for user discovery.
///
/// Every entry here must be a *closed* Lean proposition — no free variables
/// without an explicit binder/type, and no bare lemma names (a lemma name
/// applied to arguments is a proof *term*, not a proposition; using one as
/// a goal is a type error: "type expected, got <term>"). `verify.rs` splices
/// this string directly into `theorem tpt_syntaxis_candidate : <goal> := by`
/// with no variable declarations of its own, so anything unbound here fails
/// to even elaborate, regardless of what the search backend does.
pub(crate) const GOAL_CATEGORIES: &[GoalCategory] = &[
    ("Arithmetic & Algebra", &[
        ("1 + 1 = 2", "Basic arithmetic", "easy", true),
        ("∀ a b : ℕ, a + b = b + a", "Commutativity of addition", "easy", true),
        ("∀ a b c : ℕ, a * (b + c) = a * b + a * c", "Distributive property", "easy", true),
        ("∀ a b : ℤ, (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2", "Binomial square", "easy", true),
        ("∀ a : ℤ, a - a = 0", "Additive inverse", "easy", true),
        ("∀ a : ℕ, a * 0 = 0", "Multiplication by zero", "easy", true),
        ("∀ a b : ℤ, (a + b) * (a - b) = a ^ 2 - b ^ 2", "Difference of squares", "medium", true),
        ("∀ a b : ℤ, a ^ 2 - b ^ 2 = (a - b) * (a + b)", "Difference of squares (alt)", "medium", true),
    ]),
    ("Number Theory", &[
        ("Nat.Prime 7", "Prime check", "easy", false),
        ("∀ n : ℕ, n ∣ n", "Reflexivity of divisibility", "easy", false),
        ("∀ a b : ℕ, Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b", "GCD properties", "medium", false),
        ("∀ p : ℕ, Nat.Prime p → ∃ q : ℕ, Nat.Prime q ∧ p < q", "Infinitude of primes", "hard", false),
        ("∀ n : ℕ, n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1", "Quadratic residues mod 3", "medium", false),
        ("Nat.Prime 2", "2 is prime", "easy", false),
        ("∀ a b : ℕ, Nat.gcd a b = Nat.gcd b a", "GCD commutativity", "medium", false),
        ("∀ n : ℕ, n > 1 → ∃ p : ℕ, Nat.Prime p ∧ p ∣ n", "Every number has prime factor", "hard", false),
    ]),
    ("Linear Algebra", &[
        ("∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℝ), A.det = A.transpose.det", "Determinant transpose", "medium", false),
        ("∀ (n : Type) [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ), (A * B).det = A.det * B.det", "Determinant multiplicative", "medium", false),
        ("∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℝ), Aᵀ * A = 1 → A.det = 1 ∨ A.det = -1", "Orthogonal matrix determinant", "hard", false),
        ("∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℝ), A.det ≠ 0 ↔ IsUnit A.det", "Invertible iff det is unit", "medium", false),
    ]),
    ("Analysis", &[
        ("ContinuousOn (fun x : ℝ => x ^ 2) (Set.Icc 0 1)", "Continuity of x²", "easy", false),
        ("∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x", "Derivative of x²", "easy", false),
        ("∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2", "Geometric series sum", "medium", false),
        ("ContinuousOn (fun x : ℝ => Real.exp x) Set.univ", "Continuity of exp", "medium", false),
        ("∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.sin y) (Real.cos x) x", "Derivative of sin", "medium", false),
    ]),
    ("Open Problems (Hard)", &[
        ("∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2) ∧ p > 10^6", "Twin primes > 1M", "open", false),
        ("∃ a b c n : ℕ, n > 2 ∧ a > 0 ∧ b > 0 ∧ c > 0 ∧ a ^ n + b ^ n = c ^ n", "Fermat's Last Theorem (counterexample)", "open", false),
        ("∀ n : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p > n", "Euclid's theorem (infinite primes)", "hard", false),
        ("∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2)", "Twin prime conjecture", "open", false),
        ("∀ n : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p > n ∧ p < 2 * n", "Bertrand's postulate", "hard", false),
    ]),
    ("Lean/Mathlib Lemmas", &[
        ("∀ a b : ℕ, a + b = b + a", "Addition commutativity", "easy", true),
        ("∀ a b c : ℕ, a * b * c = a * (b * c)", "Multiplication associativity", "easy", true),
        ("∀ (l : List ℕ), l.reverse.reverse = l", "Double reverse", "easy", false),
        ("∀ (s t : Finset ℕ), (s ∪ t).card + (s ∩ t).card = s.card + t.card", "Inclusion-exclusion", "medium", false),
        ("∀ (v : ℝ), v ≠ 0 → LinearIndependent ℝ (fun _ : Fin 1 => v)", "Linear independence", "medium", false),
        ("∀ (s t : Set ℕ), s = t ↔ ∀ x, x ∈ s ↔ x ∈ t", "Set extensionality", "easy", false),
        ("∀ (f g : ℕ → ℕ), f = g ↔ ∀ x, f x = g x", "Function extensionality", "easy", false),
    ]),
    ("Topology", &[
        ("IsOpen (Set.Ioo (0 : ℝ) 1)", "Open interval is open", "easy", false),
        ("IsClosed (Set.Icc (0 : ℝ) 1)", "Closed interval is closed", "easy", false),
        ("ContinuousOn (fun x : ℝ => x) Set.univ", "Identity is continuous", "easy", false),
    ]),
    ("Set Theory", &[
        ("∀ A B : Set ℕ, A ∪ B = B ∪ A", "Union commutativity", "easy", false),
        ("∀ A B : Set ℕ, A ∩ B = B ∩ A", "Intersection commutativity", "easy", false),
        ("∀ A B C : Set ℕ, A ⊆ B → B ⊆ C → A ⊆ C", "Subset transitivity", "easy", false),
    ]),
];

/// True if a category has at least one goal `provable_symbolic` today — used
/// to decide whether `/discover` should warn that symbolic mode won't get you
/// far in that category.
fn category_is_symbolic_friendly(goals: &[Goal]) -> bool {
    goals.iter().any(|&(_, _, _, provable)| provable)
}

pub fn index_page(
    theorems: &[Theorem],
    stats: &DashboardStats,
    progress: &SearchProgress,
    _key_masked: &str,
    key_configured: bool,
    goal_prefill: Option<&str>,
) -> String {
    let progress_partial = render_search_panel(progress, key_configured, goal_prefill);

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
        theorems
            .iter()
            .map(theorem_card)
            .collect::<Vec<_>>()
            .join("\n")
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
        .sig-autoformalized {{ background: #3b0764; color: #d8b4fe; }}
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
        .category-header {{ color: #38bdf8; font-size: 0.75rem; font-weight: bold; text-transform: uppercase; letter-spacing: 0.05em; margin: 1rem 0 0.5rem 0; }}
        .quick-pick {{ display: inline-block; padding: 0.2rem 0.5rem; margin: 0.25rem; background: #1e293b; border: 1px solid #334155; border-radius: 4px; font-size: 0.75rem; color: #94a3b8; cursor: pointer; font-family: monospace; }}
        .quick-pick:hover {{ background: #334155; color: #38bdf8; border-color: #38bdf8; }}
        input[list] {{ position: relative; }}
        datalist {{ position: relative; }}
        option {{ color: #e2e8f0; background: #1e293b; }}
        .htmx-indicator {{ display: none; }}
        .htmx-request .htmx-indicator {{ display: inline; }}
        .htmx-request.htmx-indicator {{ display: inline; }}
    </style>
</head>
<body>
    <div class="container">
        <header>
            <div>
                <h1>TPT Syntaxis</h1>
                <p style="color:#94a3b8;font-size:0.9rem">Mathlib Autoformalization Review</p>
            </div>
            <nav>
                <a href="/">Dashboard</a>
                <a href="/forge">Forge</a>
                <a href="/theorems">All Theorems</a>
                <a href="/submissions">Submissions</a>
                <a href="/coverage">Coverage</a>
                <a href="/stats">Stats</a>
                <a href="/settings">Settings</a>
            </nav>
        </header>

        {api_banner}
        {progress_partial}

        <div class="stats">
            <div class="stat">
                <div class="stat-number">{total}</div>
                <div class="stat-label">Total</div>
            </div>
            <div class="stat">
                <div class="stat-number" style="color:#38bdf8">{autoformalized}</div>
                <div class="stat-label">Autoformalized</div>
            </div>
            <div class="stat">
                <div class="stat-number">{pending}</div>
                <div class="stat-label">Pending</div>
            </div>
            <div class="stat">
                <div class="stat-number" style="color:#4ade80">{accepted}</div>
                <div class="stat-label">Accepted</div>
            </div>
            <div class="stat">
                <div class="stat-number" style="color:#d97706">{flagged}</div>
                <div class="stat-label">Flagged</div>
            </div>
            <div class="stat">
                <div class="stat-number" style="color:#a855f7">{submitted}</div>
                <div class="stat-label">Submitted</div>
            </div>
        </div>

        <h2 style="margin-bottom: 0.75rem">Discoveries</h2>
        <div class="theorem-list" id="theorem-list" hx-get="/theorems/fragment" hx-trigger="every 5s" hx-swap="innerHTML">
            {theorems_html}
        </div>
    </div>
</body>
</html>"#,
        total = stats.total,
        pending = stats.pending,
        autoformalized = stats.autoformalized,
        accepted = stats.accepted,
        flagged = stats.flagged,
        submitted = stats.submitted,
        theorems_html = theorems_html,
        api_banner = api_banner,
        progress_partial = progress_partial,
    )
}

/// Compact one-button-per-category picker: submitting one runs `pick_random_goal`
/// scoped to that category (same `/search/random` flow as `/discover`'s per-category
/// button) instead of listing every individual goal inline — a flat list of ~50 goal
/// chips under 8 repeated category headers read as the same block repeating itself.
fn category_picks() -> String {
    let mut buttons = String::new();
    for (category, goals) in GOAL_CATEGORIES {
        buttons.push_str(&format!(
            r##"<form method="post" action="/search/random" hx-post="/search/random" hx-target="#progress-panel" hx-swap="outerHTML" style="display:inline-block">
<input type="hidden" name="category" value="{category}">
<button type="submit" class="quick-pick" title="Search a random goal from {category} ({count} goals)">{category}</button>
</form>"##,
            category = category,
            count = goals.len(),
        ));
    }
    buttons
}

fn theorem_card(t: &Theorem) -> String {
    let sig_class = match t.significance.as_str() {
        "Trivial" => "sig-trivial",
        "Autoformalized" => "sig-autoformalized",
        s if s.contains("Novel") => "sig-novel",
        "Open Problem" => "sig-open",
        _ => "sig-trivial",
    };

    let status_badge = match t.status.as_str() {
        "accepted" => r#"<span style="color:#4ade80;font-size:0.8rem">✓ Accepted</span>"#,
        "rejected" => r#"<span style="color:#f87171;font-size:0.8rem">✗ Rejected</span>"#,
        "flagged" => r#"<span style="color:#d97706;font-size:0.8rem">⚑ Flagged</span>"#,
        "submitted" => r#"<span style="color:#a855f7;font-size:0.8rem">⬆ Submitted</span>"#,
        "reviewing" => r#"<span style="color:#38bdf8;font-size:0.8rem">👁 Reviewing</span>"#,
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
        "Autoformalized" => "sig-autoformalized",
        s if s.contains("Novel") => "sig-novel",
        "Open Problem" => "sig-open",
        _ => "sig-trivial",
    };

    let status_badge = match t.status.as_str() {
        "accepted" => {
            r#"<span style="color:#4ade80;font-size:0.9rem;margin-left:0.75rem">✓ Accepted</span>"#
        }
        "rejected" => {
            r#"<span style="color:#f87171;font-size:0.9rem;margin-left:0.75rem">✗ Rejected</span>"#
        }
        "flagged" => {
            r#"<span style="color:#d97706;font-size:0.9rem;margin-left:0.75rem">⚑ Flagged</span>"#
        }
        "submitted" => {
            r#"<span style="color:#a855f7;font-size:0.9rem;margin-left:0.75rem">⬆ Submitted</span>"#
        }
        "reviewing" => {
            r#"<span style="color:#38bdf8;font-size:0.9rem;margin-left:0.75rem">👁 Reviewing</span>"#
        }
        _ => "",
    };

    let mathlib_section = if t.significance == "Autoformalized" {
        let evidence = r#"<div class="card">
    <div class="label">Verification evidence</div>
    <div style="color:#4ade80;font-size:0.9rem">✓ Kernel-verified by the Lean 4 kernel — no `sorry`.</div>
    <div style="color:#94a3b8;font-size:0.85rem;margin-top:0.4rem">Review gate: informal&harr;formal correspondence passed, then the Lean kernel disposed. Eligible for Mathlib contribution once accepted below.</div>
</div>"#;
        let action = if t.status == "accepted" || t.status == "flagged" {
            r#"<div class="card">
    <div class="label">Mathlib contribution</div>
    <form method="post" action="/theorems/{id}/mathlib" style="display:inline">
        <button type="submit" class="btn btn-mathlib">Generate Mathlib PR &rarr;</button>
    </form>
    <div style="color:#94a3b8;font-size:0.8rem;margin-top:0.5rem">Writes a Mathlib-style <code>.lean</code> + PR description under <code>data/mathlib_pr/</code>.</div>
</div>"#
        } else if t.status == "submitted" {
            r#"<div class="card">
    <div class="label">Mathlib contribution</div>
    <div style="color:#a855f7;font-size:0.9rem">⬆ PR artifact generated — see the <a href="/submissions">Submissions</a> page.</div>
</div>"#
        } else {
            r#"<div class="card">
    <div class="label">Mathlib contribution</div>
    <div style="color:#94a3b8;font-size:0.85rem">Accept or flag this result to enable Mathlib PR generation.</div>
</div>"#
        };
        format!("{evidence}{action}")
    } else {
        String::new()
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
        .sig-autoformalized {{ background: #3b0764; color: #d8b4fe; }}
        .actions {{ display: flex; gap: 0.5rem; margin-top: 1rem; }}
        .btn {{ padding: 0.6rem 1.2rem; border: none; border-radius: 4px; cursor: pointer; font-weight: bold; font-size: 0.9rem; }}
        .btn-accept {{ background: #16a34a; color: white; }}
        .btn-reject {{ background: #dc2626; color: white; }}
        .btn-flag {{ background: #d97706; color: white; }}
        .btn-mathlib {{ background: #a855f7; color: white; }}
        a {{ color: #38bdf8; text-decoration: none; }}
    </style>
</head>
<body>
    <div class="container">
        <a href="/">&larr; Back</a>
        <h1>{name}{status_badge}</h1>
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

        {mathlib_section}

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
        status_badge = status_badge,
        mathlib_section = mathlib_section,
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

// HTMX fragment for live theorem list updates
pub fn theorems_fragment(theorems: &[Theorem]) -> String {
    if theorems.is_empty() {
        r#"<div style="color:#94a3b8;padding:2rem;text-align:center">No discoveries yet. Start the search engine to begin.</div>"#.to_string()
    } else {
        theorems
            .iter()
            .map(theorem_card)
            .collect::<Vec<_>>()
            .join("\n")
    }
}

// HTMX fragment for live progress updates (no page reload!)
pub fn progress_fragment(progress: &SearchProgress, key_configured: bool) -> String {
    render_search_panel(progress, key_configured, None)
}

/// Single source of truth for the search-status panel (running/complete/idle),
/// shared by the initial dashboard render and the htmx polling fragment —
/// they used to be two independently hand-maintained copies that drifted
/// (the "complete" state in one had no way to start a new search at all).
pub fn render_search_panel(
    progress: &SearchProgress,
    key_configured: bool,
    goal_prefill: Option<&str>,
) -> String {
    let goal_value = goal_prefill.unwrap_or("");
    if progress.running {
        let pct = if progress.max_iterations > 0 {
            (progress.iterations as f64 / progress.max_iterations as f64 * 100.0) as u32
        } else {
            0
        };
        format!(
            r##"<div id="progress-panel" hx-get="/progress/fragment" hx-trigger="every 2s" hx-swap="outerHTML" style="background:#1e293b;border-radius:8px;padding:1rem;margin-bottom:1.5rem;border-left:4px solid #38bdf8">
<div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:0.5rem">
<div>
<span style="color:#38bdf8;font-weight:bold">Search Running</span>
<span style="color:#94a3b8;margin-left:0.5rem">{} mode</span>
</div>
<form method="post" action="/search/stop" hx-post="/search/stop" hx-target="#progress-panel" hx-swap="outerHTML" style="display:inline">
<button type="submit" class="btn" style="background:#dc2626;color:white;padding:0.3rem 0.8rem;font-size:0.8rem">Stop</button>
</form>
</div>
<div style="background:#0f172a;border-radius:4px;height:8px;margin-bottom:0.75rem">
<div style="background:#38bdf8;height:100%;border-radius:4px;width:{}%;transition:width 0.3s"></div>
</div>
<div style="display:grid;grid-template-columns:repeat(4,1fr);gap:1rem;font-size:0.85rem">
<div><span style="color:#94a3b8">Iterations</span><br><b>{}</b>/<b>{}</b></div>
<div><span style="color:#94a3b8">Explored</span><br><b>{}</b></div>
<div><span style="color:#94a3b8">Pruned</span><br><b>{}</b></div>
<div><span style="color:#94a3b8">New discoveries</span><br><b style="color:#4ade80">{}</b></div>
</div>
</div>"##,
            progress.mode,
            pct,
            progress.iterations,
            progress.max_iterations,
            progress.states_explored,
            progress.branches_pruned,
            progress.new_discoveries,
        )
    } else if progress.iterations > 0 {
        let result_color = if progress.new_discoveries > 0 {
            "#4ade80"
        } else {
            "#94a3b8"
        };
        let result_text = if progress.new_discoveries > 0 {
            format!("{} new discoveries found", progress.new_discoveries)
        } else {
            "No new discoveries this run".to_string()
        };
        let sym_selected = if progress.mode == "symbolic" {
            "selected"
        } else {
            ""
        };
        let hyb_selected = if progress.mode == "hybrid" || progress.mode.is_empty() {
            "selected"
        } else {
            ""
        };
        let ai_selected = if progress.mode == "ai" {
            "selected"
        } else {
            ""
        };

        let mut datalist_options = String::new();
        for (_, goals) in GOAL_CATEGORIES {
            for &(goal, desc, _difficulty, _provable) in goals.iter() {
                datalist_options.push_str(&format!(
                    r#"<option value="{}" data-label="{}">{}</option>"#,
                    goal, desc, goal
                ));
            }
        }

        format!(
            r##"<div id="progress-panel" style="background:#1e293b;border-radius:8px;padding:1rem;margin-bottom:1.5rem;border-left:4px solid #475569">
<div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:0.5rem">
<div>
<span style="color:#94a3b8;font-weight:bold">Search Complete</span>
<span style="color:#94a3b8;margin-left:0.5rem">{} mode</span>
</div>
<span style="color:{};font-size:0.9rem">{}</span>
</div>
<div style="display:grid;grid-template-columns:repeat(4,1fr);gap:1rem;font-size:0.85rem;margin-top:0.5rem">
<div><span style="color:#94a3b8">Iterations</span><br><b>{}</b>/<b>{}</b></div>
<div><span style="color:#94a3b8">Explored</span><br><b>{}</b></div>
<div><span style="color:#94a3b8">Pruned</span><br><b>{}</b></div>
<div><span style="color:#94a3b8">Elapsed</span><br><b>{:.1}s</b></div>
</div>
</div>
<div style="margin-top:1rem;padding-top:1rem;border-top:1px solid #334155">
<form method="post" action="/search/start" hx-post="/search/start" hx-target="#progress-panel" hx-swap="outerHTML" style="display:flex;flex-wrap:wrap;align-items:end;gap:0.75rem">
<div style="flex:1;min-width:300px">
<label style="color:#94a3b8;font-size:0.85rem;display:block;margin-bottom:0.25rem">Goal to prove</label>
<input type="text" name="goal" list="goal-suggestions" value="{goal_value}" placeholder="e.g. Nat.prime 7, Nat.add_comm a b" required style="width:100%;padding:0.4rem;border:1px solid #334155;border-radius:4px;background:#0f172a;color:#e2e8f0;font-family:monospace;font-size:0.85rem">
<datalist id="goal-suggestions">
{}
</datalist>
<div style="margin-top:0.5rem;font-size:0.75rem;color:#64748b;display:flex;align-items:center;flex-wrap:wrap;gap:0.3rem">
<strong>Or search a category:</strong> {}
</div>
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
<form method="post" action="/search/random" hx-post="/search/random" hx-target="#progress-panel" hx-swap="outerHTML" style="margin-top:0.5rem">
<button type="submit" class="btn" style="background:#a855f7;color:#fff;padding:0.4rem 1rem" title="Not sure what to search for? Let it pick a goal for you.">🎲 Surprise Me</button>
</form>
</div>"##,
            progress.mode,
            result_color,
            result_text,
            progress.iterations,
            progress.max_iterations,
            progress.states_explored,
            progress.branches_pruned,
            progress.elapsed_ms as f64 / 1000.0,
            datalist_options,
            category_picks(),
        )
    } else {
        let last_mode = progress.mode.as_str();
        let sym_selected = if last_mode == "symbolic" {
            "selected"
        } else {
            ""
        };
        let hyb_selected = if last_mode == "hybrid" || last_mode.is_empty() {
            "selected"
        } else {
            ""
        };
        let ai_selected = if last_mode == "ai" { "selected" } else { "" };

        let ai_warning = if !key_configured {
            r#"<div style="color:#94a3b8;font-size:0.8rem;margin-top:0.5rem">⚠ AI/Hybrid modes require an API key. <a href="/settings">Configure →</a></div>"#
        } else {
            ""
        };

        let mut datalist_options = String::new();
        for (_, goals) in GOAL_CATEGORIES {
            for &(goal, desc, _difficulty, _provable) in goals.iter() {
                datalist_options.push_str(&format!(
                    r#"<option value="{}" data-label="{}">{}</option>"#,
                    goal, desc, goal
                ));
            }
        }

        format!(
            r##"<div id="progress-panel" style="background:#1e293b;border-radius:8px;padding:1rem;margin-bottom:1.5rem;border-left:4px solid #475569">
<div style="display:flex;justify-content:space-between;align-items:center">
<span style="color:#94a3b8">Search idle — 0 discoveries found</span>
</div>
<form method="post" action="/search/start" hx-post="/search/start" hx-target="#progress-panel" hx-swap="outerHTML" style="display:flex;flex-wrap:wrap;align-items:end;gap:0.75rem;margin-top:0.75rem">
<div style="flex:1;min-width:300px">
<label style="color:#94a3b8;font-size:0.85rem;display:block;margin-bottom:0.25rem">Goal to prove</label>
<input type="text" name="goal" list="goal-suggestions" value="{goal_value}" placeholder="e.g. Nat.prime 7, Nat.add_comm a b" required style="width:100%;padding:0.4rem;border:1px solid #334155;border-radius:4px;background:#0f172a;color:#e2e8f0;font-family:monospace;font-size:0.85rem">
<datalist id="goal-suggestions">
{}
</datalist>
<div style="margin-top:0.5rem;font-size:0.75rem;color:#64748b;display:flex;align-items:center;flex-wrap:wrap;gap:0.3rem">
<strong>Or search a category:</strong> {}
</div>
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
<form method="post" action="/search/random" hx-post="/search/random" hx-target="#progress-panel" hx-swap="outerHTML" style="margin-top:0.5rem">
<button type="submit" class="btn" style="background:#a855f7;color:#fff;padding:0.4rem 1rem" title="Not sure what to search for? Let it pick a goal for you.">🎲 Surprise Me</button>
</form>
{}
</div>"##,
            datalist_options,
            category_picks(),
            ai_warning,
        )
    }
}

/// Renders the search/filter widget + current selection for a single model
/// role ("conjecture", "tactic", or "compass") on the settings page. Reused
/// by `settings_page` for the initial render.
fn model_role_block(role: &str, label: &str, current_model: &str) -> String {
    let q_id = format!("q-{role}");
    let free_id = format!("free-{role}");
    let results_id = format!("model-results-{role}");

    format!(
        r##"<div style="margin-bottom:1.25rem;padding-bottom:1.25rem;border-bottom:1px solid #334155">
<div style="display:flex;justify-content:space-between;align-items:baseline;margin-bottom:0.4rem">
<label style="color:#94a3b8;font-size:0.85rem">{label}</label>
<span style="font-family:monospace;font-size:0.8rem;color:#38bdf8">{current_model}</span>
</div>
<div style="display:flex;gap:0.5rem;margin-bottom:0.5rem">
<input type="text" id="{q_id}" name="q" placeholder="Search OpenRouter models (e.g. gpt-4, gemini, llama)..."
    hx-get="/settings/models/search?role={role}" hx-trigger="keyup changed delay:300ms, load"
    hx-target="#{results_id}" hx-include="#{free_id}"
    style="flex:1;padding:0.4rem;border:1px solid #334155;border-radius:4px;background:#0f172a;color:#e2e8f0;font-family:monospace;font-size:0.8rem">
<label style="display:flex;align-items:center;gap:0.3rem;white-space:nowrap;font-size:0.8rem;color:#94a3b8">
<input type="checkbox" id="{free_id}" name="free_only" value="true"
    hx-get="/settings/models/search?role={role}" hx-trigger="change"
    hx-target="#{results_id}" hx-include="#{q_id}">
Free only
</label>
</div>
<div id="{results_id}" style="max-height:220px;overflow-y:auto;background:#0f172a;border-radius:4px">Loading models…</div>
</div>"##
    )
}

/// Renders the htmx fragment of model search results for a role, each with
/// a "Use" form that posts back the selection.
pub fn model_search_results(role: &str, models: &[&crate::models::ModelInfo]) -> String {
    if models.is_empty() {
        return r#"<div style="padding:0.75rem;color:#94a3b8;font-size:0.8rem">No matching models.</div>"#.to_string();
    }

    models
        .iter()
        .map(|m| {
            let price = if m.is_free() {
                r#"<span style="color:#4ade80">free</span>"#.to_string()
            } else {
                format!(
                    "<span style=\"color:#94a3b8\">${}/1M in · ${}/1M out</span>",
                    format_price_per_million(&m.pricing.prompt),
                    format_price_per_million(&m.pricing.completion),
                )
            };
            format!(
                r#"<div style="display:flex;justify-content:space-between;align-items:center;gap:0.5rem;padding:0.5rem;border-bottom:1px solid #1e293b">
<div style="min-width:0">
<div style="font-family:monospace;font-size:0.8rem;color:#e2e8f0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis">{id}</div>
<div style="font-size:0.75rem">{price}</div>
</div>
<form method="post" action="/settings/models/select" style="flex-shrink:0">
<input type="hidden" name="role" value="{role}">
<input type="hidden" name="model_id" value="{id}">
<button type="submit" style="padding:0.3rem 0.7rem;background:#38bdf8;color:#0f172a;border:none;border-radius:4px;font-weight:bold;font-size:0.75rem;cursor:pointer">Use</button>
</form>
</div>"#,
                id = m.id,
                price = price,
                role = role,
            )
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn format_price_per_million(per_token: &str) -> String {
    match per_token.parse::<f64>() {
        Ok(p) => format!("{:.2}", p * 1_000_000.0),
        Err(_) => "?".to_string(),
    }
}

pub fn settings_page(
    key_masked: &str,
    key_configured: bool,
    models: &tpt_syntaxis_core::OpenRouterConfig,
) -> String {
    let status = if key_configured {
        r#"<span style="color:#4ade80">✓ Configured</span>"#
    } else {
        r#"<span style="color:#f87171">✗ Not configured</span>"#
    };

    format!(
        r#"<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><title>Settings — TPT Syntaxis</title>
<script src="https://unpkg.com/htmx.org@1.9.10"></script>
<style>
*{{margin:0;padding:0;box-sizing:border-box}}
body{{font-family:sans-serif;background:#0f172a;color:#e2e8f0}}
.c{{max-width:700px;margin:0 auto;padding:2rem}}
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
<p style="margin-bottom:0.75rem">Status: {status}</p>
<p style="color:#94a3b8;font-size:0.85rem;margin-bottom:0.75rem">Current key: <code>{key_masked}</code></p>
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

<div class="card">
<h3 style="margin-bottom:1rem">AI Models</h3>
<p style="color:#94a3b8;font-size:0.85rem;margin-bottom:1rem">Pick which OpenRouter model handles each role. Search by name, or filter to free models only. Selections are saved locally in <code>data/models.json</code> and override <code>config.toml</code> immediately — no restart needed.</p>
{conjecture_block}
{tactic_block}
{compass_block}
</div>

</div></body></html>"#,
        status = status,
        key_masked = key_masked,
        conjecture_block = model_role_block(
            "conjecture",
            "Conjecture model (AI Compass proposes conjectures)",
            &models.conjecture_model
        ),
        tactic_block = model_role_block(
            "tactic",
            "Tactic model (tactic suggestions during proof search)",
            &models.tactic_model
        ),
        compass_block = model_role_block(
            "compass",
            "Compass model (guides hybrid-mode MCTS search)",
            &models.compass_model
        ),
    )
}

pub fn coverage_page(
    report: &tpt_syntaxis_coverage::CoverageReport,
    gaps: &[tpt_syntaxis_coverage::ImpactGap],
    isolated: &[String],
) -> String {
    let gaps_html: String = if gaps.is_empty() {
        r#"<div style="color:#94a3b8;padding:0.5rem 0">No dependency data — index has no imports.</div>"#.to_string()
    } else {
        gaps.iter()
            .map(|g| {
                let deps_list: String = g
                    .dependents
                    .iter()
                    .map(|d| format!(r#"<span class="dep-tag" title="{}">{}</span>"#, d, d))
                    .collect::<Vec<_>>()
                    .join(" ");
                format!(
                    r#"<div class="gap-row">
<span class="gap-name">{}</span>
<span class="gap-count">{}</span>
<div class="gap-deps">{}</div>
</div>"#,
                    g.theorem, g.dependent_count, deps_list
                )
            })
            .collect::<Vec<_>>()
            .join("\n")
    };

    let isolated_html: String = if isolated.is_empty() {
        r#"<div style="color:#94a3b8;padding:0.5rem 0">No isolated theorems found.</div>"#
            .to_string()
    } else {
        isolated
            .iter()
            .map(|n| {
                format!(
                    r#"<div class="gap-row"><span class="gap-name">{}</span></div>"#,
                    n
                )
            })
            .collect::<Vec<_>>()
            .join("\n")
    };

    format!(
        r#"<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><title>Coverage</title>
<style>
*{{margin:0;padding:0;box-sizing:border-box}}
body{{font-family:sans-serif;background:#0f172a;color:#e2e8f0}}
.c{{max-width:900px;margin:0 auto;padding:2rem}}
h1{{color:#38bdf8;margin-bottom:1rem}}
h2{{color:#38bdf8;font-size:1.1rem;margin-bottom:0.75rem}}
.card{{background:#1e293b;padding:1.5rem;border-radius:8px;margin-bottom:1rem}}
.gap-card{{background:#1e293b;padding:1.5rem;border-radius:8px;margin-bottom:1rem;border-left:4px solid #f87171}}
.row{{display:flex;justify-content:space-between;padding:0.5rem 0;border-bottom:1px solid #334155}}
.gap-row{{padding:0.6rem 0;border-bottom:1px solid #334155}}
.gap-row:last-child{{border-bottom:none}}
.gap-name{{font-family:monospace;font-size:0.85rem;color:#e2e8f0}}
.gap-count{{display:inline-block;background:#f87171;color:#fff;border-radius:9999px;padding:0.1rem 0.5rem;font-size:0.75rem;font-weight:bold;margin-left:0.5rem}}
.gap-deps{{margin-top:0.3rem;font-size:0.75rem}}
.dep-tag{{display:inline-block;background:#1e3a5f;color:#38bdf8;padding:0.1rem 0.4rem;border-radius:4px;margin:0.1rem 0.15rem;font-family:monospace}}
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
<div class="gap-card">
<h2>Highest-Impact Gaps</h2>
<p style="color:#94a3b8;font-size:0.85rem;margin-bottom:0.75rem">Theorems with the most dependents — proving these unblocks the most other work.</p>
{gaps_html}
</div>
<div class="card">
<h2>Isolated Nodes</h2>
<p style="color:#94a3b8;font-size:0.85rem;margin-bottom:0.75rem">Theorems with no incoming or outgoing dependencies.</p>
{isolated_html}
</div>
</div></body></html>"#,
        report.total_theorems,
        report.proven_theorems,
        report.sorry_count,
        report.overall_coverage_pct,
        gaps_html = gaps_html,
        isolated_html = isolated_html,
    )
}

/// Discover Goals page - helps users find interesting mathematical problems to explore
/// Kept for reference; superseded by the Forge worklist page
/// (`forge_worklist_page`). Marked allowed-dead now that its route is gone.
#[allow(dead_code)]
pub fn discover_goals_page() -> String {
    let mut categories_html = String::new();

    for (category, goals) in GOAL_CATEGORIES {
        let easy = goals.iter().filter(|(_, _, d, _)| *d == "easy").count();
        let medium = goals.iter().filter(|(_, _, d, _)| *d == "medium").count();
        let hard = goals.iter().filter(|(_, _, d, _)| *d == "hard").count();
        let open = goals.iter().filter(|(_, _, d, _)| *d == "open").count();

        let mut breakdown = String::new();
        if easy > 0 {
            breakdown.push_str(&format!(r#"<span class="mini-badge" style="background:#166534;color:#86efac">{} easy</span>"#, easy));
        }
        if medium > 0 {
            breakdown.push_str(&format!(r#"<span class="mini-badge" style="background:#854d0e;color:#fde047">{} medium</span>"#, medium));
        }
        if hard > 0 {
            breakdown.push_str(&format!(r#"<span class="mini-badge" style="background:#7f1d1d;color:#fca5a5">{} hard</span>"#, hard));
        }
        if open > 0 {
            breakdown.push_str(&format!(r#"<span class="mini-badge" style="background:#4c1d95;color:#d8b4fe">{} open</span>"#, open));
        }

        let symbolic_notice = if category_is_symbolic_friendly(goals) {
            String::new()
        } else {
            r#"<div style="color:#94a3b8;font-size:0.75rem;margin-top:0.5rem">🧪 needs hybrid/AI mode for realistic results — symbolic mode will likely find nothing here</div>"#.to_string()
        };

        categories_html.push_str(&format!(
            r#"<div class="category-card">
    <h2 class="category-title">{category}</h2>
    <div class="category-breakdown">{breakdown}</div>
    {symbolic_notice}
    <form method="post" action="/search/random">
        <input type="hidden" name="category" value="{category}">
        <button type="submit" class="btn" style="background:#38bdf8;color:#0f172a;padding:0.5rem 1rem;margin-top:0.75rem">Search this category →</button>
    </form>
</div>"#,
            category = category,
            breakdown = breakdown,
            symbolic_notice = symbolic_notice,
        ));
    }

    format!(
        r#"<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><title>Discover Goals — TPT Syntaxis</title>
<script src="https://unpkg.com/htmx.org@1.9.10"></script>
<style>
*{{margin:0;padding:0;box-sizing:border-box}}
body{{font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',sans-serif;background:#0f172a;color:#e2e8f0;line-height:1.6}}
.c{{max-width:1200px;margin:0 auto;padding:2rem}}
header{{display:flex;justify-content:space-between;align-items:center;padding:1.5rem 0;border-bottom:1px solid #334155;margin-bottom:2rem}}
h1{{font-size:1.75rem;color:#38bdf8}}
nav{{display:flex;gap:1.5rem;align-items:center}}
nav a{{color:#94a3b8;font-size:0.9rem}}
nav a:hover{{color:#38bdf8;text-decoration:none}}
.categories-grid{{display:grid;grid-template-columns:repeat(auto-fill,minmax(260px,1fr));gap:1rem}}
.category-card{{background:#1e293b;border:1px solid #334155;border-radius:8px;padding:1.25rem;transition:border-color 0.2s}}
.category-card:hover{{border-color:#38bdf8}}
.category-title{{color:#38bdf8;font-size:1.05rem;font-weight:600;margin-bottom:0.75rem}}
.category-breakdown{{display:flex;gap:0.4rem;flex-wrap:wrap}}
.mini-badge{{padding:0.15rem 0.5rem;border-radius:9999px;font-size:0.7rem;font-weight:bold}}
.btn{{border:none;border-radius:4px;cursor:pointer;font-weight:bold;font-size:0.85rem}}
.btn:hover{{opacity:0.9}}
.stats-bar{{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:1rem;margin-bottom:2rem}}
.stat-item{{background:#1e293b;padding:1rem;border-radius:8px;text-align:center}}
.stat-number{{font-size:1.5rem;font-weight:bold;color:#38bdf8}}
.stat-label{{font-size:0.75rem;color:#94a3b8;margin-top:0.25rem}}
</style></head><body>
<div class="c">
    <header>
        <div>
            <h1>Discover Goals</h1>
            <p style="color:#94a3b8;font-size:0.9rem;margin-top:0.25rem">Find interesting mathematical problems to explore</p>
        </div>
        <nav>
            <a href="/">Dashboard</a>
            <a href="/theorems">All Theorems</a>
            <a href="/coverage">Coverage</a>
            <a href="/stats">Stats</a>
            <a href="/settings">Settings</a>
        </nav>
    </header>

    <div class="stats-bar">
        <div class="stat-item">
            <div class="stat-number">{}</div>
            <div class="stat-label">Total Goals</div>
        </div>
        <div class="stat-item">
            <div class="stat-number" style="color:#4ade80">{}</div>
            <div class="stat-label">Easy</div>
        </div>
        <div class="stat-item">
            <div class="stat-number" style="color:#fde047">{}</div>
            <div class="stat-label">Medium</div>
        </div>
        <div class="stat-item">
            <div class="stat-number" style="color:#fca5a5">{}</div>
            <div class="stat-label">Hard</div>
        </div>
        <div class="stat-item">
            <div class="stat-number" style="color:#d8b4fe">{}</div>
            <div class="stat-label">Open Problems</div>
        </div>
    </div>

    <p style="color:#94a3b8;font-size:0.85rem;margin-bottom:1.5rem">Pick a category to run a search on a randomly chosen goal from that area — no need to know the exact statement.</p>

    <div class="categories-grid">
        {}
    </div>
</div>
</body></html>"#,
        GOAL_CATEGORIES.iter().map(|(_, g)| g.len()).sum::<usize>(),
        GOAL_CATEGORIES
            .iter()
            .map(|(_, g)| g.iter().filter(|(_, _, d, _)| *d == "easy").count())
            .sum::<usize>(),
        GOAL_CATEGORIES
            .iter()
            .map(|(_, g)| g.iter().filter(|(_, _, d, _)| *d == "medium").count())
            .sum::<usize>(),
        GOAL_CATEGORIES
            .iter()
            .map(|(_, g)| g.iter().filter(|(_, _, d, _)| *d == "hard").count())
            .sum::<usize>(),
        GOAL_CATEGORIES
            .iter()
            .map(|(_, g)| g.iter().filter(|(_, _, d, _)| *d == "open").count())
            .sum::<usize>(),
        categories_html
    )
}

/// Sorry Hunt page - displays all sorries found in the Lean codebase
/// Superseded by the Mathlib Submissions page (`submissions_page`); the
/// `/sorry-hunt` route now drives the review→PR flow. Allowed-dead.
#[allow(dead_code)]
pub fn sorry_fix_result(success: bool, message: &str) -> String {
    let color = if success { "#4ade80" } else { "#f87171" };
    let icon = if success { "✓" } else { "✗" };
    format!(r#"<span style="color:{color}">{icon} {message}</span>"#)
}

#[allow(dead_code)]
pub fn sorry_hunt_page(sorries: &[tpt_syntaxis_extract::sorry_scanner::SorryEntry]) -> String {
    let mut rows_html = String::new();

    for (idx, sorry) in sorries.iter().enumerate() {
        let file_name = sorry
            .file_path
            .split('/')
            .next_back()
            .unwrap_or(&sorry.file_path);
        let theorem_name = sorry.theorem_name.as_deref().unwrap_or("unknown");
        let statement_preview = sorry
            .theorem_statement
            .lines()
            .next()
            .unwrap_or("")
            .chars()
            .take(80)
            .collect::<String>();
        let result_id = format!("sorry-result-{idx}");
        let fix_action = if sorry.goal.is_some() {
            format!(
                r##"<form hx-post="/sorry-hunt/fix" hx-target="#{result_id}" hx-swap="innerHTML" style="display:inline" onclick="event.stopPropagation()">
    <input type="hidden" name="file" value="{file}">
    <input type="hidden" name="line" value="{line}">
    <button type="submit" class="btn btn-primary" style="font-size:0.75rem;padding:0.3rem 0.6rem">Fix this sorry</button>
</form>
<div id="{result_id}" style="margin-top:0.25rem;font-size:0.75rem;color:#94a3b8"></div>"##,
                file = sorry.file_path.replace('"', "&quot;"),
                line = sorry.line_number,
                result_id = result_id,
            )
        } else {
            r#"<span style="font-size:0.75rem;color:#64748b" title="Signature shape not supported for auto-isolation yet">— unsupported signature —</span>"#.to_string()
        };

        rows_html.push_str(&format!(
            r#"<tr onclick="selectSorry('{}')" style="cursor:pointer">
    <td style="padding:0.5rem;border-bottom:1px solid #334155;font-family:monospace;font-size:0.8rem">{}</td>
    <td style="padding:0.5rem;border-bottom:1px solid #334155">{}</td>
    <td style="padding:0.5rem;border-bottom:1px solid #334155;font-family:monospace;font-size:0.8rem">{}</td>
    <td style="padding:0.5rem;border-bottom:1px solid #334155;font-family:monospace;font-size:0.75rem;color:#94a3b8;max-width:300px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap">{}</td>
    <td style="padding:0.5rem;border-bottom:1px solid #334155">{}</td>
</tr>"#,
            sorry.theorem_statement.replace("'", "\\'"),
            idx + 1,
            file_name,
            theorem_name,
            statement_preview,
            fix_action
        ));
    }

    let total = sorries.len();

    format!(
        r#"<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><title>Sorry Hunt — TPT Syntaxis</title>
<script src="https://unpkg.com/htmx.org@1.9.10"></script>
<style>
*{{margin:0;padding:0;box-sizing:border-box}}
body{{font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',sans-serif;background:#0f172a;color:#e2e8f0;line-height:1.6}}
.c{{max-width:1400px;margin:0 auto;padding:2rem}}
header{{display:flex;justify-content:space-between;align-items:center;padding:1.5rem 0;border-bottom:1px solid #334155;margin-bottom:2rem}}
h1{{font-size:1.75rem;color:#38bdf8}}
nav{{display:flex;gap:1.5rem;align-items:center}}
nav a{{color:#94a3b8;font-size:0.9rem}}
nav a:hover{{color:#38bdf8;text-decoration:none}}
.stats-bar{{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:1rem;margin-bottom:2rem}}
.stat-item{{background:#1e293b;padding:1rem;border-radius:8px;text-align:center}}
.stat-number{{font-size:1.5rem;font-weight:bold;color:#38bdf8}}
.stat-label{{font-size:0.75rem;color:#94a3b8;margin-top:0.25rem}}
.search-box{{width:100%;max-width:500px;padding:0.75rem 1rem;border:1px solid #334155;border-radius:8px;background:#0f172a;color:#e2e8f0;font-size:1rem;margin-bottom:1.5rem}}
.search-box:focus{{outline:none;border-color:#38bdf8;box-shadow:0 0 0 3px rgba(56,189,248,0.2)}}
table{{width:100%;border-collapse:collapse;background:#1e293b;border-radius:8px;overflow:hidden}}
th{{background:#0f172a;padding:0.75rem;text-align:left;font-weight:600;color:#94a3b8;font-size:0.75rem;text-transform:uppercase;letter-spacing:0.05em;border-bottom:2px solid #334155}}
td{{padding:0.75rem;font-size:0.85rem}}
tr:hover{{background:#1e293b}}
tr.selected{{background:#1e3a5f}}
.code{{font-family:monospace;background:#0f172a;padding:0.15rem 0.4rem;border-radius:4px;font-size:0.8rem}}
.btn{{padding:0.4rem 0.8rem;border:none;border-radius:4px;cursor:pointer;font-weight:bold;font-size:0.85rem}}
.btn-primary{{background:#38bdf8;color:#0f172a}}
.btn-primary:hover{{background:#0ea5e9}}
.empty-state{{text-align:center;padding:3rem;color:#94a3b8}}
</style></head><body>
<div class="c">
    <header>
        <div>
            <h1>Sorry Hunt</h1>
            <p style="color:#94a3b8;font-size:0.9rem;margin-top:0.25rem">Find and fix incomplete proofs in the codebase</p>
        </div>
        <nav>
            <a href="/">Dashboard</a>
            <a href="/discover">Discover Goals</a>
            <a href="/theorems">All Theorems</a>
            <a href="/coverage">Coverage</a>
            <a href="/stats">Stats</a>
            <a href="/settings">Settings</a>
        </nav>
    </header>

    <div class="stats-bar">
        <div class="stat-item">
            <div class="stat-number">{}</div>
            <div class="stat-label">Total Sorries</div>
        </div>
        <div class="stat-item">
            <div class="stat-number" style="color:#4ade80">{}</div>
            <div class="stat-label">Unique Files</div>
        </div>
        <div class="stat-item">
            <div class="stat-number" style="color:#fde047">{}</div>
            <div class="stat-label">With Theorem Names</div>
        </div>
    </div>

    <input type="text" class="search-box" id="sorry-search" placeholder="Search sorries... (e.g. theorem name, file, statement)" oninput="filterSorries()">

    {}
    
    <div style="margin-top:1.5rem;display:flex;gap:0.5rem">
        <button class="btn btn-primary" onclick="copySelectedToSearch()">Use Selected as Search Goal</button>
        <button class="btn" style="background:#334155;color:#e2e8f0" onclick="clearSelection()">Clear Selection</button>
    </div>
</div>

<script>
let selectedRow = null;

function selectSorry(statement) {{
    // Remove previous selection
    document.querySelectorAll('tr.selected').forEach(r => r.classList.remove('selected'));
    
    // Find and select the row
    const rows = document.querySelectorAll('tbody tr');
    rows.forEach(row => {{
        if (row.onclick && row.onclick.toString().includes(statement.replace(/'/g, "\\'"))) {{
            row.classList.add('selected');
            selectedRow = row;
        }}
    }});
}}

function filterSorries() {{
    const query = document.getElementById('sorry-search').value.toLowerCase();
    const rows = document.querySelectorAll('tbody tr');
    rows.forEach(row => {{
        const text = row.textContent.toLowerCase();
        row.style.display = text.includes(query) ? '' : 'none';
    }});
}}

function copySelectedToSearch() {{
    if (!selectedRow) {{
        alert('Please select a sorry first by clicking on a row');
        return;
    }}
    // Navigate to dashboard with the goal pre-filled
    const statement = selectedRow.onclick.toString().match(/'([^']+)'/);
    if (statement) {{
        window.location.href = '/?goal=' + encodeURIComponent(statement[1]);
    }}
}}

function clearSelection() {{
    document.querySelectorAll('tr.selected').forEach(r => r.classList.remove('selected'));
    selectedRow = null;
}}
</script>
</body></html>"#,
        total,
        sorries
            .iter()
            .map(|s| s.file_path.as_str())
            .collect::<std::collections::HashSet<_>>()
            .len(),
        sorries.iter().filter(|s| s.theorem_name.is_some()).count(),
        if total == 0 {
            r#"<div class="empty-state"><h2 style="color:#38bdf8;margin-bottom:1rem">No sorries found!</h2><p>Your codebase is fully proven. 🎉</p></div>"#.to_string()
        } else {
            format!(
                r#"<div style="overflow-x:auto">
    <table>
        <thead>
            <tr>
                <th style="width:50px">#</th>
                <th>File</th>
                <th>Theorem</th>
                <th>Statement Preview</th>
                <th>Action</th>
            </tr>
        </thead>
        <tbody>
            {}
        </tbody>
    </table>
</div>"#,
                rows_html
            )
        }
    )
}

/// Forge worklist page — the real autoformalization pipeline entry point.
/// Lists the ingested corpus and lets a reviewer run `tpt-syntaxis-forge`
/// over it (kernel-verified results land in `discoveries.jsonl`).
pub fn forge_worklist_page(
    items: &[tpt_syntaxis_corpus::worklist::WorklistItem],
    domains: &[(String, usize)],
    theorem_count: usize,
) -> String {
    let domain_rows: String = domains
        .iter()
        .map(|(d, n)| {
            format!(
                r#"<tr><td style="padding:0.5rem;border-bottom:1px solid #334155;color:#38bdf8">{d}</td><td style="padding:0.5rem;border-bottom:1px solid #334155;text-align:right">{n}</td></tr>"#
            )
        })
        .collect();

    let rows: String = items
        .iter()
        .map(|it| {
            let target = it.formal_target.as_deref().unwrap_or("(none)");
            format!(
                r#"<tr>
    <td style="padding:0.6rem;border-bottom:1px solid #334155;font-family:monospace;color:#38bdf8">{id}</td>
    <td style="padding:0.6rem;border-bottom:1px solid #334155;color:#94a3b8">{domain}</td>
    <td style="padding:0.6rem;border-bottom:1px solid #334155;max-width:340px">{informal}</td>
    <td style="padding:0.6rem;border-bottom:1px solid #334155;font-family:monospace;font-size:0.8rem;color:#94a3b8">{target}</td>
</tr>"#,
                id = it.corpus_id,
                domain = it.domain,
                informal = it.informal_statement,
                target = target,
            )
        })
        .collect();

    format!(
        r#"<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><title>Forge — TPT Syntaxis</title>
<style>
*{{margin:0;padding:0;box-sizing:border-box}}
body{{font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',sans-serif;background:#0f172a;color:#e2e8f0;line-height:1.6}}
.c{{max-width:1000px;margin:0 auto;padding:2rem}}
header{{display:flex;justify-content:space-between;align-items:center;padding:1.5rem 0;border-bottom:1px solid #334155;margin-bottom:2rem}}
h1{{font-size:1.75rem;color:#38bdf8}}
nav{{display:flex;gap:1.5rem;align-items:center}}
nav a{{color:#94a3b8;font-size:0.9rem}}
nav a:hover{{color:#38bdf8;text-decoration:none}}
.card{{background:#1e293b;padding:1.5rem;border-radius:8px;margin-bottom:1rem}}
.btn{{padding:0.6rem 1.2rem;border:none;border-radius:4px;cursor:pointer;font-weight:bold;font-size:0.9rem;background:#a855f7;color:#fff}}
.btn:hover{{opacity:0.9}}
table{{width:100%;border-collapse:collapse;background:#1e293b;border-radius:8px;overflow:hidden}}
th{{background:#0f172a;padding:0.6rem;text-align:left;font-size:0.75rem;text-transform:uppercase;letter-spacing:0.05em;color:#94a3b8;border-bottom:2px solid #334155}}
.stat{{display:inline-block;background:#1e293b;padding:1rem 1.5rem;border-radius:8px;margin-right:1rem;text-align:center}}
.stat-number{{font-size:1.5rem;font-weight:bold;color:#38bdf8}}
.stat-label{{font-size:0.75rem;color:#94a3b8}}
</style></head><body>
<div class="c">
    <header>
        <div><h1>Forge Worklist</h1><p style="color:#94a3b8;font-size:0.9rem;margin-top:0.25rem">Autoformalization pipeline over the ingested corpus</p></div>
        <nav>
            <a href="/">Dashboard</a>
            <a href="/theorems">All Theorems</a>
            <a href="/submissions">Submissions</a>
            <a href="/stats">Stats</a>
        </nav>
    </header>

    <div class="card">
        <div class="stat"><div class="stat-number">{total_items}</div><div class="stat-label">Corpus items</div></div>
        <div class="stat"><div class="stat-number" style="color:#a855f7">{theorems}</div><div class="stat-label">Forged theorems</div></div>
        <form method="post" action="/forge/run" style="display:inline;margin-left:1rem">
            <button type="submit" class="btn">▶ Run forging pipeline</button>
        </form>
    </div>

    <div class="card">
        <h3 style="color:#38bdf8;margin-bottom:0.75rem">Corpus by domain</h3>
        <table><tbody>{domain_rows}</tbody></table>
    </div>

    <div class="card">
        <h3 style="color:#38bdf8;margin-bottom:0.75rem">Worklist</h3>
        <table>
            <thead><tr><th>Id</th><th>Domain</th><th>Informal statement</th><th>Formal target</th></tr></thead>
            <tbody>{rows}</tbody>
        </table>
    </div>
</div>
</body></html>"#,
        total_items = items.len(),
        theorems = theorem_count,
        domain_rows = domain_rows,
        rows = rows,
    )
}

/// Result page shown after a forge run.
pub fn forge_result_page(verified: usize, total: usize, error: &str) -> String {
    let body = if error.is_empty() {
        format!(
            r#"<div style="color:#4ade80;font-size:1.1rem">✓ Forge run complete: <b>{verified}</b> of <b>{total}</b> items kernel-verified and recorded.</div>"#,
            verified = verified,
            total = total,
        )
    } else {
        format!(r#"<div style="color:#f87171">⚠ {error}</div>"#)
    };
    format!(
        r#"<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><title>Forge Result — TPT Syntaxis</title>
<style>
*{{margin:0;padding:0;box-sizing:border-box}}
body{{font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',sans-serif;background:#0f172a;color:#e2e8f0;line-height:1.6}}
.c{{max-width:700px;margin:0 auto;padding:2rem}}
a{{color:#38bdf8;text-decoration:none}}
.btn{{padding:0.6rem 1.2rem;border:none;border-radius:4px;cursor:pointer;font-weight:bold;background:#38bdf8;color:#0f172a;display:inline-block;margin-top:1rem}}
</style></head><body>
<div class="c">
    <a href="/">&larr; Dashboard</a>
    <h1 style="color:#38bdf8;margin:1rem 0">Forge Result</h1>
    <div class="card" style="background:#1e293b;padding:1.5rem;border-radius:8px">{body}</div>
    <a href="/theorems" class="btn">View forged theorems →</a>
</div>
</body></html>"#,
        body = body,
    )
}

/// Mathlib Submissions page — the human review gate for contributing
/// autoformalized results to Mathlib.
pub fn submissions_page(ready: &[Theorem], submitted: usize, pending_review: usize) -> String {
    let rows: String = if ready.is_empty() {
        r#"<div style="color:#94a3b8;padding:2rem;text-align:center">No theorems are accepted, flagged, or submitted yet. Accept or flag a verified theorem from the <a href="/theorems">All Theorems</a> page to queue it for Mathlib.</div>"#.to_string()
    } else {
        ready
            .iter()
            .map(|t| {
                let action = if t.status == "accepted" || t.status == "flagged" {
                    format!(
                        r#"<form method="post" action="/theorems/{id}/mathlib" style="display:inline">
    <button type="submit" class="btn" style="background:#a855f7;color:#fff;padding:0.4rem 0.8rem;font-size:0.85rem">Generate Mathlib PR →</button>
</form>"#,
                        id = t.id,
                    )
                } else {
                    r#"<span style="color:#a855f7;font-size:0.85rem">⬆ artifact generated</span>"#.to_string()
                };
                format!(
                    r#"<tr>
    <td style="padding:0.6rem;border-bottom:1px solid #334155"><a href="/theorems/{id}" style="color:#38bdf8;font-family:monospace">{name}</a></td>
    <td style="padding:0.6rem;border-bottom:1px solid #334155;color:#94a3b8">{status}</td>
    <td style="padding:0.6rem;border-bottom:1px solid #334155;font-family:monospace;font-size:0.8rem;color:#94a3b8">{statement}</td>
    <td style="padding:0.6rem;border-bottom:1px solid #334155">{action}</td>
</tr>"#,
                    id = t.id,
                    name = t.name,
                    status = t.status,
                    statement = t.statement,
                    action = action,
                )
            })
            .collect()
    };

    format!(
        r#"<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><title>Submissions — TPT Syntaxis</title>
<style>
*{{margin:0;padding:0;box-sizing:border-box}}
body{{font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',sans-serif;background:#0f172a;color:#e2e8f0;line-height:1.6}}
.c{{max-width:1000px;margin:0 auto;padding:2rem}}
header{{display:flex;justify-content:space-between;align-items:center;padding:1.5rem 0;border-bottom:1px solid #334155;margin-bottom:2rem}}
h1{{font-size:1.75rem;color:#38bdf8}}
nav{{display:flex;gap:1.5rem;align-items:center}}
nav a{{color:#94a3b8;font-size:0.9rem}}
nav a:hover{{color:#38bdf8;text-decoration:none}}
.card{{background:#1e293b;padding:1.5rem;border-radius:8px;margin-bottom:1rem}}
.stat{{display:inline-block;background:#1e293b;padding:1rem 1.5rem;border-radius:8px;margin-right:1rem;text-align:center}}
.stat-number{{font-size:1.5rem;font-weight:bold;color:#a855f7}}
.stat-label{{font-size:0.75rem;color:#94a3b8}}
table{{width:100%;border-collapse:collapse;background:#1e293b;border-radius:8px;overflow:hidden}}
th{{background:#0f172a;padding:0.6rem;text-align:left;font-size:0.75rem;text-transform:uppercase;letter-spacing:0.05em;color:#94a3b8;border-bottom:2px solid #334155}}
.btn{{padding:0.6rem 1.2rem;border:none;border-radius:4px;cursor:pointer;font-weight:bold;font-size:0.9rem}}
</style></head><body>
<div class="c">
    <header>
        <div><h1>Mathlib Submissions</h1><p style="color:#94a3b8;font-size:0.9rem;margin-top:0.25rem">Review gate for contributing autoformalized results</p></div>
        <nav>
            <a href="/">Dashboard</a>
            <a href="/forge">Forge</a>
            <a href="/theorems">All Theorems</a>
            <a href="/stats">Stats</a>
        </nav>
    </header>

    <div class="card">
        <div class="stat"><div class="stat-number">{ready}</div><div class="stat-label">Queued / submitted</div></div>
        <div class="stat"><div class="stat-number">{pending_review}</div><div class="stat-label">Awaiting PR</div></div>
        <div class="stat"><div class="stat-number">{submitted}</div><div class="stat-label">Generated</div></div>
    </div>

    <div class="card">
        <h3 style="color:#38bdf8;margin-bottom:0.75rem">Review queue</h3>
        <table>
            <thead><tr><th>Theorem</th><th>Status</th><th>Statement</th><th>Action</th></tr></thead>
            <tbody>{rows}</tbody>
        </table>
    </div>
</div>
</body></html>"#,
        ready = ready.len(),
        pending_review = pending_review,
        submitted = submitted,
        rows = rows,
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
        stats.total,
        stats.pending,
        stats.accepted,
        stats.rejected,
        stats.flagged,
        stats.trivial,
        stats.novel,
        stats.open_problem
    )
}
