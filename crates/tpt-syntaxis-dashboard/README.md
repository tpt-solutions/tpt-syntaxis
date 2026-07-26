# tpt-syntaxis-dashboard

Web dashboard for human review of discovered theorems — built with axum + HTMX (no JS framework).

## Overview

`tpt-syntaxis-dashboard` provides the human-in-the-loop review gate before any discovered theorem gets published. It displays theorem statements, minimized proofs, significance ratings, coverage stats, and accepts/rejects/flags discoveries for submission.

## Features

- **Theorem listing** with significance badges (color-coded)
- **Theorem detail** with statement, proof, minimization, and diff views
- **Tactic profiling** — timing breakdown per tactic step
- **Proof tree visualization** — ASCII proof tree rendering
- **Tactic recommendations** — suggested tactics from similar theorems
- **Coverage dashboard** — Mathlib coverage stats and sorry hotspots
- **Accept / Reject / Flag** actions for review workflow

## Routes

| Route | Handler | Description |
|-------|---------|-------------|
| `GET /` | `index` | Stats cards + theorem list |
| `GET /theorems` | `theorems` | Full theorem listing |
| `GET /theorems/:id` | `theorem_detail` | Statement, proof, minimization, diff |
| `GET /theorems/:id/accept` | `accept_theorem` | Mark as accepted |
| `GET /theorems/:id/reject` | `reject_theorem` | Mark as rejected |
| `GET /theorems/:id/flag` | `flag_for_submission` | Flag for Mathlib PR |
| `GET /theorems/:id/minimized` | `minimized_proof` | Live proof minimization |
| `GET /theorems/:id/diff` | `mathlib_diff` | Diff against Mathlib |
| `GET /theorems/:id/profile` | `theorem_profile` | Tactic timing breakdown |
| `GET /theorems/:id/tree` | `proof_tree` | ASCII proof tree |
| `GET /theorems/:id/suggest` | `tactic_suggestions` | Recommended tactics |
| `GET /coverage` | `coverage` | Coverage statistics |
| `GET /stats` | `stats` | Dashboard statistics |

## Quick Start

```bash
cargo run -p tpt-syntaxis-dashboard
# Dashboard at http://127.0.0.1:3000
```

## Tech Stack

- **axum** — Web framework
- **HTMX** — Client-side interactivity (no JavaScript framework)
- **Inline templates** — Dark theme with Tailwind-like styling

## License

MIT OR Apache-2.0
