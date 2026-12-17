# Submission candidate set (status: NOT ready to submit)

Source: `SUBMISSION_SET.lean` (compiles with `lake env lean`, no `sorry`).
Screen: each statement was run through `exact?`; none was closed by one Mathlib lemma. That is **not** proof that Mathlib lacks it.

**Count: 19 main results** (plus helper `schur_ordered`). The target was 20; I did not find a 20th that holds up.

**Parked, not in this set:** inclusion/exclusion (`data/candidates/pie.lean`). Excluded because you said to skip a PR when in doubt.

## Risk key
- **High**: very likely a special case of a Mathlib lemma or too elementary for Mathlib. Expect rejection.
- **Medium**: a textbook result that Mathlib may already have in another form. Check first.
- **Low**: a substantive result. Still needs a maintainer's confirmation.

## Results

| # | Name | Statement | Risk | Note |
|---|------|-----------|------|------|
| 1 | `nesbitt` | Nesbitt's inequality for positive reals | Low | Substantive textbook result. Strongest candidate. |
| 2 | `schur_deg1` | Schur's inequality, t = 1 | Low | Substantive. Uses helper `schur_ordered`. |
| 3 | `c_odd_sum` | Sum of the first n odd numbers is n² | High | Elementary; likely covered by Mathlib's power-sum lemmas. |
| 4 | `c_sum_sq` | 6·Σi² = n(n+1)(2n+1) | High | Special case of `sum_range_pow` (Bernoulli). |
| 5 | `c_fib_sum` | Σ fib(i) + 1 = fib(n+1) | Medium | Standard Fibonacci identity. |
| 6 | `c_six_dvd` | 6 ∣ n³ − n over ℤ | High | Elementary divisibility. |
| 7 | `c_cassini` | Cassini's identity | Medium | Classical; check Mathlib's Fibonacci files. |
| 8 | `c_sum_sq_choose` | Σ C(n,k)² = C(2n,n) | Medium | Follows from Vandermonde (`Nat.add_choose_eq`). |
| 9 | `c_weighted_choose` | 2·Σ k·C(n,k) = n·2ⁿ | Medium | Check Mathlib's binomial-sum files. |
| 10 | `c_sum_three_sq` | (a+b+c)² ≤ 3(a²+b²+c²) | High | Elementary; likely a `nlinarith` one-liner in practice. |
| 11 | `c_ratio_ge_two` | a/b + b/a ≥ 2 for positive reals | High | Elementary AM-GM special case. |
| 12 | `c_nicomachus` | Σ i³ = (Σ i)² | Medium | Classical; instance of a general power-sum identity. |
| 13 | `c_three_sum_prod` | 3·Σ i(i+1) = n(n+1)(n+2) | High | Power-sum type. |
| 14 | `c_three_sum_odd_sq` | 3·Σ (2i+1)² = n(2n−1)(2n+1) | High | Power-sum type. |
| 15 | `c_thirty_sum_fourth` | 30·Σ i⁴ = n(n+1)(2n+1)(3n²+3n−1) | High | Special case of `sum_range_pow`. |
| 16 | `c_telescope_recip` | Σ 1/((i+1)(i+2)) = 1 − 1/(n+1) | Medium | Telescoping sum. |
| 17 | `c_sum_recip_product` | (a+b)(1/a+1/b) ≥ 4 | High | Elementary AM-GM consequence. |
| 18 | `c_fourth_power_ineq` | a³b + ab³ ≤ a⁴ + b⁴ | High | Elementary; holds for all reals. |
| 19 | `c_four_triple_product` | 4·Σ i(i+1)(i+2) = n(n+1)(n+2)(n+3) | High | Power-sum type. |

## Removed during assembly
- `c_hm_le_gm` (two-variable harmonic–geometric mean): Mathlib has `harm_mean_le_geom_mean` (`Analysis/MeanInequalities.lean`), which covers it.
- `c_two_pow_ge` (n + 1 ≤ 2ⁿ): Mathlib has `Nat.lt_two_pow`.

## Recommendation
Do not submit this set. Most results are high risk, and the power-sum and elementary-inequality items are unlikely to be accepted.

The only results I'd put in front of a maintainer are #1 and #2 (Nesbitt and Schur). Even those need a stronger absence check than `exact?`, such as a search of Mathlib's inequality files and a question on Zulip.

For a set that could be accepted, the search has to start from Mathlib's own gaps, such as the unformalized entries in `docs/100.yaml`, not from textbook identities.
