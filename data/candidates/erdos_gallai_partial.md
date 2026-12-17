# Erdős–Gallai sufficiency: partial lemma for the Havel–Hakimi step (work in progress)

Status: NOT a proof. Necessity is formalized in `erdos_gallai.lean`. Sufficiency is open.

## Setup
Vertices `W = {v} ∪ V`, sorted degrees `d_0 = m ≥ d_1 ≥ … ≥ d_{n-1}`, even sum, and the all-subsets
Erdős–Gallai inequality (EG) holds. `N = {1..m}`, `R = {m+1..n-1}`. Reduced degrees on `V`:
`e_j = d_j - 1` for `j ∈ N`, `e_j = d_j` for `j ∈ R`.

For `T ⊆ V` with `|T| = k`, define `Φ(T) = k(k-1) + Σ_{j∈V∖T} min(e_j,k) − Σ_{j∈T} e_j`.
We need `Φ(T) ≥ 0` (this is the Erdős–Gallai inequality for `e`).

Reduction (checked for n ≤ 6): the minimum of Φ over sets of size k is attained at
`T(a,b) = {1..a} ∪ {m+1..m+b}` with `a + b = k`.

## Two identities
Let `slack(S) = |S|(|S|-1) + Σ_{j∉S} min(d_j,|S|) − Σ_{j∈S} d_j ≥ 0` (this is EG for S).
Let `A = a − min(m,k) − #{j ∈ (a,m] : d_j ≤ k}` and `c = #{j ∈ (m+b, n-1] : d_j ≥ k+1}`.

- (I)  `Φ(T(a,b)) = slack(T(a,b)) + A`  — formalized as `EGIdent.identI`
- (II) `Φ(T(a,b)) = slack({0} ∪ T(a,b)) − 2b − c`  — formalized as `EGIdent.identII`

Proof sketch: each is a direct term comparison, using `min(d_j,k) − min(d_j−1,k) = [d_j ≤ k]`
and `min(d_j−1,k) − min(d_j,k+1) = −1` for `d_j ≥ 1`.

## Partial lemma (formalized as `EGIdent.partial_lemma`, 0 sorry, standard axioms)
`Φ(T(a,b)) ≥ 0` whenever `A ≥ 0`, or whenever `b = 0` and `c = 0`.

## Gap
The case `A < 0` and `b > 0` (or `b = 0`, `c > 0`) is NOT covered. The numerical check shows
these cases still satisfy `Φ ≥ 0`, but no proof is known.

## Numerical check
Script: `data/candidates/erdos_gallai_check.lean` (run with `lake env lean`). Output
(n: tested triples (d,a,b), identity (I) failures, identity (II) failures, Φ<0 failures, uncovered by partial lemma):

| n | tested | (I) fails | (II) fails | Φ<0 | uncovered |
|---|--------|-----------|------------|-----|-----------|
| 3 | 10     | 0 | 0 | 0 | 1 |
| 4 | 52     | 0 | 0 | 0 | 12 |
| 5 | 214    | 0 | 0 | 0 | 64 |
| 6 | 950    | 0 | 0 | 0 | 344 |
| 7 | 3994   | 0 | 0 | 0 | 1607 |
| 8 | 17208  | 0 | 0 | 0 | 7512 |

The check covers sorted sequences with values ≤ n−1, even sum, EG satisfied, and m ≥ 1. The identities
are now proved in Lean (`data/candidates/erdos_gallai_identities.lean`, 0 sorry, standard axioms). The
partial lemma built on them is also proved there.

## Status (end of session)
- Proved in Lean (0 sorry, standard axioms): necessity (`erdos_gallai.lean`, `degree_sum_le`); identities I and II and the partial lemma (`erdos_gallai_identities.lean`).
- Open: the uncovered case (A < 0 with b > 0, or b = 0 with c > 0), and hence Erdős–Gallai sufficiency.
- Not a candidate. Next step, if resumed: obtain a readable copy of Tripathi–Venugopalan–West (2010) or Choudum (1986) and formalize their reduction lemma.
