# Strong candidates (supersedes the 19-result list in SUBMISSION_SET.md)

All files compile with `lake env lean` on the pinned Mathlib (v4.12.0), contain no `sorry`, and depend only on `propext`, `Classical.choice`, `Quot.sound`.

Mathlib checks: `exact?` on each statement finds no proof, and grep of `.lake/packages/mathlib/Mathlib` finds no formalization. Grep is not exhaustive, and a maintainer must still confirm absence and value.

| # | Result | File | Theorem(s) | Mathlib check |
|---|--------|------|------------|---------------|
| 1 | Finite Erdős–Szekeres (1935) | `data/candidates/erdos_szekeres.lean` | `erdos_szekeres_finite` | Only the infinite version exists (`exists_increasing_or_nonincreasing_subseq`, `Order/OrderIsoNat.lean`). |
| 2 | Finite two-colour Ramsey theorem | `data/candidates/ramsey_finite.lean` | `ramsey_finite` | No finite Ramsey statement; `docs/100.yaml` lists Ramsey's theorem as unformalized. |
| 3 | Mirsky's theorem (dual of Dilworth) | `data/candidates/mirsky.lean` | `mirsky` | No Mirsky or Dilworth result. |
| 4 | Nesbitt's inequality | `data/candidates/harder.lean` | `nesbitt` | No match. |
| 5 | Schur's inequality, t = 1 | `data/candidates/harder.lean` | `schur_deg1` (uses `schur_ordered`) | No match. |

### Added 2026-12-18

| # | Result | File | Theorem | Mathlib check | Value |
|---|--------|------|---------|---------------|-------|
| 6 | Rédei's theorem: every tournament has a Hamiltonian path | `data/candidates/redei.lean` | `redei` | No tournament theory in Mathlib; `exact?` finds no proof. | Strong |
| 7 | Infinitely many primes ≡ 3 (mod 4) | `data/candidates/primes_mod4.lean` | `primes_mod_four_infinite` | Mathlib has primes ≡ 1 (mod k) only; `exact?` finds no proof. | Medium (may follow from Dirichlet's theorem once Mathlib has it) |
| 8 | Consecutive block sum divisible by n | `data/candidates/block_divisible.lean` | `consecutive_block_divisible` | `exact?` finds no proof. | Low (olympiad-level lemma) |

Redei is stated for any relation total on distinct vertices. A tournament is the case with exactly one arc per pair, and the proof does not use exclusivity.

Still open from the search: Dirac and Ore (Hamiltonian cycles), Brooks, Menger, Cayley's formula, Erdős–Ko–Rado, and the Stirling/Bell numbers. None has a Mathlib formalization in the grep, but each is a larger project.

## Consolidated ratings (2026-12-18)

These ratings are my own judgement, not a maintainer's. Mathlib checks are grep and `exact?` only.

| # | Result | Rating | Reason |
|---|--------|--------|--------|
| 1 | Finite Erdős–Szekeres | Medium | Classical and absent in finite form; the proof is short and combinatorial. |
| 2 | Finite two-colour Ramsey | Medium | Classical; the bound is existential, not explicit. |
| 3 | Mirsky | Medium | Short, dual of Dilworth; easy to read. |
| 4 | Nesbitt | Low | Textbook inequality; of little interest to Mathlib. |
| 5 | Schur, t = 1 | Low | Textbook inequality. |
| 6 | Rédei | Strong | Classical, absent from Mathlib. |
| 7 | Primes ≡ 3 (mod 4) | Medium | Elementary and classical. Mathlib has primes ≡ 1 (mod k) (`PrimesCongruentOne.lean`) but no general Dirichlet theorem in this version. |
| 8 | Block divisibility | Low | Olympiad-level lemma. |
| C13 | Ceva | Medium | Coordinate-specific statement. |
| C14 | Menelaus | Medium | Coordinate-specific; submit with Ceva. |
| C15 | Desargues | Medium–Strong | Coordinate form; a maintainer would likely ask for a projective version. |
| C16 | Infinite Ramsey for pairs | Strong | On Wiedijk's list; general statement. |
| C17 | Descartes' rule of signs | Strong | Full multiplicity form. |
| C18 | Pappus (normal form) | Medium | Normal coordinates only. |
| C19 | Dilworth | Strong | Full finite form, absent from Mathlib. |
| C20 | König | Strong | Relation-based form; a restatement risk in the graph library. |

Excluded: Erdős–Gallai sufficiency (open, see `erdos_gallai_partial.md`). The necessity half is a partial result, not a candidate.

## Statement notes
- **Erdős–Szekeres:** `N = (r-1)(s-1)+1` distinct reals indexed by `Fin N`. Conclusion: an increasing subsequence of length at least `r`, or a decreasing one of length at least `s`. Subsequences are lists read earliest-first.
- **Ramsey:** colourings `c i j` are read only for `i < j`. For all `k l` there is `N` such that every colouring of `range N` has a red `k`-clique or a blue `l`-clique. The proof uses the bound `rf k l` from a recursion. This is an existence statement, not an explicit bound.
- **Mirsky:** the hypothesis bounds the length of chains in a partial order by `k`. The conclusion is a labelling into `k` levels, strictly increasing along `<`, so each level is an antichain.
- **Nesbitt and Schur:** textbook inequalities. Substantive, but less novel than the three above.

## Before any PR
1. Place each result in its Mathlib module and follow Mathlib naming and docstring style.
2. Ask on Zulip whether maintainers want each result. Do not submit without that check.
3. Remove the `c_*` results from the weak set; they are not part of this submission.

## Added 2026-12-18: Ceva's theorem (C13)
- File: `data/candidates/ceva.lean`. Mathlib has no Ceva or Menelaus result (grep: no matches).
- `ceva_coef_zero`: affine independence in ℝ × ℝ (nonzero determinant) forces a linear relation with coefficients summing to zero to be trivial.
- `ceva_concurrent_iff`: for points on the open sides with parameters `d, e, f ∈ (0,1)`, the three cevians are concurrent iff `(1-d)(1-e)(1-f) = d e f`.
- Compiles, no `sorry`, standard axioms only. Two unused hypotheses (`hd`, `he`, `he'`) remain as linter warnings in the forward direction.
- Rating: Medium. It is a standard textbook result, the statement is coordinate-specific, and it would need reformulation for Mathlib's affine geometry API before any PR.

## Added 2026-12-18: Menelaus' theorem (C14)
- File: `data/candidates/menelaus.lean`. Mathlib has no Menelaus result (grep: no matches).
- `menelaus_collinear_iff`: for a non-degenerate triangle in ℝ × ℝ with D, E, F on lines BC, CA, AB (parameters unrestricted), the points are collinear iff `d e f + (1-d)(1-e)(1-f) = 0`. Collinearity is stated as a vanishing determinant.
- Compiles, no `sorry`, standard axioms only.
- Rating: Medium, for the same reasons as Ceva. Ceva and Menelaus are better submitted together, since they share the coordinate setup.

## Added 2026-12-18: Desargues' theorem (C15)
- File: `data/candidates/desargues.lean`. Mathlib has no Desargues result (grep: no matches).
- `desargues`: triangles ABC and A'B'C' with A' = O + t(A-O), B' = O + u(B-O), C' = O + v(C-O) are perspective from O. The intersections X = AB ∩ A'B', Y = BC ∩ B'C', Z = CA ∩ C'A' are collinear. Non-degeneracy hypotheses: O is off the three lines through pairs of the triangle, and `t, u, v` are pairwise distinct so the corresponding lines are not parallel.
- Proof: each intersection's barycentric coefficients are forced by the two parameterizations (`desargues_step`, via `coeff_zero_of_det`). The collinearity determinant then factors as the triangle's determinant times the Menelaus-type expression, which vanishes.
- Compiles, no `sorry`, standard axioms only (see check below).
- Rating: Medium–Strong. It is a classical theorem with no Mathlib formalization, but the coordinate form is less general than Mathlib's projective setting, so a maintainer would likely ask for a projective or affine-space version.

## Added 2026-12-18: Infinite Ramsey theorem for pairs (C16)
- File: `data/candidates/infinite_ramsey.lean`. Listed as unformalized in Wiedijk's 100 (`docs/100.yaml`: "Ramsey's Theorem"). No infinite pair-colouring Ramsey statement in Mathlib.
- `infinite_ramsey_pairs`: every colouring `c : ℕ → ℕ → Bool` has an infinite set `S` and a colour `β` such that all pairs `i < j` in `S` have colour `β`.
- Proof: diagonal refinement. Each step keeps an infinite set, takes its least element as pivot, and refines to the infinite colour class of the pivot. Pigeonhole over `Bool` (`Finite.exists_infinite_fiber`) then picks a stage colour that repeats infinitely often.
- Compiles, no `sorry`, standard axioms only.
- Rating: Strong. It is an open item on the Wiedijk list, the statement is general, and it is not a restatement of an existing Mathlib lemma. The finite version (C-finite Ramsey, earlier entry) is a separate candidate.

## Added 2026-12-18: Descartes' rule of signs (C17)
- File: `data/candidates/descartes.lean`. Mathlib has no Descartes result (grep: no matches). Wiedijk 100 lists it as unformalized.
- `descartes_rule`: for `p ≠ 0` real, `posRootSum p ≤ Vp p`. `posRootSum p` counts positive roots with multiplicity. `Vp p` counts sign changes among the nonzero coefficients.
- Proof: strong induction on the sign-change count. Between consecutive positive roots of `p`, the operator `X·p' - k·p` (with `k` the index of the first sign change) has a root (Rolle on `p/X^k`). Multiplicities drop by at most one (`mult_drop`). At the first sign change the operator lowers the count by exactly one (`sign_step`). With no sign change, the leading coefficient fixes a sign for all x > 0, so there are no positive roots.
- Compiles, no `sorry`, standard axioms only.
- Rating: Strong. It is a classical theorem, absent from Mathlib, and the statement is the full multiplicity form.

## Added 2026-12-18: Pappus' theorem, normal form (C18)
- File: `data/candidates/pappus.lean`. Mathlib has no Pappus result (grep: no matches). Wiedijk 100 lists it as unformalized in the Pascal/Pappus family.
- `pappus_coord`: A, B, C on the x-axis and A', B', C' on the line x = p. Intersections X = AB'∩A'B, Y = BC'∩B'C, Z = CA'∩C'A are collinear. Each intersection is given by its two line equations, and the non-degeneracy hypotheses are that the three 2×2 determinants are nonzero.
- Proof: each intersection is solved explicitly by Cramer's rule, then the collinearity determinant is a rational identity checked by `field_simp; ring`.
- Compiles, no `sorry`, standard axioms only (see check).
- Rating: Medium. It is a classical theorem absent from Mathlib, but the statement is in normal coordinates. A maintainer would want the affine-invariant version in general position, which needs an extra change-of-coordinates lemma.

## Added 2026-12-18: Dilworth's theorem (C19)
- File: `data/candidates/dilworth.lean`. Mathlib has no Dilworth theorem (grep: no matches).
- `dilworth`: for a finite set `S` in a partial order where every antichain inside `S` has at most `w` elements, there is a labelling `g` with values below `w` on `S` such that two elements of `S` with equal labels are comparable. So `S` is covered by `w` chains.
- Proof: Hall's marriage theorem (Mathlib `Finset.all_card_le_biUnion_card_iff_exists_injective`) gives a matching of each element of `S` to a strictly larger element of `S` or to one of `w` dummies. The Hall condition follows from the antichain bound: in any Y ⊆ S, the minimal elements form an antichain of size ≤ w, and the rest lie above something in Y. Each element then follows its matching chain to a dummy endpoint. Two elements with the same endpoint lie on one backward path, so they are comparable.
- Compiles, no `sorry`, standard axioms only (see check).
- Rating: Strong. Classical, absent from Mathlib, and the statement is the full finite form.

## Added 2026-12-18: König's theorem (C20)
- File: `data/candidates/konig.lean`. Theorems: `matching_le_cover` (weak duality) and `konig`, which gives a matching and a vertex cover of equal size for a finite bipartite relation `r : α → β → Prop`.
- Mathlib check: no König theorem (grep for "vertex cover" finds only cardinal and Königsberg hits). Hall's theorem is present and is used in the proof, via `Finset.all_card_le_biUnion_card_iff_exists_injective`.
- Proof: deficiency form of Hall. Extra dummy right vertices absorb the deficiency; the cover is `(univ \ S, N(S))` for a set `S` attaining the maximum deficiency.
- Status: 0 sorry, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- Rating: Strong for the statement; it is a classical result, but the relation-based form is a restatement and not in graph-library style.
