# Candidate search log

Purpose: record every topic already checked, so the search does not cover the same ground twice.
Each entry gives the Mathlib check (grep of `.lake/packages/mathlib/Mathlib`, pinned v4.12.0) and a status.
Grep is not exhaustive. A maintainer must still confirm absence before any PR.

Ratings are my own judgement, not a maintainer's.

## Count

| Rating | Count | Target |
|--------|-------|--------|
| Strong (compiled, no sorry, absent from Mathlib) | 18 | 50 |
| Medium (compiled, no sorry, absent from Mathlib) | 2 | — |
| Medium (compiled, no sorry, absent from Mathlib) | 1 | — |

Strong so far: Rédei (tournament Hamiltonian path), infinite Ramsey for pairs, Descartes' rule of signs, Dilworth, König, Lovász Local Lemma (symmetric, finite weighted-space form), Sylvester–Gallai, Cayley's formula (labelled trees = n^(n-2)), Euler's distinct-parts = odd-parts theorem (multiplicity-function form), finite Schur theorem (x = y allowed).

## Covered: candidate files exist

| Topic | File | Rating | Date |
|-------|------|--------|------|
| Finite Erdős–Szekeres | `erdos_szekeres.lean` | Medium | 2026-12-18 |
| Finite two-colour Ramsey | `ramsey_finite.lean` | Medium | 2026-12-18 |
| Mirsky | `mirsky.lean` | Medium | 2026-12-18 |
| Nesbitt | `harder.lean` | Low | 2026-12-18 |
| Schur t=1 | `harder.lean` | Low | 2026-12-18 |
| Rédei | `redei.lean` | Strong | 2026-12-18 |
| Primes ≡ 3 mod 4 | `primes_mod4.lean` | Medium | 2026-12-18 |
| Block divisibility | `block_divisible.lean` | Low | 2026-12-18 |
| Ceva | `ceva.lean` | Medium | 2026-12-18 |
| Menelaus | `menelaus.lean` | Medium | 2026-12-18 |
| Desargues | `desargues.lean` | Medium–Strong | 2026-12-18 |
| Infinite Ramsey (pairs) | `infinite_ramsey.lean` | Strong | 2026-12-18 |
| Descartes' rule of signs | `descartes.lean` | Strong | 2026-12-18 |
| Pappus (normal form) | `pappus.lean` | Medium | 2026-12-18 |
| Dilworth | `dilworth.lean` | Strong | 2026-12-18 |
| König | `konig.lean` | Strong | 2026-12-18 |
| Pick's theorem | `pick_theorem.lean` (with `pick_segment.lean`, `pick_boundary.lean`) | Medium (not yet rated for PR) | 2026-12-19 |
| Lovász Local Lemma (symmetric) | `lovasz_local_lemma.lean` | Strong (formulation caveat: finite weighted space, independence stated for complement-intersections) | 2026-12-19 |
| Sylvester–Gallai | `sylvester_gallai.lean` | Strong (statement: finite point set in ℝ² not all collinear has an ordinary line; proof by Kelly's minimal-distance argument, squared distances, no square roots) | 2026-12-19 |

## Parked (do not resume without a decision)

| Topic | Status | Reason |
|-------|--------|--------|
| Erdős–Gallai sufficiency | Parked | User chose option 2. Necessity half is partial (`erdos_gallai_partial.md`). |
| C6 `pie.lean` | Parked, no PR | User: skip anything in doubt about PR fit. |

## Already in Mathlib (checked, do not pursue)

| Topic | Mathlib location (grep hit) |
|-------|-----------------------------|
| Turán's theorem | `Combinatorics/SimpleGraph/Turan.lean` |
| Eulerian trails | `Combinatorics/SimpleGraph/Trails.lean` |
| Hamiltonian graphs | `Combinatorics/SimpleGraph/Hamiltonian.lean` |
| Sperner / LYM | `Combinatorics/SetFamily/LYM.lean` |
| Cauchy–Davenport | `Combinatorics/SetFamily/CauchyDavenport.lean` |
| Hindman | `Combinatorics/Hindman.lean` |
| Hales–Jewett / van der Waerden-type | `Combinatorics/HalesJewett.lean` |
| Erdős–Ginzburg–Ziv | `Combinatorics/Additive/ErdosGinzburgZiv.lean` |
| Frobenius number | `NumberTheory/FrobeniusNumber.lean` |
| Catalan numbers | `Combinatorics/Enumerative/Catalan.lean` |
| Lucas' theorem | `Data/Nat/Choose/Lucas.lean` |
| Wilson's theorem | `Data/ZMod/Factorial.lean` |
| Hall's marriage theorem | `Combinatorics/Hall/*` (used by Dilworth and König) |
| Erdős–Szekeres (infinite) | `Order/OrderIsoNat.lean` |
| Stirling (asymptotic only) | `Analysis/SpecialFunctions/Stirling.lean` |

Partly in Mathlib, check before pursuing: Erdős–Ko–Rado / Kleitman (`Combinatorics/SetFamily/Intersecting.lean`, `Kleitman.lean`).

## Gaps queued (grep finds nothing)

| Topic | Grep result | My rating (provisional) | Notes |
|-------|-------------|-------------------------|-------|
| Cayley / Prüfer (labelled trees) | "Prufer", "labeled tree": only generic tree hits | Strong | Done: `cayley_formula.lean`. Absent from Mathlib. |
| Kneser's theorem (stabilizer form) | "Kneser": none | Strong, hard | Not done. Proof outline needs e-transform induction with stabilizer bookkeeping; not yet formalised. |
| Kneser-type weak bound | (as above) | Medium | Done: `kneser_weak.lean`, see result section below. |
| Steiner systems | "Steiner system": none | Medium, hard | Existence is hard; weaker results are easy but low value. |
| Euler: distinct parts = odd parts | Mathlib defines `Nat.Partition.odds`, `distincts`, `oddDistincts` (`Combinatorics/Enumerative/Partition.lean`) but has no theorem equating their counts. Checked. | Strong (done: `euler_partition.lean`, both the multiplicity-function form and the `Nat.Partition` form) | Bijection via binary expansion of multiplicities. |
| Finite Schur theorem | "Schur": category hits only (`Schur.lean` in CategoryTheory, Schur complement, Schur-Zassenhaus) | Strong (done: `schur_finite.lean`) | Derived from a k-colour triangle Ramsey lemma by colouring pairs by difference. Note: the statement allows x = y. `ramsey_finite.lean` is 2-colour only and is not used. |
| Stirling numbers (2nd kind) recurrence | "Stirling": asymptotic only | Medium (done: `surjection_recurrence.lean`) | Proved surj(n+1,m+1) = (m+1)(surj(n,m+1)+surj(n,m)) for surjections, counted with `Nat.card`. No Stirling-2 or Bell numbers in Mathlib (grep only). Compiles, exit 0, no sorry, standard axioms. |
| Bell numbers | "Bell number": none | Low | Follows from Stirling recurrence; not started. |

## Excluded (checked, rejected)

| Topic | Reason |
|-------|--------|
| Frobenius coin for two coins | Already in Mathlib (`FrobeniusNumber.lean`). |
| Eulerian circuit characterisation | Mathlib has `IsEulerian` (`Trails.lean`). |

## Method
1. Pick a topic. 2. Grep Mathlib for its name and key terms. 3. Record the result here before writing Lean.
4. Write the candidate, compile with `lake env lean`, check `sorry` and axioms. 5. Add a row to the covered table.

## In progress (not yet a candidate)

| Topic | Status | Next step |
|-------|--------|-----------|
| Cayley's formula: labelled trees on n vertices = n^(n-2) | `data/candidates/cayley_formula.lean` | Strong. Proved: `CayleyPrufer.cayley_formula` (Prüfer code on subsets: encode by repeatedly deleting the smallest leaf, decode by attaching; enc∘dec and dec∘enc are identities; counting via `Nat.card_fun`). Compiles with exit 0, no sorry, axioms propext, Classical.choice, Quot.sound. Only unused-variable linter warnings. Mathlib has no labelled-tree count. Sub-lemmas reused: attach-a-leaf, leaf deletion, leaf existence (via induced subgraph). |

### Cayley: revised plan (2026-12-19)
- Representation: trees on a subset S of `Fin n`, as graphs `G : SimpleGraph (Fin n)` with all edges inside S and induced subgraph on S a tree. Leaf removal shrinks S, so no type changes between steps. Final statement is S = univ.
- Count to prove: for |S| = m ≥ 1, the number of such trees on S is m^(m-2) (for m=1 it is 1, m=2 it is 1).
- Steps: (a) degree-occurrence lemma: in the Prüfer code of T, each vertex v occurs deg_T(v) − 1 times; (b) minimal-leaf decoding; (c) encode/decode inverse; (d) counting via Finset.card of the image of sequences.
- Status: leaf existence, induced acyclicity, and leaf removal are done (see rows above). Steps (a)–(d) are not started.

## Euler distinct/odd partitions: result (2026-12-20)

File `data/candidates/euler_partition.lean`, namespace `EulerPartition`. Partitions are multiplicity functions `ℕ → ℕ`. `ODDS n` = partitions of n into odd parts; `DISTS n` = partitions of n into distinct parts. Main result `euler_partition n : Nonempty (ODDS n ≃ DISTS n)`. Compiles, exit 0, no sorry, axioms propext, Classical.choice, Quot.sound. Map: each odd part m with multiplicity c is replaced by parts m·2^j for each binary digit j of c. Inverse: sum the powers of two. Also proved: `EulerPartition.euler_partition_mathlib`, the same statement for Mathlib's `Nat.Partition` with predicates `∀ i ∈ parts, ¬Even i` and `parts.Nodup`, which are the definitions behind `odds` and `distincts`. Compiles, exit 0, no sorry, same standard axioms.

## Surjection recurrence: result (2026-12-20)

File `data/candidates/surjection_recurrence.lean`, namespace `SurjRec`. `surjN n m := Nat.card {f : Fin n → Fin m // Surjective f}`. Main result `SurjRec.surj_rec n m : surjN (n+1) (m+1) = (m+1) * (surjN n (m+1) + surjN n m)`. Proof: split a surjection on Fin (n+1) by its last value a, and by whether a is hit by the first n values. Compiles, exit 0, no sorry, axioms propext, Classical.choice, Quot.sound. Rating is my own judgement: Medium, since it is elementary and the Stirling-2 recurrence is missing from Mathlib, but the result is small. Grep-based check only; a maintainer must confirm absence.

## Finite Schur theorem: result (2026-12-20)

File `data/candidates/schur_finite.lean`, namespace `SchurFinite`. Main result `SchurFinite.schur_finite (k) : ∃ N, ∀ f : ℕ → Fin k, ∃ x y z ∈ [1, N], x + y = z ∧ f x = f y ∧ f y = f z`. Proof: a k-colour Ramsey lemma for triangles (`tri`, by induction on k: pick the least vertex, pigeonhole on its neighbours' colours, either a triangle in that colour or recurse with one fewer colour), then colour pairs i < j by f(j − i). Compiles, exit 0, no sorry, axioms propext, Classical.choice, Quot.sound. Limitation: x = y is allowed, so the distinct-summand version is not proved here. Rating is my own judgement. The Mathlib check is a grep only.

## Euler pentagonal number theorem: in progress (2026-12-20)

Target: signed count of finite sets of positive integers with sum n, sign (-1)^|S|, equals the pentagonal coefficient c(n). Mathlib: "pentagonal" has no hits (absent).

Step 1 (checked by hand, not yet in Lean): split/merge bijection between
- A1 = {S : 1 ∉ S, min S ≥ 3}, and
- B1 = {S : 1 ∈ S, |S| ≥ 2, second-smallest b with b+1 ∉ S}.
Map: S ↦ S − a + 1 + (a−1) where a = min S. Inverse: take the second-smallest b, replace {1, b} by {b+1}. Sum preserved, size changes by one, so the sign reverses. These pairs cancel.

Leftover L (not yet cancelled): ∅; {1}; sets with min 2 and 1 ∉ S; sets with 1 ∈ S whose second element b has b+1 ∈ S.

Open: a cancelling rule for L. Sample n = 8: {1,3,4} (sign −) and {2,6} (sign +) must cancel, and the pattern {1,2,3} ↔ {2,4} at n = 6 does not obviously generalise. Next step: find a rule for L, check it with #eval on small n before formalising.

## Kneser-type bound: result (2026-12-20)

File `data/candidates/kneser_weak.lean`, namespace `KneserWeak`. Main result `KneserWeak.kneser_weak`: for finite nonempty A, B in an abelian group with |A| + |B| ≤ |G|, there is a proper subgroup H with |A| + |B| ≤ |A+B| + |H|. Proof: strong induction on |B| with the Dyson e-transform A(e) = A ∪ (B+e), B(e) = B ∩ (A−e), e = a − b'. Case 1 (A + (b−b') ⊆ A for all b, b'): H is the stabiliser of A. Case 2: the transform keeps |A|+|B| and has |B(e)| < |B|. Compiles, exit 0, no sorry, axioms propext, Classical.choice, Quot.sound.

Limitation: this is the weaker form. Kneser's theorem proper uses the stabiliser K of A+B and states |A+B| ≥ |A+K| + |B+K| − |K|. That is stronger and is still open here. Rating: Medium, my own judgement.

## Kneser stabiliser form: status (2026-12-20)

Statement (Wikipedia, Kneser's theorem, combinatorics): for finite nonempty A, B in an abelian group with |A+B| < |A|+|B| and H = stab(A+B), |A+B| = |A+H| + |B+H| − |H|. Source of the proof: Nathanson, Additive Number Theory: Inverse Problems (1996), pp. 109–132. Not readable from the web tools used here (DeVos notes and arXiv 2407.12253 PDF/HTML not extractable beyond Sections 1–4).

Reductions verified on paper:
- WLOG A and B are H-periodic (replace by A+H, B+H; C and H unchanged).
- Quotienting by H reduces the stabiliser form to the aperiodic core: stab(A+B)=0 ⇒ |A+B| ≥ |A|+|B|−1.
- Core Case 1 (A+(b−b') = A for all b, b') is impossible when stab = 0 and |B| ≥ 2.

Where the naive induction breaks: Dyson transform gives (A',B') with |B'| < |B| and C' ⊆ C, but C' may be periodic with stabiliser K' ≠ 0. Then the induction only gives |C'| ≥ |A'|+|B'|−|K'|, which is not enough for −1. The fix needs the minimal-Dyson-triple / elementary-pair argument from Nathanson, which I have not reconstructed.

Status: stabiliser form NOT formalised. Weak form (kneser_weak.lean) is done.

## Multicolour Ramsey for triangles: result (2026-12-20)

File `data/candidates/ramsey_triangle_multicolour.lean`, namespace `RamseyTriangle`. Main result `RamseyTriangle.ramsey_triangle_multicolour (k) : ∃ N, ∀ c : ℕ → ℕ → Fin k, ∃ x < y < z < N with c x y = c x z = c y z`. Uses the same `tri` induction as `schur_finite.lean`, now stated as its own theorem. Compiles, exit 0, no sorry, axioms propext, Classical.choice, Quot.sound. Mathlib grep for "Ramsey": only HalesJewett/Hindman comments; no triangle Ramsey. Distinct from `ramsey_finite.lean` (two colours, cliques of arbitrary size). Rating: Strong, my own judgement.

Checked and rejected this round:
- Mantel's theorem (triangle-free graph has at most n²/4 edges): covered by Mathlib's `SimpleGraph.IsTuranMaximal` (`Combinatorics/SimpleGraph/Turan.lean`), so not new.
- Erdős–Ko–Rado: not in Mathlib (no hits). Candidate for the next pursuit; Katona's cyclic-arc proof is long.

## Erdős–Ko–Rado: status (2026-12-20)

Mathlib: no EKR size bound (`Combinatorics/SetFamily/Intersecting.lean` is the lattice-intersecting API only). Candidate statement: for n ≥ 2k, an intersecting family of k-subsets of an n-set has at most C(n−1, k−1) members.

Plan (Katona): average over the n cyclic orders. Double count pairs (π, arc of π lying in F): each k-set is a cyclic arc of n·k!(n−k)! permutations, and each π has at most k arcs in F. This gives |F| ≤ C(n−1,k−1).

Key lemma (needs a verified proof for general n ≥ 2k): among the n arcs of length k on an n-cycle, a pairwise-intersecting subfamily has at most k members. Checked by hand: n = 2k (antipodal pairs are disjoint, so at most one per pair, giving k); n = 2k+1 (disjointness graph is a single odd cycle, step k, so at most k); k = 2 and small cases. The general case is not yet proved here, so no Lean file exists.

Status: open. The double count is routine in Lean; the circle lemma is the blocker.

## Erdős–Ko–Rado (complete): result (2026-12-20)

File `data/candidates/erdos_ko_rado.lean`, namespace `EKR`. Main result `EKR.ekr (m k) (hk : 1 ≤ k) (hkn : 2k ≤ m+1) (F : Finset (Finset (Fin (m+1)))) (hF : all sets of size k) (hint : pairwise intersecting) : F.card ≤ m.choose (k-1)`. Ground set has n = m+1 points, so the bound is C(n−1, k−1).

Proof: Daykin's argument, not Katona's. Take complements G = {[n] \ A : A ∈ F}, sized n−k. The level-k shadow D of G is disjoint from F (an intersecting pair cannot have one inside the complement of the other). So |F| + |D| ≤ C(n,k). Kruskal–Katona (Mathlib `Finset.iterated_kk`) with a colex initial segment E = {0,…,s−2} ∪ {last} (s = n−k) gives |D| ≥ C(n−1,k)+1 whenever |F| > C(n−1,k−1), contradicting the bound via Pascal.

Compiles, exit 0, no sorry, axioms propext, Classical.choice, Quot.sound. Mathlib has no EKR bound (grep for "Ko.Rado" / "Erdős–Ko–Rado": nothing); it has Kruskal–Katona and the shadow API, which this uses.

The earlier "open" note on Katona's circle lemma is superseded: this proof avoids that lemma.

## Finite van der Waerden: result (2026-12-20)

File `data/candidates/van_der_waerden.lean`, namespace `VdW`. Main result `VdW.vdw (j r) : ∃ N, ∀ c : ℕ → Fin r, ∃ a d, 0 < d ∧ a + j*d < N ∧ ∀ i ≤ j, c (a+i*d) = c a`: a monochromatic progression with j+1 terms.

Proof: finite Hales–Jewett (`Combinatorics.Line.exists_mono_in_high_dimension`, Mathlib) applied to words over Fin 3, coloured by c(sum of letters). A monochromatic combinatorial line has coordinate sums A, A+W, A+2W with W = number of wildcard positions ≥ 1; every sum is at most 2·|ι|, so N = 2|ι|+1 works.

Compiles, exit 0, no sorry, axioms (checked) standard. Mathlib: no finite van der Waerden (only the infinite homothetic-copy theorem `exists_mono_homothetic_copy`). Rating: Strong, my own judgement.

## Multicolour clique Ramsey (general K_m, k colours)

File `data/candidates/ramsey_clique_multicolour.lean`, namespace `RamseyMulti`. Main results:
- `RamseyMulti.ramsey_clique (k m) (hk : 0 < k) : ∃ N, ∀ V c, N ≤ V.card → ∃ i, ∃ S ⊆ V, S.card = m ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → c x y = i`: every k-colouring of the pairs of a large finite set contains a monochromatic K_m.
- `RamseyMulti.ramsey_multi`: the same with a separate clique size per colour (vector `ms`, bound on `∑ ms`).

Proof: induction on the total size. If some colour needs at most one vertex, it is trivial. Otherwise take the least vertex v, pigeonhole its neighbours by the colour of the edge to v, and recurse with that colour's requirement reduced by one; adding v gives the clique.

Relation to the log: this generalises the triangle candidate `ramsey_triangle_multicolour.lean` (fixed size 3, weaker conclusion) and is counted as a new entry because it is a different, general theorem. Mathlib check: no multicolour Ramsey for cliques.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement.

## Finite Erdős–Szekeres (monotone subsequences)

File `data/candidates/erdos_szekeres_finite.lean`, namespace `ErdosSzekeres`. Main result `ErdosSzekeres.erdos_szekeres (a : Fin n → ℝ) (ha : Injective a) (hn : (r-1)*(s-1) < n)`: there is a strictly increasing subsequence of length r or a strictly decreasing one of length s.

Mathlib check: `Order/OrderIsoNat.lean` contains only the infinitary Erdős–Szekeres (inside a proof of a different statement); no finite version.

Proof: for each position i, `incLen a i` is the longest increasing chain ending at i (a max over a powerset filter), and `incLen (-a) i` the longest decreasing one. Two positions i<j with a i < a j get different increasing labels, and with a j < a i different decreasing labels, so i ↦ (inc, dec) is injective into [1,r-1]×[1,s-1]; pigeonhole gives n ≤ (r-1)(s-1).

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement.

## Mirsky's theorem (dual of Dilworth, height partition)

File `data/candidates/mirsky_theorem.lean`, namespace `Mirsky`. Main result `Mirsky.mirsky (r) (hirr : irreflexive) (htr : transitive) (k) (hk : every chain has ≤ k elements) : ∃ f : α → ℕ, (∀ x, f x < k) ∧ ∀ x y, r x y → f x < f y`. Each fibre of f is an antichain, so the poset splits into k antichains.

Mathlib check: `grep -i mirsky` over Mathlib: 0 hits. Dilworth is present, Mirsky is not.

Proof: `hgt r x` is the longest chain whose maximum is x (max over a powerset filter). If r x y then hgt x < hgt y (extend a longest chain for x by y). Take f = hgt − 1, which lies in [0, k).

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement.

## Ceva's theorem (coordinates, both directions)

File `data/candidates/ceva_theorem.lean`, namespace `Ceva`. Main result `Ceva.ceva`: for a triangle with coordinates a, b, c (non-degenerate: `(a1-c1)(b2-c2)-(a2-c2)(b1-c1) ≠ 0`) and cevian feet D = (1-d)B + dC, E = (1-e)C + eA, F = (1-f)A + fB with 0 < d, 0 < e, e < 1 (the hypotheses used), the lines AD, BE, CF are concurrent iff d·e·f = (1-d)(1-e)(1-f). Concurrency is expressed as the existence of a common point with parameters s, t, u.

Mathlib check: grep for "Ceva", "Menelaus", "Pappus" returns 0 hits.

Proof: a common point gives three barycentric expressions; non-degeneracy forces the coefficients to agree (a 2×2 determinant argument), so s, t, u satisfy six scalar equations. Eliminating s and u gives d(1-f+fe) = (1-f)(1-e+de), equivalent to the Ceva identity. The converse uses s = (1-e)/(1-e+de), t = d/(1-e+de), u = 1 - t(1-e).

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement.

## Menelaus' theorem (coordinates, collinearity as a common line)

File `data/candidates/menelaus_theorem.lean`, namespace `Menelaus`. Main result `Menelaus.menelaus`: for a non-degenerate triangle with D, E, F on BC, CA, AB at parameters d, e, f (D = (1-d)B + dC, E = (1-e)C + eA, F = (1-f)A + fB), the points are collinear iff d·e·f = -((1-d)(1-e)(1-f)). Collinearity is stated as the existence of α, β, γ with (α,β) ≠ 0 and αx+βy = γ at each of D, E, F. No parameter restrictions are needed.

Mathlib check: grep for "Menelaus" returns 0 hits.

Proof: the signed area of DEF equals K·[ABC] with K = 1-d-e-f+de+df+ef, a polynomial identity (`ring`). Zero area is equivalent to collinearity, by two short lemmas: a common line forces zero cross product (`cross_zero_of_normal`), and zero cross product gives a normal vector (`exists_normal`). Also K = de f + (1-d)(1-e)(1-f), which gives the stated form.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement.
