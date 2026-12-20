# Candidate search log

Purpose: record every topic already checked, so the search does not cover the same ground twice.
Each entry gives the Mathlib check (grep of `.lake/packages/mathlib/Mathlib`, pinned v4.12.0) and a status.
Grep is not exhaustive. A maintainer must still confirm absence before any PR.

Ratings are my own judgement, not a maintainer's.

## Count

| Rating | Count | Target |
|--------|-------|--------|
| Strong (compiled, no sorry, absent from Mathlib) | 37 | 50 |
| Medium (compiled, no sorry, absent from Mathlib) | 20 | — |
| Medium (compiled, no sorry, absent from Mathlib) | 1 | — |

Strong so far: Rédei (tournament Hamiltonian path), infinite Ramsey for pairs, Descartes' rule of signs, Dilworth, König, Lovász Local Lemma (symmetric, finite weighted-space form), Sylvester–Gallai, Cayley's formula (labelled trees = n^(n-2)), Euler's distinct-parts = odd-parts theorem (multiplicity-function form), finite Schur theorem (x = y allowed).

## Covered: candidate files exist

| Topic | File | Rating | Date |
|-------|------|--------|------|
| Finite Erdős–Szekeres | `erdos_szekeres.lean` | Medium | 2026-12-18 |
| Finite two-colour Ramsey | `ramsey_finite.lean` | Medium | 2026-12-18 |
| Mirsky | `mirsky.lean` | Medium | 2026-12-18 |
| Nesbitt | `harder.lean` | Low | 2026-12-18 |
| Schur product theorem (Hadamard product of PSD matrices is PSD) | `schur_product.lean` | Strong (my judgement; uses Mathlib's Gram-form characterisation of PosSemidef) | 2026-12-21 |
| Gauss–Lucas (critical points of a polynomial lie in the convex hull of its roots) | `gauss_lucas.lean` | Strong (my judgement; proof via the reciprocal-sum identity and weights |z−r_i|⁻²) | 2026-12-21 |
| Thue's lemma (pigeonhole form: x ≠ 0, |x|, |y| ≤ √m with m \| a·x − y) | `thue_lemma.lean` | Medium (short pigeonhole argument) | 2026-12-21 |
| Hoffman ratio bound (independent set in a k-regular graph ≤ n(−λ)/(k−λ)) | `hoffman_bound.lean` | Strong (my judgement, with caveat: λ is any Rayleigh lower bound, not the spectrum; λ_min is not constructed) | 2026-12-21 |
| Dirac's theorem (min degree ≥ n/2 ⇒ Hamiltonian; corollary of Ore) | `dirac_hamiltonian.lean` | Medium (one-line corollary of the Ore development in the same file) | 2026-12-21 |
| Schur t=1 | `harder.lean` | Low | 2026-12-18 |
| Nesbitt's inequality (a/(b+c) + b/(c+a) + c/(a+b) ≥ 3/2) | `nesbitt_inequality.lean` | Medium (short elementary inequality) | 2026-12-21 |
| Schur product theorem (Hadamard product of PSD matrices is PSD) | `schur_product.lean` | Strong (my judgement; uses Mathlib's Gram-form characterisation of PosSemidef) | 2026-12-21 |
| Gauss–Lucas (critical points of a polynomial lie in the convex hull of its roots) | `gauss_lucas.lean` | Strong (my judgement; proof via the reciprocal-sum identity and weights |z−r_i|⁻²) | 2026-12-21 |
| Thue's lemma (pigeonhole form: x ≠ 0, |x|, |y| ≤ √m with m \| a·x − y) | `thue_lemma.lean` | Medium (short pigeonhole argument) | 2026-12-21 |
| Hoffman ratio bound (independent set in a k-regular graph ≤ n(−λ)/(k−λ)) | `hoffman_bound.lean` | Strong (my judgement, with caveat: λ is any Rayleigh lower bound, not the spectrum; λ_min is not constructed) | 2026-12-21 |
| Dirac's theorem (min degree ≥ n/2 ⇒ Hamiltonian; corollary of Ore) | `dirac_hamiltonian.lean` | Medium (one-line corollary of the Ore development in the same file) | 2026-12-21 |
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
| Kraft inequality | `kraft_inequality.lean` | Medium | 2026-12-21 |
| Ore's theorem (Hamiltonian cycles) | `ore_hamiltonian.lean` | Strong | 2026-12-21 |
| Erdős lower bound for two-colour Ramsey | `erdos_ramsey_lower.lean` | Medium | 2026-12-21 |
| Kővári–Sós–Turán (counting form) | `kovari_sos_turan_count.lean` | Medium | 2026-12-21 |
| Cauchy–Binet (factorial form over all f) | `cauchy_binet_factorial.lean` | Medium | 2026-12-21 |
| Cauchy–Binet (subset form, standard statement) | `cauchy_binet_subset.lean` | Strong (my judgement; subset form proof is about 200 lines with a fibre and sign argument) | 2026-12-21 |
| Mantel (triangle-free edge bound, 4·E ≤ n²) | `mantel_theorem.lean` | Medium | 2026-12-21 |
| Hamming (sphere-packing) bound | `hamming_bound.lean` | Medium | 2026-12-21 |
| Gallai–Roy (longest directed path) | `gallai_roy.lean` | Medium | 2026-12-21 |
| Ballot theorem (strict, positive prefixes) | `ballot_theorem.lean` | Strong | 2026-12-21 |
| Erdős–Rado sunflower lemma | `sunflower_lemma.lean` | Strong | 2026-12-21 |
| Mycielski (triangle-free, arbitrarily large chromatic number) | `mycielski_theorem.lean` | Strong | 2026-12-21 |
| Gale–Shapley (stable marriage existence) | `stable_marriage.lean` | Strong | 2026-12-21 |
| Caro–Wei (independence number ≥ Σ 1/(d+1)) | `caro_wei.lean` | Medium | 2026-12-21 |
| Matrix-tree theorem (Kirchhoff, spanning-tree count = det of reduced Laplacian) | `matrix_tree.lean` | Strong (my judgement; loopless multigraph form, proved via Cauchy–Binet + leaf-induction for unimodularity) | 2026-12-21 |
| Graham–Pollak (K_n edge-decomposed into t bicliques needs t ≥ n−1) | `graham_pollak.lean` | Strong (my judgement; linear-algebra kernel argument, not a textbook-length proof) | 2026-12-21 |
| Oddtown (odd sets, pairwise even intersections ⇒ m ≤ n) | `oddtown.lean` | Strong (my judgement; linear algebra over GF(2)) | 2026-12-21 |
| Fisher-type inequality (distinct sets, constant pairwise intersection λ>0 ⇒ m ≤ n) | `fisher_intersections.lean` | Strong (my judgement; Gram-matrix rank argument) | 2026-12-21 |
| Pocklington primality criterion (single prime factor q of n−1 with q² > n) | `pocklington.lean` | Strong (my judgement; special case of Pocklington–Lehmer with one prime factor) | 2026-12-21 |
| Schur's inequality (degree one, nonnegative reals) | `schur_inequality.lean` | Medium (short elementary inequality, rated lower than the theorems above) | 2026-12-21 |
| Nesbitt's inequality (a/(b+c) + b/(c+a) + c/(a+b) ≥ 3/2) | `nesbitt_inequality.lean` | Medium (short elementary inequality) | 2026-12-21 |
| Schur product theorem (Hadamard product of PSD matrices is PSD) | `schur_product.lean` | Strong (my judgement; uses Mathlib's Gram-form characterisation of PosSemidef) | 2026-12-21 |
| Gauss–Lucas (critical points of a polynomial lie in the convex hull of its roots) | `gauss_lucas.lean` | Strong (my judgement; proof via the reciprocal-sum identity and weights |z−r_i|⁻²) | 2026-12-21 |
| Thue's lemma (pigeonhole form: x ≠ 0, |x|, |y| ≤ √m with m \| a·x − y) | `thue_lemma.lean` | Medium (short pigeonhole argument) | 2026-12-21 |
| Hoffman ratio bound (independent set in a k-regular graph ≤ n(−λ)/(k−λ)) | `hoffman_bound.lean` | Strong (my judgement, with caveat: λ is any Rayleigh lower bound, not the spectrum; λ_min is not constructed) | 2026-12-21 |
| Dirac's theorem (min degree ≥ n/2 ⇒ Hamiltonian; corollary of Ore) | `dirac_hamiltonian.lean` | Medium (one-line corollary of the Ore development in the same file) | 2026-12-21 |
| Ramsey R(3,3) ≤ 6 (monochromatic triangle in any graph on 6 vertices) | `ramsey_three_three.lean` | Medium (short pigeonhole case split) | 2026-12-21 |
| Hadamard determinant inequality (det M ≤ ∏ M_ii for positive semidefinite real M) | `hadamard_determinant.lean` | Strong (my judgement; Schur-complement induction over Option-indexed matrices, PSD case by a limit ε→0 over M + ε·I) | 2026-12-21 |
| Gale–Ryser theorem (bipartite 0-1 matrix with prescribed row and column sums exists iff Σr = Σc and Σ_{i∈S} r_i ≤ Σ_j min(c_j, |S|)) | `gale_ryser.lean` | Strong (my judgement; full iff; sufficiency by a greedy row step filling the columns with largest remaining sums, induction on rows) | 2026-12-21 |
| Karamata's inequality (majorization: convex f gives Σ f(y_i) ≤ Σ f(x_i) when prefix sums of x dominate those of y) | `karamata.lean` | Strong (my judgement; proof via supporting lines from the left secant supremum and Abel summation) | 2026-12-21 |
| Eneström–Kakeya (outer bound: every zero of Σ a_k z^k with 0 < a_0 ≤ a_1 ≤ … ≤ a_n satisfies |z| ≤ 1) | `enestrom_kakeya.lean` | Medium (short argument: (z−1)p(z) identity and a norm estimate; only the outer bound, not the full annulus) | 2026-12-21 |
| Hermite–Hadamard inequality (convex f on [a,b]: f((a+b)/2) ≤ (1/(b−a))∫_a^b f ≤ (f a + f b)/2) | `hermite_hadamard.lean` | Strong (my judgement; assumes ContinuousOn f [a,b] to get integrability, a hypothesis the textbook statement does not need) | 2026-12-21 |
| Hardy's inequality, ℓ² case (Σ_n B_n² ≤ 4 Σ_n a_n², with B_n = (a_0+…+a_n)/(n+1)) | `hardy_inequality.lean` | Strong (my judgement; elementary telescoping plus AM–GM, but only the p = 2 case with constant 4) | 2026-12-21 |
| Muirhead's inequality, two-variable case (x^{b1}y^{b2}+x^{b2}y^{b1} ≤ x^{a1}y^{a2}+x^{a2}y^{a1} when (a1,a2) majorises (b1,b2), natural exponents, x,y ≥ 0) | `muirhead_two.lean` | Medium (special case n = 2 of Muirhead's inequality; short factorisation argument; general n not formalised) | 2026-12-21 |
| Muirhead's inequality, n variables, real exponents (majorisation form: Σ_σ Π x_i^{b_σi} ≤ Σ_σ Π x_i^{a_σi} when a majorises b) | `muirhead_general.lean` | Strong (my judgement; full theorem with sorting, Robin Hood transfers, convexity of exp, and symmetry of the symmetric sum; no Birkhoff/Rado) | 2026-12-21 |
| Havel–Hakimi theorem (graphicality reduction: a vertex of degree m joined to the top m others, on Option (Fin n), with hub-degree and antitone degrees) | `havel_hakimi.lean` | Strong (my judgement; full iff, with switch argument, no Erdős–Gallai or sorting-based shortcut) | 2026-12-21 |
| Cauchy interlacing (real symmetric, principal submatrix obtained by deleting the last row and column: a_i ≤ b_i ≤ a_{i+1} for ascending eigenvalues) | `cauchy_interlacing.lean` | Strong (my judgement; stated for explicit orthogonal diagonalisations, with a direct Rayleigh-quotient proof via constraint matrices with a zero row; no Courant–Fischer or Mathlib eigenvalue API needed) | 2026-12-21 |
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

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Re-rated Medium (short classical argument), my own judgement.

## Ceva's theorem (coordinates, both directions)

File `data/candidates/ceva_theorem.lean`, namespace `Ceva`. Main result `Ceva.ceva`: for a triangle with coordinates a, b, c (non-degenerate: `(a1-c1)(b2-c2)-(a2-c2)(b1-c1) ≠ 0`) and cevian feet D = (1-d)B + dC, E = (1-e)C + eA, F = (1-f)A + fB with 0 < d, 0 < e, e < 1 (the hypotheses used), the lines AD, BE, CF are concurrent iff d·e·f = (1-d)(1-e)(1-f). Concurrency is expressed as the existence of a common point with parameters s, t, u.

Mathlib check: grep for "Ceva", "Menelaus", "Pappus" returns 0 hits.

Proof: a common point gives three barycentric expressions; non-degeneracy forces the coefficients to agree (a 2×2 determinant argument), so s, t, u satisfy six scalar equations. Eliminating s and u gives d(1-f+fe) = (1-f)(1-e+de), equivalent to the Ceva identity. The converse uses s = (1-e)/(1-e+de), t = d/(1-e+de), u = 1 - t(1-e).

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Re-rated Medium (short classical argument), my own judgement.

## Menelaus' theorem (coordinates, collinearity as a common line)

File `data/candidates/menelaus_theorem.lean`, namespace `Menelaus`. Main result `Menelaus.menelaus`: for a non-degenerate triangle with D, E, F on BC, CA, AB at parameters d, e, f (D = (1-d)B + dC, E = (1-e)C + eA, F = (1-f)A + fB), the points are collinear iff d·e·f = -((1-d)(1-e)(1-f)). Collinearity is stated as the existence of α, β, γ with (α,β) ≠ 0 and αx+βy = γ at each of D, E, F. No parameter restrictions are needed.

Mathlib check: grep for "Menelaus" returns 0 hits.

Proof: the signed area of DEF equals K·[ABC] with K = 1-d-e-f+de+df+ef, a polynomial identity (`ring`). Zero area is equivalent to collinearity, by two short lemmas: a common line forces zero cross product (`cross_zero_of_normal`), and zero cross product gives a normal vector (`exists_normal`). Also K = de f + (1-d)(1-e)(1-f), which gives the stated form.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Re-rated Medium (short classical argument), my own judgement.

## Kraft's inequality (prefix-free binary codes)

File `data/candidates/kraft_inequality.lean`, namespace `Kraft`. Main results:
- `Kraft.kraft (C : Finset (List Bool)) (hpf : prefix-free) : ∑ w ∈ C, (1/2 : ℝ)^w.length ≤ 1`.
- `Kraft.kraft_nat (L) (C) (hpf) (hL : all lengths ≤ L) : ∑ w ∈ C, 2^(L - w.length) ≤ 2^L` (the integer form, used in the proof).

Prefix-free means: u, v ∈ C and u <+: v imply u = v.

Mathlib check: grep for "Kraft" returns 0 hits.

Proof: map pairs (codeword w, tail t of length L − |w|) injectively to words of length L by w ++ t. Injectivity uses prefix-freeness: if w ++ t = w' ++ t', then w and w' are both prefixes of one list, so one is a prefix of the other, hence equal; then the tails agree. Counting the domain gives Σ 2^(L−|w|) ≤ 2^L; dividing by 2^L gives the real form.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Re-rated Medium (short classical argument), my own judgement.

## Ore's theorem (Hamiltonian cycles from a degree-sum condition)

File `data/candidates/ore_hamiltonian.lean`, namespace `OreThm`. Main result `OreThm.ore_theorem (G : SimpleGraph (Fin (k+3))) (hO : OreCond G) : Ham G`, where `OreCond G` says that for distinct non-adjacent u, v, deg u + deg v ≥ k+3 (so n = k+3 ≥ 3 is built in), and `Ham G` says there is a permutation σ of the vertices with σ i adjacent to σ (i+1) for all i (Fin addition wraps, so this is a Hamiltonian cycle).

Mathlib check: `Combinatorics/SimpleGraph/Hamiltonian.lean` has only path and cycle API. No Ore or Dirac theorem (the "Dirac" hits are analytic). Grep for "Ore" theorem names: none.

Proof (three parts):
1. `path_to_ham`: from a Hamiltonian path q 0 = a, …, q (k+2) = b with a, b non-adjacent, Ore's condition gives a Hamiltonian cycle. Pigeonhole: the neighbours of a sit at positions j (with j ≥ 1) and the neighbours of b at positions j−1; the two sets have total size ≥ n and lie in {1..n−1}, so they meet at some j. The cycle is q 0..q (j−1), then q (k+2), …, q j, given as an explicit index formula.
2. `ham_edge`: if G plus the edge uv is Hamiltonian, then either G is Hamiltonian, or the cycle uses uv and rotating it gives a Hamiltonian path in G with non-adjacent endpoints u, v.
3. `ore_ham`: strong induction on the number of non-adjacent pairs. Adding an edge keeps Ore's condition and reduces the count. The complete graph is Hamiltonian via the identity permutation.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement.

## Erdős's lower bound for two-colour Ramsey numbers (counting)

File `data/candidates/erdos_ramsey_lower.lean`, namespace `ErdosLower`. Main result `ErdosLower.erdos_lower (k N) (hk : 2 ≤ k) (hkN : k ≤ N) (h : N.choose k * 2 < 2^(k.choose 2)) : ∃ f : Col N, ∀ S, S.card = k → ¬ IsMonoOn S f`. Here `Col N` is a 2-colouring of the 2-subsets of `Fin N`, and `IsMonoOn S f` says f is constant on the pairs inside S. So a colouring exists with no monochromatic k-set, which gives R(k,k) > N whenever C(N,k)·2 < 2^{C(k,2)}.

Mathlib check: `ramseyNumber` and Ramsey-number bounds: 0 hits. The finite multicolour clique theorem we already have gives upper bounds only.

Proof: union bound over the k-sets S. The colourings constant on the pairs of S number at most 2·2^{C(N,2)−C(k,2)} (restrict to the complement of the pairs of S, plus the common colour). Summing over the C(N,k) sets gives fewer bad colourings than the total 2^{C(N,2)}, so a good colouring exists.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Medium, my own judgement (a single counting argument, comparable in length to Kraft).

## Kővári–Sós–Turán, double-counting form

File `data/candidates/kovari_sos_turan_count.lean`, namespace `KST`. Main result `KST.kst_count (n s t) (G : SimpleGraph (Fin n))` with hypothesis: no K_{s,t} (disjoint A, B with |A|=s, |B|=t, all A–B pairs adjacent). Conclusion: Σ_v C(deg v, s) ≤ (t−1)·C(n,s).

Scope: this is the counting step only. The standard edge bound e(G) ≤ (t−1)^{1/s} n^{2−1/s} + (s−1)n/2 needs an additional convexity argument, which is not included.

Mathlib check: Zarankiewicz and Kővári–Sós–Turán: absent from the grep.

Proof: double-count pairs (v, S) with S an s-subset of N(v). Each s-set S has at most t−1 common neighbours, since t common neighbours would give a forbidden K_{s,t} (a common neighbour cannot lie in S, since there are no loops).

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Medium, my own judgement (short double-counting argument).

## Cauchy–Binet (factorial form, sum over all functions)

File `data/candidates/cauchy_binet_factorial.lean`, namespace `CauchyBinet`. Main result `CauchyBinet.cauchy_binet_factorial (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) : (m! : R) * (A * B).det = ∑ f : Fin m → Fin n, (A.submatrix id f).det * (B.submatrix f id).det`.

Scope: this is the factorial form, summing over all functions f. The usual subset form, Σ over m-subsets S of det(A_S)·det(B_S) with no factor m!, is NOT formalised. Going from one to the other needs a grouping of injective f by image, which I have not done.

Mathlib check: `grep -i "Cauchy.Binet"` over Mathlib: 0 hits.

Proof: Leibniz expansion of both determinants; Σ_f Π_j(·) = Π_j Σ_x (`Finset.prod_univ_sum`); reindexing by permutations (`Equiv.prod_comp`, `Equiv.sum_comp` with right multiplication); the sign is multiplicative, so Σ_{σ,τ} sign(σ)sign(τ) Π_j (AB)(σ j, τ⁻¹ j) = Σ_τ Σ_ρ sign(ρ) Π_k (AB)(ρ k, k) = m!·det(AB).

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Medium, my own judgement (factorial form only).

## Cauchy–Binet (subset form, standard statement)

File `data/candidates/cauchy_binet_subset.lean`, namespace `CauchyBinet`. Main result `CauchyBinet.cauchy_binet [IsDomain R] [CharZero R] (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) : (A * B).det = ∑ f ∈ (univ : Finset (Fin m → Fin n)).filter (fun f => StrictMono f), (A.submatrix id f).det * (B.submatrix f id).det`. The sum runs over strictly monotone f, i.e. over m-subsets of Fin n.

This file also contains the factorial form `cauchy_binet_factorial` (the previous candidate), which is used in the proof. Do not import this file together with `cauchy_binet_factorial.lean`, since both declare the same names.

Mathlib check: `grep -i "Cauchy.Binet"` over Mathlib: 0 hits (done before the factorial form).

Proof: the factorial form gives m!·det(AB) = Σ over all f of D(f), where D(f) = det(A_f)·det(B_f). D is invariant under f ↦ f∘σ (sign squared is 1, so the two sign factors cancel). Each non-injective f gives D(f) = 0 (repeated column). Each injective f has exactly one σ with f∘σ strictly monotone (`Tuple.sort`), so Σ_f D(f) = (1/m!)·Σ_σ Σ_f [f∘σ strictly monotone]·D(f) = (1/m!)·m!·Σ_{f strictly monotone} D(f). Cancel m! (characteristic zero, integral domain).

Compiles, exit 0, no sorry, one hypothesis set `[IsDomain R] [CharZero R]`, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (the subset form is the textbook statement; the proof is longer than the other Medium items).

## Mantel's theorem (triangle-free edge bound)

File `data/candidates/mantel_theorem.lean`, namespace `Mantel`. Main result `Mantel.mantel (n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hT : ∀ u v w, G.Adj u v → G.Adj v w → G.Adj u w → False) : 4 * G.edgeFinset.card ≤ n * n`. The bound is stated without division (4|E| ≤ n², i.e. |E| ≤ n²/4).

Mathlib check: `grep -ril "Mantel"` over Mathlib: 0 hits.

Proof: for an edge uv the neighbourhoods of u and v are disjoint (a common neighbour would be a triangle), so deg u + deg v ≤ n. Summing over ordered adjacent pairs gives 2·Σ deg² ≤ n·Σ deg = 2n|E|. Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`) gives (2|E|)² ≤ n·Σ deg² ≤ n²|E|, hence 4|E| ≤ n² when |E| > 0.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Medium, my own judgement (short classical argument, comparable to KST).

## Hamming (sphere-packing) bound

File `data/candidates/hamming_bound.lean`, namespace `HammingBound`. Main result `HammingBound.hamming_bound (n t) (C : Finset (Fin n → Bool)) (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2*t+1 ≤ hammingDist x y) : C.card * ∑ i ∈ range (t+1), n.choose i ≤ 2^n`.

Mathlib check: `InformationTheory/Hamming.lean` defines `hammingDist` and the triangle inequality, but there is no sphere-packing or Hamming bound (grep for "Hamming" bound and "sphere" returns no counting lemma).

Proof: the radius-t balls around codewords are pairwise disjoint (a common word would give distance ≤ 2t). Each ball has exactly Σ_{i≤t} C(n,i) elements: w ↦ its difference set is a bijection onto subsets of size ≤ t, with inverse D ↦ "flip the coordinates in D". Summing the ball sizes over C gives |C|·Σ ≤ 2ⁿ.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Medium, my own judgement (a standard counting argument, comparable to KST and Mantel).

## Gallai–Roy (longest directed path)

File `data/candidates/gallai_roy.lean`, namespace `GallaiRoy`. Main result `GallaiRoy.gallai_roy {V} (G : SimpleGraph V) (D : V → V → Prop) (hcov : ∀ u v, G.Adj u v → D u v ∨ D v u) (L : ℕ) (hL : ∀ p : List V, p.Chain' D → p.length ≤ L) : G.Colorable L`. Read: if every directed path has at most L vertices, G is L-colourable. Contrapositive: every orientation of G with χ(G) > L has a directed path on L+1 vertices.

Mathlib check: grep for "Gallai", "Roy" and "longest path" colouring: 0 hits. The directed-path library in Mathlib (`List.Chain'`) is used but no Gallai–Roy result.

Proof: for each v, let f(v) be the largest number of vertices of a directed path ending at v (the sup of a bounded nonempty set of ℕ). If D u v then appending v to a longest path ending at u gives f(u)+1 ≤ f(v). So adjacent vertices get different values, and values lie in {1..L}, giving an L-colouring. Note that no acyclicity assumption is needed: a directed cycle would give arbitrarily long chains, which the hypothesis rules out.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). The hypothesis `D ⊆ Adj` was dropped as unused, which makes the statement stronger. Rating: Medium, my own judgement (a classical argument with a short proof).

## Ballot theorem (strict form)

File `data/candidates/ballot_theorem.lean`, namespace `BallotTheorem`. Words are `Fin m → Bool` (true = vote for A). `G m k` counts words of length m with k trues whose every nonempty prefix has strictly more trues than falses (`Ballot`). Main result `BallotTheorem.ballot_count (a b : ℕ) (hab : b ≤ a) : ((a:ℤ)+b) * (G (a+b) a : ℤ) = ((a:ℤ)-b) * ((a+b).choose a : ℤ)`. That is, the count is (a−b)/(a+b)·C(a+b, a), stated without division. For a = b the count is 0 (for a+b ≥ 1).

Mathlib check: `grep -ril ballot` over Mathlib: 0 hits.

Proof: (1) Split on the last letter (`Fin.snocEquiv`). Appending a letter to a ballot word keeps the prefix conditions, and the only new condition is the final balance 2k − (m+1) > 0. This gives G(m+1,k) = G(m,k−1) + G(m,k) when m+1 < 2k, and 0 otherwise. (2) Induction on a+b. With t = a+b−1, the two recursive counts satisfy t·N₁ = (a−b−1)·C₁ and t·N₂ = (a−b+1)·C₂, and Pascal plus the identity a·C₂ = b·C₁ close the step via one integer `linear_combination`. (3) The case b = 0 needs G(a,a) = 1, which follows from the recurrence.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (a classical theorem, not in Mathlib, with a substantive recurrence and binomial argument).

## Erdős–Rado sunflower lemma

File `data/candidates/sunflower_lemma.lean`, namespace `Sunflower`. Main result `Sunflower.sunflower_lemma (p k : ℕ) : ∀ F : Finset (Finset α), (∀ s ∈ F, s.card = k) → k! * (p−1)^k < F.card → ∃ S ⊆ F, S.card = p ∧ ∃ C, ∀ s ∈ S, ∀ t ∈ S, s ≠ t → s ∩ t = C`. A family of more than k!(p−1)^k distinct k-sets contains a sunflower with p petals.

Mathlib check: `grep -ril sunflower` over Mathlib: 0 hits.

Proof (induction on k): take a maximal pairwise-disjoint subfamily M. If |M| ≥ p, p of its members form a sunflower with empty core. Otherwise the union U of M has at most (k+1)(p−1) elements, and every member of F meets U (by maximality). Pigeonhole gives x ∈ U lying in more than k!(p−1)^k members. Remove x from those members to get a family of k-sets, apply the induction hypothesis, and put x back into the petals. The core is then insert x C′.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (a classical theorem, not in Mathlib, with a non-trivial induction and pigeonhole argument).

## Mycielski's theorem (triangle-free graphs of large chromatic number)

File `data/candidates/mycielski_theorem.lean`, namespace `Mycielski`. Main result `Mycielski.mycielski (n : ℕ) : ∃ (V : Type), Finite V ∧ ∃ G : SimpleGraph V, TriFree G ∧ ¬ G.Colorable n`. `TriFree G` says no three pairwise adjacent vertices. The construction is `myc G` on `V ⊕ V ⊕ Unit` (originals, shadows, apex).

Mathlib check: `grep -ril mycielski` over Mathlib: 0 hits.

Proof: (1) `tri_free_myc`: if G is triangle-free, so is M(G) (shadows are pairwise non-adjacent, the apex is adjacent only to shadows, and a triangle through one shadow gives a triangle in G). (2) `myc_colorable`: a proper (k+1)-colouring C of M(G) gives a proper k-colouring of G. Let a be the apex colour; send v to C(v) if C(v) ≠ a, and to C(v') otherwise. This lands in colours ≠ a, and adjacent vertices stay distinct. Relabel the k colours ≠ a to Fin k. (3) Induction on n, starting from the one-vertex graph (not 0-colourable), applying M at each step.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (a classical construction with a non-trivial colouring argument, not in Mathlib).

## Gale–Shapley: stable matching exists

File `data/candidates/stable_marriage.lean`, namespace `StableMarriage`. Main result `StableMarriage.stable_marriage (rm rw : Fin n → Fin n → Fin n) : ∃ μ : Fin n ≃ Fin n, ∀ m w, ¬ (rm m w < rm m (μ m) ∧ rw w m < rw w (μ.symm w))`. `rm m w` is man m's rank for woman w (lower is better), `rw w m` the woman's rank for man m. No injectivity is assumed, so ties are allowed and stability is the strict-preference notion.

Mathlib check: `grep -ril "stable marriage\|Gale.Shapley"` over Mathlib: 0 hits.

Proof: deferred acceptance is run as a state machine, not as an algorithm. The state is (P, hw): P m = women m has proposed to, hw w = man w holds. Three invariants are kept: each man is held at most once; a woman who has received a proposal holds a man she ranks at least as high as every proposer; if a man has a better-ranked woman (than his current partner) then he has proposed to her. Each step adds one proposal, so the total number of proposals (bounded by n²) increases, and a terminal state is reached. At a terminal state every man is engaged (otherwise every woman has been proposed to and is held by a distinct man, which is a contradiction by counting). Then any blocking pair violates an invariant.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (the Gale–Shapley theorem, absent from Mathlib, with a non-trivial invariant argument).

## Caro–Wei bound (independence number)

File `data/candidates/caro_wei.lean`, namespace `CaroWei`. Main result `CaroWei.caro_wei [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ S : Finset V, (S is independent) ∧ ∑ v, (1:ℚ)/(G.degree v + 1) ≤ S.card`.

Mathlib check: `grep -ril caro` over Mathlib: 0 hits.

Proof: strong induction on a finite vertex set W, with the relative statement Σ_{u∈W} 1/(d_W(u)+1) ≤ |S| for some independent S ⊆ W. Take v ∈ W of minimum degree in W, let N be its neighbours in W, and W' = W \ ({v} ∪ N). Vertices of {v} ∪ N contribute at most 1 in total, since each has summand ≤ 1/(d_W(v)+1) and there are d_W(v)+1 of them. Each u ∈ W' has d_W(u) ≥ d_{W'}(u), so its summand only goes up when computed inside W'. The induction hypothesis on W' gives S' and S = {v} ∪ S' is independent.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Medium, my own judgement (a short classical induction, comparable to Mantel).

## Matrix-tree theorem (Kirchhoff)

File `data/candidates/matrix_tree.lean`, namespace `MatrixTree`. Setting: edges `Fin k` with endpoints `a b : Fin k → Fin (m+1)`, loopless (`a e ≠ b e`), vertex 0 is the root. `red a b` is the reduced incidence matrix (rows = non-root vertices, over ℚ). Main result `MatrixTree.matrix_tree`: the number of edge subsets T with `T.card = m` that connect all vertices from 0 equals `(red a b * (red a b)ᵀ).det`. Since `red * redᵀ` is the reduced Laplacian, this is Kirchhoff's theorem for loopless multigraphs.

Mathlib check: `grep -ril "matrix.tree\|kirchhoff"` over Mathlib: 0 hits. The only "spanning tree" hits are `Quiver/Arborescence.lean` and `GroupTheory/FreeGroup/NielsenSchreier.lean`, which are unrelated.

Proof: (1) Cauchy–Binet (subset form, copied from `cauchy_binet_subset.lean`) with A = red, B = redᵀ. (2) For strictly monotone f : Fin m → Fin k, `det(red_f)² = 1` if `image f` is connected and `0` otherwise. Not connected: a 0/1 vertex indicator on the unreached vertices is a left null vector (each edge has both endpoints in or both out). Connected: induction on m. A connected loopless instance with m edges on m+1 vertices has a leaf v ≠ 0 with a unique incident edge e0 (degree count: Σ deg = 2m, every vertex has degree ≥ 1). Laplace expansion along v's row leaves det = ±red(e0-entry) · det(minor); the minor is red of the instance with v removed (relabelled by `skipPred`), which is still connected (paths through v can be shortcut through e0). (3) Counting: `card_nbij` between strictly monotone f with connected image and the connected m-subsets T (inverse via `orderEmbOfFin`).

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (Kirchhoff's matrix-tree theorem, absent from Mathlib, with a non-trivial unimodularity argument). Scope: the theorem is stated for loopless multigraphs with a fixed root 0 and edge count m = number of non-root vertices, not for the full Mathlib `SimpleGraph` API.

## Graham–Pollak (biclique decomposition of K_n)

File `data/candidates/graham_pollak.lean`, namespace `GrahamPollak`. Main result `GrahamPollak.graham_pollak (n t) (A B : Fin t → Finset (Fin n)) (hdisj : ∀ i, Disjoint (A i) (B i)) (hcov : ∀ u v, u ≠ v → (univ.filter fun i => (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)).card = 1) : n ≤ t + 1`. Read: if the edges of K_n are partitioned into t complete bipartite graphs K_{A_i,B_i}, then t ≥ n−1.

Mathlib check: `grep -ril "graham.pollak"` over Mathlib: 0 hits.

Proof: for x : Fin n → ℚ, `(Σx)² − Σx² = 2 Σ_i (Σ_{A_i} x)(Σ_{B_i} x)`, because each unordered pair is covered exactly once. If t + 1 < n, the t+1 linear functionals "Σx" and "Σ_{A_i} x" have a nonzero common kernel vector x (dimension count, `LinearMap.ker_ne_bot_of_finrank_lt`). Then the right side is 0 and the left side is −Σx² < 0 unless x = 0, a contradiction.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (Graham–Pollak is a well-known theorem absent from Mathlib, and the proof is a short linear-algebra argument).

## Oddtown theorem

File `data/candidates/oddtown.lean`, namespace `Oddtown`. Main result `Oddtown.oddtown {n m} (S : Fin m → Finset (Fin n)) (hodd : ∀ i, (S i).card % 2 = 1) (heven : ∀ i j, i ≠ j → (S i ∩ S j).card % 2 = 0) : m ≤ n`.

Mathlib check: `grep -ril "oddtown\|eventown"` over Mathlib: 0 hits.

Proof: the characteristic matrix M over ZMod 2 satisfies M Mᵀ = I (odd self-intersections, even cross-intersections). If m > n, the map y ↦ yᵀM has a nonzero kernel vector y (dimension count), and then y = y·(M Mᵀ) = 0, a contradiction.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (a classical short theorem, absent from Mathlib).

## Fisher-type inequality (equal pairwise intersections)

File `data/candidates/fisher_intersections.lean`, namespace `FisherIntersections`. Main result `FisherIntersections.fisher_equal_intersections {n m} (hm : 2 ≤ m) (S : Fin m → Finset (Fin n)) (hinj : Injective S) (lam : ℕ) (hlam : 0 < lam) (heq : ∀ i j, i ≠ j → (S i ∩ S j).card = lam) : m ≤ n`. The sets are distinct, pairwise meet in exactly λ ≥ 1 points, and the sizes may vary. Note this is the block-intersection form, not the design form (b ≥ v); the design form needs pair-coverage hypotheses.

Mathlib check: `grep -ril fisher` over Mathlib: 0 hits.

Proof: incidence matrix N (m × n), Gram matrix G = N Nᵀ has entries k_i on the diagonal and λ off it. If m > n, some nonzero z has Nᵀz = 0, so Gz = 0. Writing d_i = k_i − λ ≥ 0, Gz = 0 gives λs + d_i z_i = 0 with s = Σz. Multiplying by z_i and summing gives λs² + Σ d_i z_i² = 0, so s = 0 and d_i z_i = 0. At most one d_i is zero (two equal-size blocks meeting in λ points would be equal, contradicting injectivity), so z = 0, a contradiction.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (a known inequality, absent from Mathlib, with a non-trivial but short argument).

## Pocklington primality criterion (single-factor form)

File `data/candidates/pocklington.lean`, namespace `Pocklington`. Main result `Pocklington.pocklington_prime (n q a) (hq : q.Prime) (hn : 1 < n) (hdiv : q ∣ n - 1) (hqsq : n < q * q) (ha : (a : ZMod n)^(n-1) = 1) (hb : ∀ p prime, p ∣ n → (a : ZMod p)^((n-1)/q) ≠ 1) : n.Prime`. A supporting lemma `Pocklington.prime_factor_mod` gives: every prime factor p of n satisfies q ∣ p − 1.

Mathlib check: `grep -ril pocklington` over Mathlib: 0 hits.

Proof: for a prime p | n, the order of a mod p divides n − 1 = q·R but does not divide R (by hb), so q divides the order, which divides p − 1. Hence every prime factor p of n satisfies p ≥ q + 1. If n were composite, take its least prime factor p and the least prime factor p' of n/p. Then p ≤ p' and n = p·(n/p) ≥ p·p' ≥ p² ≥ (q+1)² > n, a contradiction.

Compiles, exit 0, no sorry, no warnings. Axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (a standard primality criterion, absent from Mathlib, and the statement is the one-factor special case, weaker than the full Pocklington criterion).

## Schur's inequality (degree one)

File `data/candidates/schur_inequality.lean`, namespace `SchurInequality`. Main result `SchurInequality.schur_degree_one (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ x(x−y)(x−z) + y(y−x)(y−z) + z(z−x)(z−y)`.

Mathlib check: `grep -ril "schur.*inequality"` over Mathlib: 0 hits.

Proof: for x ≥ y ≥ z ≥ 0 the expression equals (x−y)²(x+y−z) + z(x−z)(y−z), which is nonnegative. The general case follows by case split over orderings, since the expression is symmetric.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Medium, my own judgement (a classical inequality, absent from Mathlib, but the proof is short and elementary).

## Nesbitt's inequality

File `data/candidates/nesbitt_inequality.lean`, namespace `NesbittInequality`. Main result `NesbittInequality.nesbitt (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3/2 ≤ a/(b+c) + b/(c+a) + c/(a+b)`.

Mathlib check: `grep -ril nesbitt` over Mathlib: 0 hits.

Proof: clear denominators (`div_add_div`, `le_div_iff₀`), then `nlinarith` with the squares (a−b)², (b−c)², (c−a)² and the products a(b−c)², b(c−a)², c(a−b)².

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Medium, my own judgement (a classical inequality, absent from Mathlib, with an elementary proof).

## Schur product theorem (Hadamard product of positive semidefinite matrices)

File `data/candidates/schur_product.lean`, namespace `SchurProduct`. Main result `SchurProduct.hadamard_posSemidef (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) : (Matrix.of fun i j => A i j * B i j).PosSemidef`.

Mathlib check: `grep -ril "schur product"` over Mathlib: 0 hits. No Hadamard-product PosSemidef lemma in `LinearAlgebra/Matrix`.

Proof: write B = Mᵀ M (Mathlib's `posSemidef_iff_eq_transpose_mul_self`), so B_ij = Σ_k M_ki M_kj. Then the quadratic form of A∘B is Σ_k (y_kᵀ A y_k) with y_k,i = x_i M_ki, and each term is nonnegative by A being PSD.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (a standard theorem, absent from Mathlib in this version; the proof is short but uses several Mathlib matrix APIs).

## Gauss–Lucas theorem

File `data/candidates/gauss_lucas.lean`, namespace `GaussLucas`. Main result `GaussLucas.gauss_lucas {m} (hm : 0 < m) (r : Fin m → ℂ) (z : ℂ) (hz : eval z (derivative (∏ i, (X − C (r i)))) = 0) : z ∈ convexHull ℝ (Set.range r)`. The hypothesis `0 < m` is needed: for m = 0 the derivative of 1 is 0, but the hull of the empty set is empty.

Mathlib check: `grep -ril "gauss.lucas\|Gauss–Lucas"` over Mathlib: 0 hits. Supporting lemma `GaussLucas.eval_derivative_prod` gives the product rule over a Finset.

Proof: if z = r_i for some i, done. Otherwise p(z) ≠ 0, so p'(z)/p(z) = Σ (z − r_i)⁻¹ = 0. Using (z − r_i)⁻¹ = conj(z − r_i)·|z − r_i|⁻², this becomes conj(z)·C = Σ w_i conj(r_i) with real weights w_i = |z−r_i|⁻² > 0 and C = Σ w_i. Conjugating gives z = Σ (w_i/C) r_i, a convex combination of the roots.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (a classical theorem absent from Mathlib, with a non-trivial complex-analytic-free proof).

## Thue's lemma (pigeonhole form)

File `data/candidates/thue_lemma.lean`, namespace `ThueLemma`. Main results: `ThueLemma.thue (a : ℤ) (m t : ℕ) (hm : m < (t+1)^2) (ht : t < m) : ∃ x y : ℤ, x ≠ 0 ∧ |x| ≤ t ∧ |y| ≤ t ∧ (m:ℤ) ∣ a*x − y`, and `ThueLemma.thue_sqrt (a : ℤ) (m : ℕ) (hm : 2 ≤ m) : ∃ x y, x ≠ 0 ∧ |x| ≤ Nat.sqrt m ∧ |y| ≤ Nat.sqrt m ∧ (m:ℤ) ∣ a*x − y`. No coprimality hypothesis is needed for this form.

Mathlib check: `grep -ril thue` over Mathlib: only a citation of the Thue–Siegel–Roth theorem in `LiouvilleWith.lean`; no lemma.

Proof: pigeonhole on the (t+1)² pairs (u,v) ∈ [0,t]², mapped to the residue of a·u − v mod m (m values). Two distinct pairs collide; their differences (x,y) satisfy m | a x − y and |x|,|y| ≤ t. x ≠ 0: otherwise m | y with |y| < m (since t < m), so y = 0 and the pairs coincide.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Medium, my own judgement (a classical lemma, absent from Mathlib, but the proof is a short pigeonhole argument and the stated form is the easy version).

## Hoffman ratio bound

File `data/candidates/hoffman_bound.lean`, namespace `HoffmanBound`. Main result `HoffmanBound.hoffman_bound` for a k-regular simple graph G on a nonempty Fintype V: if λ satisfies the Rayleigh lower bound `∀ x, λ · Σ x_v² ≤ Σ_{u,v} A_uv x_u x_v` and λ < k, then every independent set S satisfies `|S| ≤ n·(−λ)/(k−λ)`, with n = |V|.

Mathlib check: `grep -ril hoffman` over Mathlib: 0 hits.

Proof: take x = 1_S − s·1 with s = |S|/n. Then Σx_v² = |S|(1−s)... precisely |S| − |S|²/n, and the bilinear form is Σ_{u,v} A_uv x_u x_v = −k|S|²/n (independence kills 1_Sᵀ A 1_S; regularity gives the other terms). The Rayleigh inequality then reduces to |S|·((k−λ)|S| + λn) ≤ 0 after a case split on |S| = 0 (where λ ≤ 0 comes from a single vertex, since A has zero diagonal).

Caveat: the theorem takes λ as any Rayleigh lower bound. Taking λ = λ_min (smallest eigenvalue of A) gives the classical bound. The spectral theorem is not used, so the statement is formally the bound for an arbitrary such λ, which is slightly more general than the classical statement.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (Hoffman's bound is a standard spectral-graph result, absent from Mathlib in this version).

## Dirac's theorem (Hamiltonian cycles from minimum degree)

File `data/candidates/dirac_hamiltonian.lean`, namespace `OreThm`. It is the Ore development from `ore_hamiltonian.lean` plus one theorem: `OreThm.dirac (G : SimpleGraph (Fin (k+3))) (hD : ∀ v, k+3 ≤ 2 * deg G v) : Ham G`. The vertex count is n = k+3 ≥ 3, and `deg` and `Ham` are the definitions from the Ore file.

Mathlib check: `grep -rn "Dirac's\|Dirac theorem"` over `Combinatorics`: 0 hits. Mathlib has `minDegree` but no Hamiltonian-cycle theorem.

Proof: for non-adjacent distinct u, v, 2·deg u ≥ n and 2·deg v ≥ n give deg u + deg v ≥ n, which is Ore's condition, so `ore_theorem` applies.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Medium, my own judgement (a one-line corollary of Ore's theorem; the Ore development is included in this file so it is self-contained).

## Ramsey R(3,3) ≤ 6 (every 2-colouring of K₆ has a monochromatic triangle)

File `data/candidates/ramsey_three_three.lean`, namespace `RamseyThreeThree`. Main result `RamseyThreeThree.ramsey_three_three {V} [Fintype V] (G : SimpleGraph V) (hV : 6 ≤ Fintype.card V)`: there are distinct a, b, c with a monochromatic triangle, either all three edges present or all three absent. The statement is for an arbitrary graph on at least 6 vertices, which covers K₆ and anything larger.

Mathlib check: `grep -ril "ramsey_three\|R(3,3)"` over Mathlib: 0 hits. The existing Ramsey hits are the finite two-colour file (`ramsey_finite.lean`, a separate candidate) and the infinite pairs version.

Proof: fix v₀. Among the other ≥ 5 vertices, at least 3 are adjacent to v₀ or at least 3 are not. In the first case, if any two of those three are adjacent the triangle is {v₀, x, y}; otherwise the three are pairwise non-adjacent. The second case is symmetric.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Medium, my own judgement (a classical short pigeonhole argument, absent from Mathlib; re-rated down from Strong because it is short and easy, per the earlier feedback).

## Hadamard determinant inequality (det M ≤ ∏ M_ii for positive semidefinite M)

File `data/candidates/hadamard_determinant.lean`, namespace `HadamardDet`. Main results: `HadamardDet.hadamard (α : Type) [Fintype α] (A : Matrix α α ℝ) (hA : A.PosDef) : A.det ≤ ∏ i, A i i`, and `HadamardDet.hadamard_psd (M : Matrix α α ℝ) (hM : M.PosSemidef) : M.det ≤ ∏ i, M i i`.

Mathlib check: `grep -ril hadamard` over Mathlib gives only `Data/Matrix/Hadamard.lean` (Hadamard product) and `Analysis/Complex/Hadamard.lean` (three-circles theorem). No determinant bound. The Schur-complement lemmas (`det_fromBlocks₁₁`, `PosSemidef.fromBlocks₁₁`) exist, but the inequality itself does not.

Proof: induction on the index type (`Fintype.induction_empty_option`). For an index `Option α`, reindex to `α ⊕ Unit`; write N = [[A, B], [Bᴴ, c]]. Then det N = det A · (c − Bᴴ A⁻¹ B) by the Schur formula. The quadratic term Bᴴ A⁻¹ B is PSD, so it is ≥ 0, and det A ≤ ∏ A_ii by induction, which gives det N ≤ (∏ A_ii)·c. The PSD case follows by applying the PD case to M + ε·I and letting ε → 0⁺ (continuity of det, `le_of_tendsto`).

Compiles, exit 0, no sorry, no warnings in the final version, axioms `propext, Classical.choice, Quot.sound` (checked for both theorems). Rating: Strong, my own judgement (a classical determinant inequality, absent from Mathlib, with a non-trivial induction and limit argument; the proof is not a one-line corollary of anything in Mathlib).

## Gale–Ryser theorem (bipartite degree sequences)

File `data/candidates/gale_ryser.lean`, namespace `GaleRyser`. Main result `GaleRyser.gale_ryser {ι κ} [Fintype ι] [Fintype κ] (r : ι → ℕ) (c : κ → ℕ)`: there is a 0-1 matrix `A : ι → κ → Bool` with row sums `r` and column sums `c` if and only if `Σ r = Σ c` and, for every finset `S` of rows, `Σ_{i∈S} r_i ≤ Σ_j min(c_j, |S|)`. The condition is stated over all subsets S, not only the top-k rows in sorted order.

Mathlib check: `grep -ril "ryser\|gale.ryser"` over Mathlib: 0 hits. Havel–Hakimi and Gale–Shapley are not related hits.

Proof: necessity is double counting: Σ_{i∈S} r_i = Σ_j #{i∈S : A_ij}, and each term is at most min(c_j, |S|). Sufficiency is by induction on the number of rows. Take a row i0 with the largest remaining sum p, and choose a set T of p columns with positive remaining sums and maximal total (so every column in T has at least as large a sum as every column outside T). Put ones in row i0 exactly at T and recurse with c' = c − 1_T on the other rows. The inequality for c' is checked by cases on s = |S|: if some column outside T has c ≥ s+1, then every column in T has c' ≥ s and the bound is p·s ≥ Σ_S r (since each row has sum ≤ p); otherwise the subset inequality for S ∪ {i0} transfers exactly to c'.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (a classical theorem absent from Mathlib, with a non-trivial greedy invariant argument; the full iff is formalised).

## Karamata's inequality (majorization)

File `data/candidates/karamata.lean`, namespace `Karamata`. Main result `Karamata.karamata {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (n : ℕ) (x y : ℕ → ℝ) (hy : ∀ i j, i ≤ j → j < n → y j ≤ y i) (hmaj : ∀ k ≤ n, Σ_{i<k} y_i ≤ Σ_{i<k} x_i) (htot : Σ_{i<n} x_i = Σ_{i<n} y_i) : Σ_{i<n} f(y_i) ≤ Σ_{i<n} f(x_i)`.

The statement is slightly more general than the textbook form: only y is assumed to be decreasing. The proof never uses an ordering of x, so the textbook hypothesis that x is also sorted is not needed.

Mathlib check: `grep -ril "karamata\|majoriz\|majorization"` over Mathlib: 0 hits.

Proof: for a convex f on ℝ define L(a) = sup{(f a − f b)/(a − b) : b < a}. This is bounded above by a right secant at a, so it is well defined. It gives a supporting line, f(a) + L(a)(t − a) ≤ f(t) for all t, and it is monotone in a. Apply the supporting line at y_i with t = x_i, which gives Σ f(x_i) − Σ f(y_i) ≥ Σ c_i (x_i − y_i) with c_i = L(y_i). The sequence c is decreasing, and the prefix sums of x − y are nonnegative and vanish at n. Abel summation then shows Σ c_i (x_i − y_i) ≥ 0.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (a classical inequality, absent from Mathlib, with a non-trivial argument built from convexity and summation by parts).

## Eneström–Kakeya (outer bound)

File `data/candidates/enestrom_kakeya.lean`, namespace `EnestromKakeya`. Main result `EnestromKakeya.bound (n : ℕ) (a : ℕ → ℝ) (h0 : 0 < a 0) (hmono : ∀ k < n, a k ≤ a (k+1)) (z : ℂ) (hz : Σ_{k≤n} a_k z^k = 0) : ‖z‖ ≤ 1`.

Scope: only the outer bound |z| ≤ 1 is formalised. The full Eneström–Kakeya annulus (min a_k/a_{k+1} ≤ |z| ≤ max a_k/a_{k+1}) is not proved here.

Mathlib check: `grep -ril "kakeya\|enestr"` over Mathlib: 0 hits.

Proof: the identity (z−1)·Σ a_k z^k = a_n z^{n+1} − a_0 − Σ_{j<n} (a_{j+1} − a_j) z^{j+1} is proved by induction. If the sum vanishes and |z| > 1, take norms: a_n|z|^{n+1} ≤ a_0 + Σ_j (a_{j+1} − a_j)|z|^n = a_0 + (a_n − a_0)|z|^n. This contradicts the inequality a_n|z|^{n+1} > a_n|z|^n ≥ a_0 + (a_n − a_0)|z|^n, which holds since a_0 > 0.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Medium, my own judgement (a classical result, absent from Mathlib, but the outer-bound proof is short).

## Hermite–Hadamard inequality

File `data/candidates/hermite_hadamard.lean`, namespace `HermiteHadamard`. Main result `HermiteHadamard.hermite_hadamard {f} {a b} (hab : a < b) (hf : ConvexOn ℝ (Icc a b) f) (hc : ContinuousOn f (Icc a b)) : f((a+b)/2) ≤ (∫ x in a..b, f x)/(b−a) ∧ (∫ x in a..b, f x)/(b−a) ≤ (f a + f b)/2`.

Scope: the proof assumes `ContinuousOn f (Icc a b)`, to get integrability. The textbook statement needs only convexity, so this is a restriction. It is recorded as a caveat, not hidden.

Mathlib check: `grep -ril "hermite.hadamard"` over Mathlib: 0 hits.

Proof: no change of variables. Let I = ∫_a^b f. Reflection x ↦ a+b−x leaves the interval invariant, so `intervalIntegral.integral_comp_sub_left` gives ∫ f(a+b−x) = I.
- Right: for x ∈ [a,b], f(x) + f(a+b−x) ≤ f(a) + f(b), by writing x = t a + (1−t) b and applying convexity to both points. Integrating gives 2I ≤ (b−a)(f a + f b).
- Left: f((a+b)/2) ≤ (f(x) + f(a+b−x))/2 by convexity at the midpoint. Integrating gives (b−a) f((a+b)/2) ≤ I.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (a classical inequality, absent from Mathlib, with a non-trivial integral argument), with the continuity caveat above.

## Hardy's inequality (ℓ² case)

File `data/candidates/hardy_inequality.lean`, namespace `HardyIneq`. Main result `HardyIneq.hardy_two (a : ℕ → ℝ) (N : ℕ) : Σ_{n<N} (B a n)² ≤ 4 · Σ_{n<N} (a n)²`, where `B a n = (Σ_{k≤n} a_k)/(n+1)`.

Scope: only the p = 2 case with constant 4 is formalised. The general Hardy inequality with exponent p > 1 and constant (p/(p−1))^p is not proved. The statement holds for arbitrary real sequences, because the argument never uses a sign condition.

Mathlib check: `grep -ril hardy` over Mathlib: only bibliography citations, no inequality.

Proof: with B_n as above, a_{n+1} = (n+2)B_{n+1} − (n+1)B_n. Hence a_{n+1}B_{n+1} − ((n+3)/2)B_{n+1}² + ((n+1)/2)B_n² = ((n+1)/2)(B_{n+1} − B_n)² ≥ 0. Summing by induction gives Σ a_n B_n ≥ ½ Σ B_n² + ((N+1)/2) B_N² ≥ ½ Σ B_n². AM–GM, 2ab ≤ 2a² + b²/2, then gives ½ Σ B² ≤ 2 Σ a², so Σ B² ≤ 4 Σ a².

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (a classical inequality, absent from Mathlib, with a non-trivial telescoping argument). Caveat: only the p = 2 case.

## Muirhead's inequality (two-variable case)

File `data/candidates/muirhead_two.lean`, namespace `MuirheadTwo`. Main result `MuirheadTwo.muirhead_two (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (a1 a2 b1 b2 : ℕ) (ha : a2 ≤ a1) (hb : b2 ≤ b1) (hsum : a1 + a2 = b1 + b2) (hmax : b1 ≤ a1) : x^{b1}y^{b2} + x^{b2}y^{b1} ≤ x^{a1}y^{a2} + x^{a2}y^{a1}`.

Scope: only the two-variable case with natural exponents. Muirhead's inequality for n variables and general symmetric sums is not formalised. The hypothesis hmax with equal sums is exactly majorisation for two entries.

Mathlib check: `grep -ril muirhead` over Mathlib: 0 hits.

Proof: write a2 = p, b2 = p+k, a1 = p+d, b1 = p+k+e with d = e+2k. Then RHS − LHS = (xy)^p (x^{e+k} − y^{e+k})(x^k − y^k) by `ring`. Both factors have the same sign, because x ↦ x^m is monotone on [0,∞), so the product is nonnegative.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Medium, my own judgement (a classical special case, absent from Mathlib, but with a short proof; the general case is the Strong target).

## Muirhead's inequality (general n, real exponents)

File `data/candidates/muirhead_general.lean`, namespace `MuirheadGen`. Main result `MuirheadGen.muirhead_full (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (a b : ℕ → ℝ) (hb : b antitone on range n) (hmaj : ∀ m ≤ n, ∃ T ⊆ range n, |T| = m ∧ Σ_{i<m} b_i ≤ Σ_{i∈T} a_i) (htot : Σ_{i<n} b_i = Σ_{i<n} a_i) : Σ_σ Π_i x_i^{b_{σi}} ≤ Σ_σ Π_i x_i^{a_{σi}}`, sums over permutations σ of Fin n.

The majorisation hypothesis is order-free: for each m, some m-subset of a has sum at least the first m partial sums of the decreasing b. This is equivalent to the usual condition (b ≺ a, with b decreasing). Exponents are real, so integer exponents are a special case.

Mathlib check: `grep -ril muirhead` over Mathlib: 0 hits. Mathlib has no Birkhoff–von Neumann theorem for doubly stochastic matrices, so no Rado step is used.

Proof (no Rado/Birkhoff needed):
- Symmetric sum: G(c) = Σ_σ exp(Σ_i c_{σi} log x_i). Each term is exp of a linear form, so convexity of exp gives G(λc + (1−λ)d) ≤ λG(c) + (1−λ)G(d). Relabelling by a permutation leaves G unchanged.
- Robin Hood transfer: for unmatched indices k (first differing from b) and j (first index after k with c_j < b_j), move δ = min(c_k − b_k, b_j − c_j) from k to j. This is a convex combination with the swap of k and j, so G decreases. Prefix sums stay dominant over b.
- Each transfer matches at least one new coordinate, so induction on the count of unmatched coordinates gives G(b) ≤ G(c).
- Sorting a with Mathlib's `Tuple.sort`, and the sorted prefix bound (top_le), reduces the order-free hypothesis to the sorted one.

Compiles, exit 0, no sorry, only one spurious unused-name lint, axioms `propext, Classical.choice, Quot.sound` (checked on `muirhead_full`). Rating: Strong, my own judgement (the classical general Muirhead inequality, absent from Mathlib, with a full proof that avoids Birkhoff via Robin Hood transfers).

## Havel–Hakimi (graphicality reduction)

File `data/candidates/havel_hakimi.lean`, namespace `HavelHakimi`. Main result `HavelHakimi.hh_iff (m : ℕ) (hm : m ≤ n) (e : Fin n → ℤ) (he : Antitone e) : Realizes (hubDeg m e) ↔ Realizes (fun i => e i - if i < m then 1 else 0)`. Here `Realizes d` means some simple graph on the vertex type has degree function d. The hub is `none : Option (Fin n)` with degree m, and the other vertices `some i` have degrees e i.

Scope: the reduction step of Havel–Hakimi, with the hub joined to the top m vertices. The iterative algorithm, Erdős–Gallai, and the sorting of an arbitrary degree sequence are not formalised. The hypothesis m ≤ n is needed; antitone e is the sorted-order assumption.

Mathlib check: `grep -ril` over `.lake/packages/mathlib/Mathlib` for `Havel.?Hakimi|havel_hakimi`: 0 hits.

Proof:
- Sufficiency: build the graph on `Option (Fin n)` by joining the hub to `some i` for i < m and using the realising graph H on the rest. Degrees follow from `Fintype.sum_option`.
- Necessity: full-hub lemma by strong induction on the number of top vertices not joined to the hub. If a top j is not joined to the hub, a bottom k is (pigeonhole on the hub's degree m). A counting argument on neighbourhoods (N(j) vs N(k), using deg k ≤ deg j) gives w with j ~ w, w ≠ k, k ≁ w. The switch that removes {j,w},{hub,k} and adds {hub,j},{k,w} preserves all degrees (`switch_deg`, pointwise count with `split_ifs`), and strictly decreases the count.
- Once all top vertices are joined to the hub, the hub's degree m forces it to be joined to no bottom vertex. Restricting to `some` vertices via `SimpleGraph.comap` gives the reduced realisation.

Compiles, exit 0, `grep -c sorry` = 0, axioms `propext, Classical.choice, Quot.sound` for `HavelHakimi.hh_iff` (checked in scratchpad copy). Rating: Strong, my own judgement (a classical graph-theoretic result, absent from Mathlib, with a full proof of the reduction step). The Erdős–Gallai entry above remains parked; this file does not touch it.

## Cauchy interlacing (principal submatrix)

File `data/candidates/cauchy_interlacing.lean`, namespace `CauchyInterlace`. Main result `CauchyInterlace.interlace`: for a real matrix A = V·diag(a)·Vᵀ with V·Vᵀ = 1 and a monotone (ascending), and B = A with last row and column deleted, B = W·diag(b)·Wᵀ with W·Wᵀ = 1 and b monotone, then for every i: a_i ≤ b_i ≤ a_{i+1} (indices castSucc / succ).

Scope: the statement takes the ascending eigen-decompositions as hypotheses. It does not extract them from Mathlib's `Matrix.IsHermitian.eigenvalues`, whose ordering I did not check. Deriving the hypotheses from the spectral theorem plus sorting is not formalised.

Mathlib check: `grep -ril interlac` over Mathlib: 0 hits; no Weyl or Cauchy interlacing theorem.

Proof (no Courant–Fischer):
- Rayleigh identities in eigen-coordinates: xᵀAx = Σ a_k (Vᵀx)_k² and xᵀx = Σ (Vᵀx)_k².
- Monotone bounds: if the coordinates below index i vanish then Σ a_k d_k² ≥ a_i Σ d_k²; if those above vanish then Σ b_k d_k² ≤ b_i Σ d_k².
- Embedding y ↦ (y, 0) via Fin.snoc turns the B-form into the A-form.
- For a_i ≤ b_i: a square constraint matrix whose row i is zero and whose other rows kill the A-coordinates below i and the B-coordinates above i has nonzero kernel (det = 0). The kernel vector gives the two bounds.
- For b_i ≤ a_{i+1}: the same with the complementary constraints.

Compiles, exit 0, no sorry, no warnings, axioms `propext, Classical.choice, Quot.sound` (checked). Rating: Strong, my own judgement (classical theorem, absent from Mathlib, complete proof for the stated form; the eigenvalue-API corollary is a possible follow-up).
