# Candidate search log

Purpose: record every topic already checked, so the search does not cover the same ground twice.
Each entry gives the Mathlib check (grep of `.lake/packages/mathlib/Mathlib`, pinned v4.12.0) and a status.
Grep is not exhaustive. A maintainer must still confirm absence before any PR.

Ratings are my own judgement, not a maintainer's.

## Count

| Rating | Count | Target |
|--------|-------|--------|
| Strong (compiled, no sorry, absent from Mathlib) | 27 | 50 |
| Medium (compiled, no sorry, absent from Mathlib) | 15 | — |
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
| Schur t=1 | `harder.lean` | Low | 2026-12-18 |
| Nesbitt's inequality (a/(b+c) + b/(c+a) + c/(a+b) ≥ 3/2) | `nesbitt_inequality.lean` | Medium (short elementary inequality) | 2026-12-21 |
| Schur product theorem (Hadamard product of PSD matrices is PSD) | `schur_product.lean` | Strong (my judgement; uses Mathlib's Gram-form characterisation of PosSemidef) | 2026-12-21 |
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
