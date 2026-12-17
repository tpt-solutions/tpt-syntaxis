import Mathlib

-- C17: Descartes' rule of signs for real polynomials. For p ≠ 0, the number of positive roots of p,
-- counted with multiplicity (`posRootSum p`), is at most the number of sign changes in the nonzero
-- coefficients of p (`Vp p`). Mathlib has no version (grep: no matches). The proof: between two positive roots
-- of p, the operator X·p' - k·p has a root (Rolle on p/X^k); at the first sign change, k = that index, and
-- the operator lowers the sign-change count by exactly one; induct on the count.

open Polynomial

noncomputable def dOp (k : ℕ) (p : ℝ[X]) : ℝ[X] := X * derivative p - C (k : ℝ) * p

noncomputable def posRootSum (q : ℝ[X]) : ℕ :=
  ∑ x ∈ q.roots.toFinset.filter (fun x => 0 < x), q.rootMultiplicity x

theorem rolle_interleave (p : ℝ[X]) (k : ℕ) (x y : ℝ) (hx : 0 < x) (hxy : x < y)
    (hpx : p.eval x = 0) (hpy : p.eval y = 0) :
    ∃ z, x < z ∧ z < y ∧ (dOp k p).eval z = 0 := by
  have hpos : ∀ t ∈ Set.Icc x y, t ^ k ≠ 0 := fun t ht => pow_ne_zero _ (by linarith [ht.1])
  have hcont : ContinuousOn (fun t => p.eval t / t ^ k) (Set.Icc x y) :=
    (p.continuous.continuousOn).div (continuous_pow k).continuousOn hpos
  have hfx : (fun t => p.eval t / t ^ k) x = (fun t => p.eval t / t ^ k) y := by
    simp [hpx, hpy]
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hxy hcont hfx
  have hcpos : 0 < c := lt_trans hx hc.1
  have hck : c ^ k ≠ 0 := pow_ne_zero _ hcpos.ne'
  have hd : HasDerivAt (fun t => p.eval t / t ^ k)
      ((p.derivative.eval c * c ^ k - p.eval c * ((k : ℝ) * c ^ (k - 1))) / (c ^ k) ^ 2) c :=
    (p.hasDerivAt c).div (hasDerivAt_pow k c) hck
  rw [hd.deriv, _root_.div_eq_zero_iff] at hdc
  have hnum : p.derivative.eval c * c ^ k - p.eval c * ((k : ℝ) * c ^ (k - 1)) = 0 := by
    rcases hdc with h | h
    · exact h
    · exact absurd h (pow_ne_zero 2 hck)
  refine ⟨c, hc.1, hc.2, ?_⟩
  unfold dOp
  simp only [eval_sub, eval_mul, eval_X, eval_C]
  have key : c * (p.derivative.eval c * c ^ k - p.eval c * ((k : ℝ) * c ^ (k - 1)))
      = c ^ k * (c * p.derivative.eval c - (k : ℝ) * p.eval c) := by
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring
  have h2 : c ^ k * (c * p.derivative.eval c - (k : ℝ) * p.eval c) = 0 := by
    rw [← key, hnum, mul_zero]
  exact (mul_eq_zero.1 h2).resolve_left hck

theorem mult_drop (p : ℝ[X]) (k : ℕ) (hp : p ≠ 0) (hD : dOp k p ≠ 0) (x : ℝ) :
    p.rootMultiplicity x - 1 ≤ (dOp k p).rootMultiplicity x := by
  have hdp : (X - C x) ^ (p.rootMultiplicity x - 1) ∣ derivative p := by
    by_cases h0 : derivative p = 0
    · rw [h0]; exact dvd_zero _
    · exact (le_rootMultiplicity_iff h0).1
        (rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero p x h0)
  have hpm : (X - C x) ^ (p.rootMultiplicity x) ∣ p :=
    (le_rootMultiplicity_iff hp).1 le_rfl
  have hdiv : (X - C x) ^ (p.rootMultiplicity x - 1) ∣ dOp k p := by
    unfold dOp
    refine dvd_sub (dvd_mul_of_dvd_right hdp _) (dvd_mul_of_dvd_right ?_ _)
    exact (pow_dvd_pow _ (Nat.sub_le _ _)).trans hpm
  exact (le_rootMultiplicity_iff hD).2 hdiv

theorem posRootSum_drop (p : ℝ[X]) (k : ℕ) (hp : p ≠ 0) (hD : dOp k p ≠ 0) :
    posRootSum p ≤ posRootSum (dOp k p) + 1 := by
  classical
  set S := p.roots.toFinset.filter (fun x => 0 < x) with hS
  set T := (dOp k p).roots.toFinset.filter (fun x => 0 < x) with hT
  have memS : ∀ x, x ∈ S ↔ 0 < x ∧ p.IsRoot x := by
    intro x; rw [hS, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, and_comm]
  have memT : ∀ x, x ∈ T ↔ 0 < x ∧ (dOp k p).IsRoot x := by
    intro x; rw [hT, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hD, and_comm]
  have hmS : ∀ x ∈ S, 0 < p.rootMultiplicity x := fun x hx =>
    (rootMultiplicity_pos hp).2 ((memS x).1 hx).2
  have hmT : ∀ x ∈ T, 0 < (dOp k p).rootMultiplicity x := fun x hx =>
    (rootMultiplicity_pos hD).2 ((memT x).1 hx).2
  have hcard : S.card ≤ (T \ S).card + 1 := by
    apply Finset.card_le_diff_of_interleaved
    intro x hx y hy hxy _
    obtain ⟨z, hz1, hz2, hz3⟩ := rolle_interleave p k x y ((memS x).1 hx).1 hxy
      ((memS x).1 hx).2 ((memS y).1 hy).2
    exact ⟨z, (memT z).2 ⟨lt_trans ((memS x).1 hx).1 hz1, hz3⟩, hz1, hz2⟩
  have hsub : ∑ x ∈ S, (p.rootMultiplicity x - 1) ≤ ∑ x ∈ S, (dOp k p).rootMultiplicity x :=
    Finset.sum_le_sum fun x _ => mult_drop p k hp hD x
  have hsplit : ∑ x ∈ S, (dOp k p).rootMultiplicity x + ∑ x ∈ T \ S, (dOp k p).rootMultiplicity x
      = ∑ x ∈ T, (dOp k p).rootMultiplicity x := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
    refine (Finset.sum_subset (fun x hx => Finset.mem_union_right _ hx) ?_).symm
    intro x hxU hxT
    apply rootMultiplicity_eq_zero
    intro hroot
    rcases Finset.mem_union.1 hxU with h | h
    · exact hxT ((memT x).2 ⟨((memS x).1 h).1, hroot⟩)
    · exact hxT h
  have hlow : (T \ S).card ≤ ∑ x ∈ T \ S, (dOp k p).rootMultiplicity x := by
    calc (T \ S).card = ∑ x ∈ T \ S, 1 := by simp
      _ ≤ ∑ x ∈ T \ S, (dOp k p).rootMultiplicity x :=
          Finset.sum_le_sum fun x hx => hmT x (Finset.mem_sdiff.1 hx).1
  have hSum : posRootSum p = (∑ x ∈ S, (p.rootMultiplicity x - 1)) + S.card := by
    unfold posRootSum
    rw [← hS]
    calc ∑ x ∈ S, p.rootMultiplicity x
        = ∑ x ∈ S, ((p.rootMultiplicity x - 1) + 1) :=
          Finset.sum_congr rfl fun x hx => (Nat.sub_add_cancel (hmS x hx)).symm
      _ = (∑ x ∈ S, (p.rootMultiplicity x - 1)) + S.card := by
          rw [Finset.sum_add_distrib]; simp
  have hT' : posRootSum (dOp k p) = ∑ x ∈ T, (dOp k p).rootMultiplicity x := rfl
  rw [hSum, hT']
  have h1 := hsplit
  have h2 := hlow
  omega

theorem coeff_dOp (k : ℕ) (p : ℝ[X]) (i : ℕ) :
    (dOp k p).coeff i = ((i : ℝ) - k) * p.coeff i := by
  unfold dOp
  rw [coeff_sub, coeff_C_mul]
  rcases i with _ | i
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- Sign changes of a list, with the state being the last nonzero value seen (0 = none). -/
noncomputable def vchg : ℝ → List ℝ → ℕ
  | _, [] => 0
  | s, a :: t => if a = 0 then vchg s t else (if s * a < 0 then 1 else 0) + vchg a t

noncomputable def lastNZ : ℝ → List ℝ → ℝ
  | s, [] => s
  | s, a :: t => if a = 0 then lastNZ s t else lastNZ a t

theorem lastNZ_snoc (L : List ℝ) (s a : ℝ) :
    lastNZ s (L ++ [a]) = if a = 0 then lastNZ s L else a := by
  induction L generalizing s with
  | nil => by_cases ha : a = 0 <;> simp [lastNZ, ha]
  | cons b t ih =>
    by_cases hb : b = 0 <;> simp [lastNZ, hb, ih]

theorem vchg_snoc (L : List ℝ) (s a : ℝ) :
    vchg s (L ++ [a]) = vchg s L + (if a = 0 then 0 else if lastNZ s L * a < 0 then 1 else 0) := by
  induction L generalizing s with
  | nil => by_cases ha : a = 0 <;> simp [vchg, lastNZ, ha]
  | cons b t ih =>
    by_cases hb : b = 0
    · rw [List.cons_append]; simp only [vchg, lastNZ, hb, if_true]; exact ih s
    · rw [List.cons_append]; simp only [vchg, lastNZ, hb, if_false]; rw [ih]
      ring

theorem vchg_uniform (L : List ℝ) (hU : ∀ a ∈ L, ∀ b ∈ L, a ≠ 0 → b ≠ 0 → 0 < a * b) :
    ∀ s, (∀ a ∈ L, a ≠ 0 → ¬ (s * a < 0)) → vchg s L = 0 := by
  induction L with
  | nil => intro s _; simp [vchg]
  | cons b t ih =>
    intro s hs
    have hUt : ∀ a ∈ t, ∀ c ∈ t, a ≠ 0 → c ≠ 0 → 0 < a * c := fun a ha c hc =>
      hU a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc)
    by_cases hb : b = 0
    · simp only [vchg, hb, if_true]
      apply ih hUt s
      intro a ha ha0 hneg
      exact hs a (List.mem_cons_of_mem _ ha) ha0 hneg
    · simp only [vchg, hb, if_false]
      have h1 : ¬ (s * b < 0) := hs b (List.mem_cons_self _ _) hb
      rw [if_neg h1, zero_add, ih hUt b]
      intro a ha ha0 hneg
      have := hU b (List.mem_cons_self _ _) a (List.mem_cons_of_mem _ ha) hb ha0
      linarith

theorem lastNZ_none (L : List ℝ) (s : ℝ) (h : ∀ a ∈ L, a = 0) : lastNZ s L = s := by
  induction L generalizing s with
  | nil => rfl
  | cons b t ih =>
    have hb : b = 0 := h b (List.mem_cons_self _ _)
    simp only [lastNZ, hb, if_true]
    exact ih s (fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem lastNZ_spec (L : List ℝ) : ∀ s : ℝ, (∃ a ∈ L, a ≠ 0) → ∃ a ∈ L, a ≠ 0 ∧ lastNZ s L = a := by
  induction L with
  | nil => intro s ⟨a, ha, _⟩; simp at ha
  | cons b t ih =>
    intro s hex
    obtain ⟨a, ha, ha0⟩ := hex
    by_cases hb : b = 0
    · have hext : ∃ a ∈ t, a ≠ 0 := by
        rcases List.mem_cons.1 ha with h | h
        · exact absurd (h.trans hb) ha0
        · exact ⟨a, h, ha0⟩
      obtain ⟨a', ha', ha0', hl⟩ := ih s hext
      exact ⟨a', List.mem_cons_of_mem _ ha', ha0', by simp [lastNZ, hb, hl]⟩
    · by_cases hext : ∃ a ∈ t, a ≠ 0
      · obtain ⟨a', ha', ha0', hl⟩ := ih b hext
        exact ⟨a', List.mem_cons_of_mem _ ha', ha0', by simp [lastNZ, hb, hl]⟩
      · push_neg at hext
        refine ⟨b, List.mem_cons_self _ _, hb, ?_⟩
        simp only [lastNZ, hb, if_false]
        exact lastNZ_none t b (fun a ha => by simpa using hext a ha)

theorem sgn_helper (x y a : ℝ) (h : 0 < x * y) (hxa : x * a < 0) : y * a < 0 := by
  by_contra hcon
  push_neg at hcon
  have h3 : (x * a) * (y * a) ≤ 0 := by nlinarith
  have h4 : (x * y) * (a * a) ≤ 0 := by nlinarith
  have h5 : a * a ≤ 0 := by nlinarith
  have ha : a * a = 0 := le_antisymm h5 (mul_self_nonneg a)
  have ha0 : a = 0 := mul_self_eq_zero.1 ha
  rw [ha0] at hxa
  simp at hxa

theorem sign_equiv (x y l a : ℝ) (hxy : 0 < x * y ∨ (x = 0 ∧ y = 0)) (hl : 0 < l) :
    x * (l * a) < 0 ↔ y * a < 0 := by
  rcases hxy with h | ⟨rfl, rfl⟩
  · constructor
    · intro hh
      have hxa : x * a < 0 := by nlinarith
      exact sgn_helper x y a h hxa
    · intro hh
      have hxa : x * a < 0 := sgn_helper y x a (by rw [mul_comm]; exact h) hh
      calc x * (l * a) = l * (x * a) := by ring
        _ < 0 := mul_neg_of_pos_of_neg hl hxa
  · simp

theorem vchg_range_stable (f : ℕ → ℝ) (n : ℕ) (hf : ∀ i, n ≤ i → f i = 0) (m : ℕ) :
    vchg 0 ((List.range (n + m)).map f) = vchg 0 ((List.range n).map f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 from rfl, List.range_succ, List.map_append, List.map_cons, List.map_nil, vchg_snoc,
      if_pos (hf (n + m) (by omega)), add_zero, ih]

noncomputable def Vp (p : ℝ[X]) : ℕ := vchg 0 ((List.range (p.natDegree + 1)).map p.coeff)

theorem Vp_eq (p : ℝ[X]) (N : ℕ) (hN : p.natDegree + 1 ≤ N) :
    vchg 0 ((List.range N).map p.coeff) = Vp p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact vchg_range_stable p.coeff _ (fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)) m

noncomputable def vL (f : ℕ → ℝ) (m : ℕ) : ℕ := vchg 0 ((List.range m).map f)
noncomputable def stL (f : ℕ → ℝ) (m : ℕ) : ℝ := lastNZ 0 ((List.range m).map f)

theorem map_snoc (f : ℕ → ℝ) (n : ℕ) : (List.range (n + 1)).map f = (List.range n).map f ++ [f n] := by
  rw [List.range_succ, List.map_append]
  rfl

theorem vL_succ (f : ℕ → ℝ) (m : ℕ) :
    vL f (m + 1) = vL f m + (if f m = 0 then 0 else if stL f m * f m < 0 then 1 else 0) := by
  unfold vL stL
  rw [map_snoc, vchg_snoc]

theorem stL_succ (f : ℕ → ℝ) (m : ℕ) :
    stL f (m + 1) = if f m = 0 then stL f m else f m := by
  unfold stL
  rw [map_snoc, lastNZ_snoc]

theorem sign_step (c : ℕ → ℝ) (j : ℕ) (hj : c j ≠ 0)
    (hU : ∀ i < j, ∀ i' < j, c i ≠ 0 → c i' ≠ 0 → 0 < c i * c i')
    (hpre : ∀ i < j, c i ≠ 0 → c i * c j < 0)
    (hex : ∃ i < j, c i ≠ 0) (N : ℕ) (hN : j < N) :
    vchg 0 ((List.range N).map (fun (i : ℕ) => ((i : ℝ) - j) * c i)) + 1
      = vchg 0 ((List.range N).map c) := by
  set c' : ℕ → ℝ := fun (i : ℕ) => ((i : ℝ) - j) * c i with hc'
  have hPU : ∀ a ∈ (List.range j).map c, ∀ b ∈ (List.range j).map c, a ≠ 0 → b ≠ 0 → 0 < a * b := by
    intro a ha b hb ha0 hb0
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hb
    exact hU i (List.mem_range.1 hi) i' (List.mem_range.1 hi') ha0 hb0
  have hPU' : ∀ a ∈ (List.range j).map c', ∀ b ∈ (List.range j).map c', a ≠ 0 → b ≠ 0 → 0 < a * b := by
    intro a ha b hb ha0 hb0
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hb
    have hi1 := List.mem_range.1 hi
    have hi2 := List.mem_range.1 hi'
    have hci : c i ≠ 0 := fun h => ha0 (by simp [hc', h])
    have hci' : c i' ≠ 0 := fun h => hb0 (by simp [hc', h])
    have hpos := hU i hi1 i' hi2 hci hci'
    have hn1 : ((i : ℝ) - j) < 0 := by
      have : (i : ℝ) < j := by exact_mod_cast hi1
      linarith
    have hn2 : ((i' : ℝ) - j) < 0 := by
      have : (i' : ℝ) < j := by exact_mod_cast hi2
      linarith
    have key := mul_pos (mul_pos_of_neg_of_neg hn1 hn2) hpos
    show 0 < (((i : ℝ) - j) * c i) * (((i' : ℝ) - j) * c i')
    nlinarith [key]
  have hv0 : vL c j = 0 := vchg_uniform _ hPU 0 (fun a _ _ => by simp)
  have hv0' : vL c' j = 0 := vchg_uniform _ hPU' 0 (fun a _ _ => by simp)
  obtain ⟨i0, hi0, hci0⟩ := hex
  have hPne : ∃ a ∈ (List.range j).map c, a ≠ 0 :=
    ⟨c i0, List.mem_map.2 ⟨i0, List.mem_range.2 hi0, rfl⟩, hci0⟩
  have hPne' : ∃ a ∈ (List.range j).map c', a ≠ 0 := by
    refine ⟨c' i0, List.mem_map.2 ⟨i0, List.mem_range.2 hi0, rfl⟩, ?_⟩
    intro h
    apply hci0
    have hi0' : (i0 : ℝ) - j ≠ 0 := by
      have : (i0 : ℝ) < j := by exact_mod_cast hi0
      linarith
    have : ((i0 : ℝ) - j) * c i0 = 0 := h
    exact (mul_eq_zero.1 this).resolve_left hi0'
  -- last-nonzero state before j is a nonzero prefix value
  obtain ⟨a, ha, ha0, hla⟩ := lastNZ_spec _ 0 hPne
  obtain ⟨ia, hia, rfl⟩ := List.mem_map.1 ha
  have hstc : stL c j = c ia := by unfold stL; exact hla
  obtain ⟨a', ha', ha0', hla'⟩ := lastNZ_spec _ 0 hPne'
  obtain ⟨ia', hia', rfl⟩ := List.mem_map.1 ha'
  have hstc' : stL c' j = c' ia' := by unfold stL; exact hla'
  have hia_lt : ia < j := List.mem_range.1 hia
  have hia'_lt : ia' < j := List.mem_range.1 hia'
  have hci_a : c ia ≠ 0 := ha0
  have hci_a' : c ia' ≠ 0 := fun h => ha0' (by simp [hc', h])
  have hc'j : c' j = 0 := by simp [hc']
  have key : ∀ n, vL c' (j + 1 + n) + 1 = vL c (j + 1 + n) ∧
      (0 < stL c' (j + 1 + n) * stL c (j + 1 + n) ∨
        (stL c' (j + 1 + n) = 0 ∧ stL c (j + 1 + n) = 0)) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.add_zero]
      rw [vL_succ c' j, vL_succ c j, stL_succ c' j, stL_succ c j, if_pos hc'j, if_neg hj,
        if_pos hc'j, if_neg hj, hv0, hv0', hstc, hstc']
      have hpc : c ia * c j < 0 := hpre ia hia_lt hci_a
      have hpc' : c ia' * c j < 0 := hpre ia' hia'_lt hci_a'
      rw [if_pos hpc]
      refine ⟨by simp, Or.inl ?_⟩
      show 0 < (((ia' : ℝ) - j) * c ia') * c j
      have hn : (ia' : ℝ) - j < 0 := by
        have : (ia' : ℝ) < j := by exact_mod_cast hia'_lt
        linarith
      nlinarith [mul_pos_of_neg_of_neg hn hpc']
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hm : j + 1 + (n + 1) = (j + 1 + n) + 1 := by omega
      rw [hm, vL_succ c' _, vL_succ c _, stL_succ c' _, stL_succ c _]
      set m := j + 1 + n with hmdef
      have hmj : (j : ℝ) < m := by
        have : j < m := by omega
        exact_mod_cast this
      by_cases hcm : c m = 0
      · have hcm' : c' m = 0 := by simp [hc', hcm]
        rw [if_pos hcm, if_pos hcm', if_pos hcm, if_pos hcm']
        exact ⟨by omega, ih2⟩
      · have hl0 : (0 : ℝ) < (m : ℝ) - j := by linarith
        have hcm'eq : c' m = ((m : ℝ) - j) * c m := rfl
        have hcm'ne : c' m ≠ 0 := by
          rw [hcm'eq]
          exact mul_ne_zero (ne_of_gt hl0) hcm
        have hind : (if stL c' m * c' m < 0 then 1 else 0) = (if stL c m * c m < 0 then 1 else 0) := by
          rw [hcm'eq]
          by_cases hh : stL c m * c m < 0
          · rw [if_pos hh, if_pos ((sign_equiv _ _ _ _ ih2 hl0).2 hh)]
          · rw [if_neg hh, if_neg (fun h => hh ((sign_equiv _ _ _ _ ih2 hl0).1 h))]
        rw [if_neg hcm, if_neg hcm'ne, if_neg hcm, if_neg hcm'ne, hind]
        refine ⟨by omega, Or.inl ?_⟩
        rw [hcm'eq]
        have := mul_pos hl0 (mul_self_pos.2 hcm)
        nlinarith [this]
  have hfin := (key (N - (j + 1))).1
  have hNeq : j + 1 + (N - (j + 1)) = N := by omega
  rw [hNeq] at hfin
  exact hfin

theorem no_pos_roots (p : ℝ[X]) (hp : p ≠ 0)
    (h : ¬ ∃ j, p.coeff j ≠ 0 ∧ ∃ i < j, p.coeff i * p.coeff j < 0) :
    posRootSum p = 0 := by
  classical
  have hd : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hp
  have hnn : ∀ i, 0 ≤ p.coeff i * p.coeff p.natDegree := by
    intro i
    by_cases hi : p.coeff i = 0
    · simp [hi]
    · rcases lt_trichotomy i p.natDegree with hlt | heq | hgt
      · by_contra hneg
        push_neg at hneg
        exact h ⟨p.natDegree, hd, i, hlt, hneg⟩
      · rw [heq]
        exact mul_self_nonneg _
      · have : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt hgt
        simp [this]
  unfold posRootSum
  apply Finset.sum_eq_zero
  intro x hx
  exfalso
  rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp] at hx
  obtain ⟨hroot, hpos⟩ := hx
  have hev : p.eval x = 0 := hroot
  have hsum : p.eval x = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i :=
    eval_eq_sum_range (p := p) x
  have hmul : p.coeff p.natDegree * p.eval x
      = ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i * p.coeff p.natDegree) * x ^ i := by
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hle : (p.coeff p.natDegree * p.coeff p.natDegree) * x ^ p.natDegree
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i * p.coeff p.natDegree) * x ^ i :=
    Finset.single_le_sum (f := fun i => (p.coeff i * p.coeff p.natDegree) * x ^ i)
      (fun i _ => mul_nonneg (hnn i) (pow_nonneg hpos.le i)) (Finset.self_mem_range_succ _)
  have hpt : 0 < (p.coeff p.natDegree * p.coeff p.natDegree) * x ^ p.natDegree :=
    mul_pos (mul_self_pos.2 hd) (pow_pos hpos _)
  rw [hev, mul_zero] at hmul
  linarith

theorem descartes_aux : ∀ v : ℕ, ∀ p : ℝ[X], p ≠ 0 → Vp p = v → posRootSum p ≤ v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro p hp hv
  classical
  by_cases hex : ∃ j, p.coeff j ≠ 0 ∧ ∃ i < j, p.coeff i * p.coeff j < 0
  · have hj := Nat.find_spec hex
    have hmin : ∀ m < Nat.find hex, ¬ (p.coeff m ≠ 0 ∧ ∃ i < m, p.coeff i * p.coeff m < 0) :=
      fun m hm => Nat.find_min hex hm
    obtain ⟨hcj, i0, hi0, hneg0⟩ := hj
    set j := Nat.find hex with hjdef
    have hU : ∀ i < j, ∀ i' < j, p.coeff i ≠ 0 → p.coeff i' ≠ 0 → 0 < p.coeff i * p.coeff i' := by
      intro i hi i' hi' hci hci'
      rcases lt_trichotomy i i' with h | h | h
      · have hnn : 0 ≤ p.coeff i * p.coeff i' := by
          by_contra hneg
          push_neg at hneg
          exact hmin i' hi' ⟨hci', i, h, hneg⟩
        exact lt_of_le_of_ne hnn (mul_ne_zero hci hci').symm
      · subst h
        exact mul_self_pos.2 hci
      · have hnn : 0 ≤ p.coeff i' * p.coeff i := by
          by_contra hneg
          push_neg at hneg
          exact hmin i hi ⟨hci, i', h, hneg⟩
        rw [mul_comm]
        exact lt_of_le_of_ne hnn (mul_ne_zero hci' hci).symm
    have hci0ne : p.coeff i0 ≠ 0 := fun h => by simp [h] at hneg0
    have hpre : ∀ i < j, p.coeff i ≠ 0 → p.coeff i * p.coeff j < 0 := by
      intro i hi hci
      have hpos := hU i hi i0 hi0 hci hci0ne
      have hsq : 0 < p.coeff i0 * p.coeff i0 := mul_self_pos.2 hci0ne
      have hh : (p.coeff i * p.coeff i0) * (p.coeff i0 * p.coeff j) < 0 :=
        mul_neg_of_pos_of_neg hpos hneg0
      nlinarith [hh, hsq]
    have hex' : ∃ i < j, p.coeff i ≠ 0 := ⟨i0, hi0, hci0ne⟩
    have hD : dOp j p ≠ 0 := by
      intro h
      have hc := coeff_dOp j p i0
      rw [h, coeff_zero] at hc
      have hlt : (i0 : ℝ) < j := by exact_mod_cast hi0
      have hn : (i0 : ℝ) - j ≠ 0 := sub_ne_zero.2 (ne_of_lt hlt)
      exact mul_ne_zero hn hci0ne hc.symm
    have hjle : j ≤ p.natDegree := le_natDegree_of_ne_zero hcj
    set N := p.natDegree + (dOp j p).natDegree + 2 with hNdef
    have hjN : j < N := by omega
    have hsign := sign_step p.coeff j hcj hU hpre hex' N hjN
    have hmapD : (List.range N).map (fun (i : ℕ) => ((i : ℝ) - j) * p.coeff i)
        = (List.range N).map (dOp j p).coeff := by
      congr 1
      funext i
      rw [coeff_dOp]
    have hVD : Vp (dOp j p) + 1 = Vp p := by
      rw [← Vp_eq (dOp j p) N (by omega), ← Vp_eq p N (by omega)]
      rw [hmapD] at hsign
      exact hsign
    have hDv : Vp (dOp j p) < v := by omega
    have ih' := ih (Vp (dOp j p)) hDv (dOp j p) hD rfl
    have hdrop := posRootSum_drop p j hp hD
    omega
  · have h0 := no_pos_roots p hp hex
    omega

theorem descartes_rule (p : ℝ[X]) (hp : p ≠ 0) : posRootSum p ≤ Vp p :=
  descartes_aux (Vp p) p hp rfl
