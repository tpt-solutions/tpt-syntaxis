import Mathlib

open Finset

namespace MuirheadGen

variable {n : ℕ}

noncomputable def E (L : Fin n → ℝ) (c : ℕ → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, c ((σ i : Fin n) : ℕ) * L i

noncomputable def G (L : Fin n → ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), Real.exp (E L c σ)

noncomputable def permF (c : ℕ → ℝ) (π : Equiv.Perm (Fin n)) : ℕ → ℝ :=
  fun x => if h : x < n then c ((π ⟨x, h⟩ : Fin n) : ℕ) else c x

theorem E_comb (L : Fin n → ℝ) (c d : ℕ → ℝ) (lam : ℝ) (σ : Equiv.Perm (Fin n)) :
    E L (fun x => lam * c x + (1 - lam) * d x) σ = lam * E L c σ + (1 - lam) * E L d σ := by
  unfold E
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem G_convex (L : Fin n → ℝ) (c d : ℕ → ℝ) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    G L (fun x => lam * c x + (1 - lam) * d x) ≤ lam * G L c + (1 - lam) * G L d := by
  unfold G
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  rw [E_comb]
  have := convexOn_exp.2 (Set.mem_univ (E L c σ)) (Set.mem_univ (E L d σ))
    h0 (by linarith : (0 : ℝ) ≤ 1 - lam) (by ring)
  simpa [smul_eq_mul] using this

theorem G_permF (L : Fin n → ℝ) (c : ℕ → ℝ) (π : Equiv.Perm (Fin n)) :
    G L (permF c π) = G L c := by
  unfold G
  have hE : ∀ σ : Equiv.Perm (Fin n), E L (permF c π) σ = E L c (π * σ) := by
    intro σ
    unfold E permF
    refine sum_congr rfl fun i _ => ?_
    simp [Equiv.Perm.mul_apply]
  simp only [hE]
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun σ => Real.exp (E L c σ))

theorem G_transfer (L : Fin n → ℝ) (c c' : ℕ → ℝ) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (π : Equiv.Perm (Fin n)) (hc' : ∀ x, c' x = lam * c x + (1 - lam) * permF c π x) :
    G L c' ≤ G L c := by
  have hfun : c' = fun x => lam * c x + (1 - lam) * permF c π x := funext hc'
  rw [hfun]
  calc G L (fun x => lam * c x + (1 - lam) * permF c π x)
      ≤ lam * G L c + (1 - lam) * G L (permF c π) := G_convex L c (permF c π) lam h0 h1
    _ = G L c := by rw [G_permF]; ring

noncomputable def PS (c : ℕ → ℝ) (m : ℕ) : ℝ := ∑ i ∈ range m, c i

noncomputable def UN (m : ℕ) (b c : ℕ → ℝ) : Finset ℕ := (range m).filter (fun i => c i ≠ b i)

theorem sum_ge_at (d : ℕ → ℝ) (m k : ℕ) (hk : k ∈ range m)
    (hnn : ∀ i ∈ range m, i ≠ k → 0 ≤ d i) : d k ≤ ∑ i ∈ range m, d i := by
  rw [← add_sum_erase (range m) d hk]
  have : 0 ≤ ∑ i ∈ (range m).erase k, d i :=
    sum_nonneg fun i hi => hnn i (mem_of_mem_erase hi) (ne_of_mem_erase hi)
  linarith

theorem step_lemma (L : Fin n → ℝ) (b c : ℕ → ℝ)
    (hb : ∀ i j, i ≤ j → j < n → b j ≤ b i)
    (hpre : ∀ m ≤ n, PS b m ≤ PS c m) (htot : PS b n = PS c n)
    (hne : (UN n b c).Nonempty) :
    ∃ c' : ℕ → ℝ, (∀ m ≤ n, PS b m ≤ PS c' m) ∧ PS b n = PS c' n ∧
      (UN n b c').card < (UN n b c).card ∧ G L c' ≤ G L c := by
  classical
  set k := (UN n b c).min' hne
  have hkU : k ∈ UN n b c := min'_mem _ hne
  have hkmem := mem_filter.mp hkU
  have hkn : k < n := mem_range.mp hkmem.1
  have hck : c k ≠ b k := hkmem.2
  have hkmin : ∀ i, i < n → c i ≠ b i → k ≤ i := fun i hi hne' =>
    min'_le _ _ (mem_filter.mpr ⟨mem_range.mpr hi, hne'⟩)
  have hmatch : ∀ i, i < k → c i = b i := by
    intro i hi
    by_contra h
    have := hkmin i (by omega) h
    omega
  have hsumk : ∑ i ∈ range k, c i = ∑ i ∈ range k, b i :=
    sum_congr rfl fun i hi => hmatch i (mem_range.mp hi)
  have hkgt : b k < c k := by
    have h1 := hpre (k + 1) (by omega)
    unfold PS at h1
    rw [sum_range_succ, sum_range_succ, hsumk] at h1
    have hle : b k ≤ c k := by linarith
    exact lt_of_le_of_ne hle (Ne.symm hck)
  have hex : ∃ j, k < j ∧ j < n ∧ c j < b j := by
    by_contra hno
    push_neg at hno
    have hnn : ∀ i ∈ range n, i ≠ k → 0 ≤ c i - b i := by
      intro i hi hik
      have hin := mem_range.mp hi
      rcases lt_or_gt_of_ne hik with h | h
      · rw [hmatch i h]; simp
      · have := hno i h hin; linarith
    have hs := sum_ge_at (fun i => c i - b i) n k (mem_range.mpr hkn) hnn
    have hzero : ∑ i ∈ range n, (c i - b i) = 0 := by
      rw [sum_sub_distrib]
      unfold PS at htot
      linarith
    simp only at hs
    linarith
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.find hex := ⟨_, rfl⟩
  have hjspec : k < j ∧ j < n ∧ c j < b j := by rw [hj]; exact Nat.find_spec hex
  have hjmin : ∀ i, i < j → ¬ (k < i ∧ i < n ∧ c i < b i) := by
    intro i hi
    rw [hj] at hi
    exact Nat.find_min hex hi
  obtain ⟨hkj, hjn, hcj⟩ := hjspec
  have hbjk : b j ≤ b k := hb k j (le_of_lt hkj) hjn
  have hgap : 0 < c k - c j := by linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (c k - b k) (b j - c j) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδdef]; exact lt_min (by linarith) (by linarith)
  have hδk : δ ≤ c k - b k := by rw [hδdef]; exact min_le_left _ _
  have hδj : δ ≤ b j - c j := by rw [hδdef]; exact min_le_right _ _
  have hδgap : δ ≤ c k - c j := by linarith
  obtain ⟨lam, hlamdef⟩ : ∃ lam, lam = 1 - δ / (c k - c j) := ⟨_, rfl⟩
  have hq0 : 0 ≤ δ / (c k - c j) := div_nonneg hδpos.le hgap.le
  have hq1 : δ / (c k - c j) ≤ 1 := (div_le_one hgap).mpr hδgap
  have hlam0 : 0 ≤ lam := by rw [hlamdef]; linarith
  have hlam1 : lam ≤ 1 := by rw [hlamdef]; linarith
  have hqmul : δ / (c k - c j) * (c k - c j) = δ := div_mul_cancel₀ δ hgap.ne'
  have hlamk : lam * c k + (1 - lam) * c j = c k - δ := by
    rw [hlamdef]
    linear_combination (-1 : ℝ) * hqmul
  have hlamj : lam * c j + (1 - lam) * c k = c j + δ := by
    rw [hlamdef]
    linear_combination hqmul
  obtain ⟨c', hc'def⟩ : ∃ c' : ℕ → ℝ, c' = fun x => if x = k then c k - δ else if x = j then c j + δ else c x :=
    ⟨_, rfl⟩
  have hc'k : c' k = c k - δ := by rw [hc'def]; simp
  have hc'j : c' j = c j + δ := by rw [hc'def]; simp [hkj.ne']
  have hc'other : ∀ x, x ≠ k → x ≠ j → c' x = c x := by
    intro x h1 h2
    rw [hc'def]
    simp [h1, h2]
  obtain ⟨τ, hτdef⟩ : ∃ τ : Equiv.Perm (Fin n), τ = Equiv.swap ⟨k, hkn⟩ ⟨j, hjn⟩ := ⟨_, rfl⟩
  have hτk : permF c τ k = c j := by
    unfold permF
    rw [dif_pos hkn, hτdef]
    simp [Equiv.swap_apply_left]
  have hτj : permF c τ j = c k := by
    unfold permF
    rw [dif_pos hjn, hτdef]
    simp [Equiv.swap_apply_right]
  have hτo : ∀ x, x ≠ k → x ≠ j → permF c τ x = c x := by
    intro x h1 h2
    unfold permF
    by_cases hxn : x < n
    · rw [dif_pos hxn]
      have hfix : τ ⟨x, hxn⟩ = ⟨x, hxn⟩ := by
        rw [hτdef, Equiv.swap_apply_of_ne_of_ne]
        · intro h; apply h1; simpa using congrArg Fin.val h
        · intro h; apply h2; simpa using congrArg Fin.val h
      simp [hfix]
    · rw [dif_neg hxn]
  have hrel : ∀ x, c' x = lam * c x + (1 - lam) * permF c τ x := by
    intro x
    by_cases hxk : x = k
    · rw [hxk, hτk, hc'k]
      linarith [hlamk]
    · by_cases hxj : x = j
      · rw [hxj, hτj, hc'j]
        linarith [hlamj]
      · rw [hc'other x hxk hxj, hτo x hxk hxj]
        ring
  have hG : G L c' ≤ G L c := G_transfer L c c' lam hlam0 hlam1 τ hrel
  have hrepr : ∀ x, c' x = c x + (if x = j then δ else 0) - (if x = k then δ else 0) := by
    intro x
    by_cases hxk : x = k
    · rw [hxk, hc'k]
      simp [hkj.ne]
    · by_cases hxj : x = j
      · rw [hxj, hc'j]
        simp [hkj.ne']
      · rw [hc'other x hxk hxj]
        simp [hxk, hxj]
  have hite : ∀ a m : ℕ, ∑ x ∈ range m, (if x = a then δ else 0) = if a < m then δ else 0 := by
    intro a m
    rw [Finset.sum_ite_eq']
    simp [mem_range]
  have hPS : ∀ m, PS c' m = PS c m + (if j < m then δ else 0) - (if k < m then δ else 0) := by
    intro m
    unfold PS
    simp only [hrepr]
    rw [sum_sub_distrib, sum_add_distrib, hite, hite]
  refine ⟨c', ?_, ?_, ?_, hG⟩
  · intro m hm
    rw [hPS m]
    split_ifs with h1 h2 h2
    · linarith [hpre m hm]
    · omega
    · have hnn : ∀ i ∈ range m, i ≠ k → 0 ≤ c i - b i := by
        intro i hi hik
        have him : i < m := mem_range.mp hi
        rcases lt_or_gt_of_ne hik with h | h
        · rw [hmatch i h]; simp
        · have hij : i < j := by omega
          by_contra hneg
          exact hjmin i hij ⟨h, by omega, by linarith⟩
      have hs := sum_ge_at (fun i => c i - b i) m k (mem_range.mpr h2) hnn
      simp only at hs
      have hsub : ∑ i ∈ range m, (c i - b i) = PS c m - PS b m := by
        unfold PS
        rw [sum_sub_distrib]
      linarith
    · linarith [hpre m hm]
  · rw [hPS n, if_pos hjn, if_pos hkn]
    unfold PS at htot ⊢
    linarith
  · have hsub : UN n b c' ⊆ UN n b c := by
      intro i hi
      simp only [UN, mem_filter, mem_range] at hi ⊢
      refine ⟨hi.1, ?_⟩
      by_cases hik : i = k
      · rw [hik]; exact hck
      · by_cases hij : i = j
        · rw [hij]; exact ne_of_lt hcj
        · rw [hc'other i hik hij] at hi
          exact hi.2
    have hδcase : δ = c k - b k ∨ δ = b j - c j := by
      rw [hδdef]
      rcases le_total (c k - b k) (b j - c j) with h | h
      · left; exact min_eq_left h
      · right; exact min_eq_right h
    have hss : UN n b c' ⊂ UN n b c := by
      rw [Finset.ssubset_iff_of_subset hsub]
      rcases hδcase with h | h
      · refine ⟨k, hkU, ?_⟩
        intro hk'
        simp only [UN, mem_filter, mem_range] at hk'
        apply hk'.2
        rw [hc'k, h]
        ring
      · refine ⟨j, ?_, ?_⟩
        · simp only [UN, mem_filter, mem_range]
          exact ⟨hjn, ne_of_lt hcj⟩
        · intro hj'
          simp only [UN, mem_filter, mem_range] at hj'
          apply hj'.2
          rw [hc'j, h]
          ring
    exact Finset.card_lt_card hss

theorem chain (L : Fin n → ℝ) (b : ℕ → ℝ) (hb : ∀ i j, i ≤ j → j < n → b j ≤ b i) :
    ∀ N (c : ℕ → ℝ), (∀ m ≤ n, PS b m ≤ PS c m) → PS b n = PS c n →
      (UN n b c).card = N → G L b ≤ G L c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro c hpre htot hN
    by_cases hne : (UN n b c).Nonempty
    · obtain ⟨c', hpre', htot', hcard, hG⟩ := step_lemma L b c hb hpre htot hne
      exact (ih _ (by rw [← hN]; exact hcard) c' hpre' htot' rfl).trans hG
    · have hempty : UN n b c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hcb : ∀ i < n, c i = b i := by
        intro i hi
        by_contra h
        have hmem : i ∈ UN n b c := mem_filter.mpr ⟨mem_range.mpr hi, h⟩
        rw [hempty] at hmem
        simp at hmem
      have hEq : G L c = G L b := by
        unfold G E
        refine sum_congr rfl fun σ _ => ?_
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [hcb _ (σ i).isLt]
      exact le_of_eq hEq.symm

theorem muirhead (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (a b : ℕ → ℝ)
    (hb : ∀ i j, i ≤ j → j < n → b j ≤ b i)
    (hpre : ∀ m ≤ n, PS b m ≤ PS a m) (htot : PS b n = PS a n) :
    ∑ σ : Equiv.Perm (Fin n), ∏ i, (x i) ^ (b ((σ i : Fin n) : ℕ)) ≤
      ∑ σ : Equiv.Perm (Fin n), ∏ i, (x i) ^ (a ((σ i : Fin n) : ℕ)) := by
  have hrw : ∀ (c : ℕ → ℝ) (σ : Equiv.Perm (Fin n)),
      ∏ i, (x i) ^ (c ((σ i : Fin n) : ℕ)) = Real.exp (E (fun i => Real.log (x i)) c σ) := by
    intro c σ
    unfold E
    rw [Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [Real.rpow_def_of_pos (hx i), mul_comm]
  simp only [hrw]
  exact chain (fun i => Real.log (x i)) b hb _ a hpre htot rfl

theorem top_le (a : ℕ → ℝ) (n : ℕ) (hanti : ∀ i j, i ≤ j → j < n → a j ≤ a i) :
    ∀ m (T : Finset ℕ), T ⊆ range n → T.card = m → ∑ i ∈ T, a i ≤ ∑ i ∈ range m, a i := by
  intro m
  induction m with
  | zero =>
    intro T _ hT
    rw [card_eq_zero] at hT
    subst hT
    simp
  | succ m ih =>
    intro T hTn hT
    have hne : T.Nonempty := by rw [← card_pos]; omega
    set t := T.max' hne
    have htT : t ∈ T := max'_mem T hne
    have htn : t < n := mem_range.mp (hTn htT)
    have hsub : T.erase t ⊆ range n := fun y hy => hTn (mem_of_mem_erase hy)
    have hcard' : (T.erase t).card = m := by rw [card_erase_of_mem htT]; omega
    have hIH := ih (T.erase t) hsub hcard'
    have hmt : m ≤ t := by
      have hsubt : T ⊆ range (t + 1) := fun y hy => by
        rw [mem_range]
        have := le_max' T y hy
        omega
      have := card_le_card hsubt
      rw [card_range, hT] at this
      omega
    have hat : a t ≤ a m := hanti m t hmt htn
    rw [← add_sum_erase T a htT, sum_range_succ]
    linarith

noncomputable def gfun (σ : Equiv.Perm (Fin n)) (x : ℕ) : ℕ :=
  if h : x < n then ((σ ⟨x, h⟩ : Fin n) : ℕ) else x

theorem gfun_inv (σ : Equiv.Perm (Fin n)) (y : ℕ) (hy : y < n) :
    gfun σ (gfun σ.symm y) = y := by
  have h2 : ((σ.symm ⟨y, hy⟩ : Fin n) : ℕ) < n := (σ.symm ⟨y, hy⟩).isLt
  unfold gfun
  rw [dif_pos hy, dif_pos h2]
  simp

theorem reindex_sum (σ : Equiv.Perm (Fin n)) (a : ℕ → ℝ) (T : Finset ℕ) (hT : T ⊆ range n) :
    ∑ y ∈ T.image (gfun σ.symm), a (gfun σ y) = ∑ y ∈ T, a y := by
  have hinj : ∀ y1 ∈ T, ∀ y2 ∈ T, gfun σ.symm y1 = gfun σ.symm y2 → y1 = y2 := by
    intro y1 h1 y2 h2 heq
    calc y1 = gfun σ (gfun σ.symm y1) := (gfun_inv σ y1 (mem_range.mp (hT h1))).symm
      _ = gfun σ (gfun σ.symm y2) := by rw [heq]
      _ = y2 := gfun_inv σ y2 (mem_range.mp (hT h2))
  rw [sum_image hinj]
  refine sum_congr rfl fun y hy => ?_
  rw [gfun_inv σ y (mem_range.mp (hT hy))]

theorem exists_sort (a : ℕ → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, i ≤ j → j < n → a (gfun σ j) ≤ a (gfun σ i) := by
  let f : Fin n → ℝ := fun i => -a (i : ℕ)
  refine ⟨Tuple.sort f, fun i j hij hjn => ?_⟩
  have hin : i < n := by omega
  have h := Tuple.monotone_sort f (show (⟨i, hin⟩ : Fin n) ≤ ⟨j, hjn⟩ from Fin.mk_le_mk.mpr hij)
  simp only [Function.comp, f] at h
  simp only [gfun, dif_pos hin, dif_pos hjn]
  linarith

theorem gfun_lt_of (σ : Equiv.Perm (Fin n)) (z : ℕ) (hz : z < n) : gfun σ z < n := by
  unfold gfun
  rw [dif_pos hz]
  exact (σ _).isLt

theorem rpow_eq (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (c : ℕ → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∏ i, (x i) ^ (c ((σ i : Fin n) : ℕ)) = Real.exp (E (fun i => Real.log (x i)) c σ) := by
  unfold E
  rw [Real.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (hx i), mul_comm]

theorem muirhead_full (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (a b : ℕ → ℝ)
    (hb : ∀ i j, i ≤ j → j < n → b j ≤ b i)
    (hmaj : ∀ m ≤ n, ∃ T : Finset ℕ, T ⊆ range n ∧ T.card = m ∧ PS b m ≤ ∑ i ∈ T, a i)
    (htot : PS b n = PS a n) :
    ∑ σ : Equiv.Perm (Fin n), ∏ i, (x i) ^ (b ((σ i : Fin n) : ℕ)) ≤
      ∑ σ : Equiv.Perm (Fin n), ∏ i, (x i) ^ (a ((σ i : Fin n) : ℕ)) := by
  obtain ⟨σ, hσ⟩ := exists_sort (n := n) a
  set a' : ℕ → ℝ := fun y => a (gfun σ y) with ha'def
  have hanti : ∀ i j, i ≤ j → j < n → a' j ≤ a' i := hσ
  have hpre : ∀ m ≤ n, PS b m ≤ PS a' m := by
    intro m hm
    obtain ⟨T, hT, hcard, hle⟩ := hmaj m hm
    have h1 : ∑ y ∈ T.image (gfun σ.symm), a' y = ∑ i ∈ T, a i := reindex_sum σ a T hT
    have hinj : Set.InjOn (gfun σ.symm) ↑T := by
      intro y1 h1 y2 h2 heq
      have h1' := Finset.mem_coe.mp h1
      have h2' := Finset.mem_coe.mp h2
      calc y1 = gfun σ (gfun σ.symm y1) := (gfun_inv σ y1 (mem_range.mp (hT h1'))).symm
        _ = gfun σ (gfun σ.symm y2) := by rw [heq]
        _ = y2 := gfun_inv σ y2 (mem_range.mp (hT h2'))
    have hcard' : (T.image (gfun σ.symm)).card = m := by
      rw [card_image_of_injOn hinj, hcard]
    have hsub : T.image (gfun σ.symm) ⊆ range n := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (gfun_lt_of σ.symm z (mem_range.mp (hT hz)))
    have h2 := top_le a' n hanti m (T.image (gfun σ.symm)) hsub hcard'
    calc PS b m ≤ ∑ i ∈ T, a i := hle
      _ = ∑ y ∈ T.image (gfun σ.symm), a' y := h1.symm
      _ ≤ ∑ i ∈ range m, a' i := h2
  have htot' : PS b n = PS a' n := by
    have hsa : ∑ y ∈ range n, a' y = ∑ y ∈ range n, a y := by
      rw [← Fin.sum_univ_eq_sum_range (fun y => a' y) n,
        ← Fin.sum_univ_eq_sum_range (fun y => a y) n]
      have hfa : ∀ i : Fin n, a' (i : ℕ) = a ((σ i : Fin n) : ℕ) := fun i => by
        simp [ha'def, gfun, i.isLt]
      simp only [hfa]
      exact Equiv.sum_comp σ (fun i : Fin n => a (i : ℕ))
    have htot0 : ∑ i ∈ range n, b i = ∑ i ∈ range n, a i := htot
    unfold PS
    rw [hsa]
    exact htot0
  have hG := chain (fun i => Real.log (x i)) b hb _ a' hpre htot' rfl
  have hperm : G (fun i => Real.log (x i)) a' = G (fun i => Real.log (x i)) a := by
    have hfun : a' = permF a σ := by
      funext y
      by_cases hy : y < n
      · simp [ha'def, gfun, permF, hy]
      · simp [ha'def, gfun, permF, hy]
    rw [hfun]
    exact G_permF _ a σ
  simp only [rpow_eq x hx]
  exact hG.trans hperm.le

end MuirheadGen
