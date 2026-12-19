import Mathlib

namespace EulerPartition

theorem pow_sum_bound (N : ℕ) (e : ℕ → ℕ) (he : ∀ j, e j ≤ 1) :
    ∑ j ∈ Finset.range N, 2 ^ j * e j < 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := he N
    have h2 : 2 ^ N * e N ≤ 2 ^ N := by
      calc 2 ^ N * e N ≤ 2 ^ N * 1 := Nat.mul_le_mul_left _ h1
        _ = 2 ^ N := mul_one _
    omega

theorem bit_digit (N : ℕ) (e : ℕ → ℕ) (he : ∀ j, e j ≤ 1) :
    ∀ v, v < N → (∑ j ∈ Finset.range N, 2 ^ j * e j) / 2 ^ v % 2 = e v := by
  induction N with
  | zero => intro v hv; omega
  | succ N ih =>
    intro v hv
    rw [Finset.sum_range_succ]
    have hpos : 0 < 2 ^ v := pow_pos (by norm_num) v
    rcases Nat.lt_or_ge v N with hvN | hvN
    · have hsplit : 2 ^ N * e N = 2 ^ v * (2 ^ (N - v) * e N) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hvN.le]
      have hT : 2 ^ (N - v) * e N = 2 * (2 ^ (N - v - 1) * e N) := by
        have : 2 ^ (N - v) = 2 * 2 ^ (N - v - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [this]; ring
      have hih := ih v hvN
      rw [hsplit, Nat.add_mul_div_left _ _ hpos, hT]
      generalize (∑ j ∈ Finset.range N, 2 ^ j * e j) / 2 ^ v = a at *
      generalize 2 ^ (N - v - 1) * e N = b
      omega
    · have hvEq : v = N := by omega
      subst hvEq
      have hb := pow_sum_bound v e he
      rcases (by have := he v; omega : e v = 0 ∨ e v = 1) with h0 | h1
      · simp [h0, Nat.div_eq_of_lt hb]
      · rw [h1, mul_one, Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]

theorem bsum (N x : ℕ) (hx : x < 2 ^ N) :
    ∑ j ∈ Finset.range N, 2 ^ j * (x / 2 ^ j % 2) = x := by
  induction N generalizing x with
  | zero => simp at hx; simp [hx]
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have hx2 : x / 2 < 2 ^ N := by
      rw [pow_succ] at hx
      omega
    have ih' := ih (x / 2) hx2
    have e1 : ∀ j, x / 2 ^ (j + 1) = x / 2 / 2 ^ j := fun j => by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have hstep : ∀ j ∈ Finset.range N, 2 ^ (j + 1) * (x / 2 ^ (j + 1) % 2)
        = 2 * (2 ^ j * (x / 2 / 2 ^ j % 2)) := by
      intro j _
      rw [e1 j, pow_succ]
      ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih']
    simp only [pow_zero, one_mul, Nat.div_one]
    omega


theorem lt_two_pow_le (x n : ℕ) (hx : x ≤ n) : x < 2 ^ (n + 1) := by
  have h1 := Nat.lt_two_pow n
  have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

def opart (k : ℕ) : ℕ := k / 2 ^ k.factorization 2

theorem fac_odd_mul (j m : ℕ) (hm : m % 2 = 1) : (2 ^ j * m).factorization 2 = j := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have h2 : ¬ 2 ∣ m := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hm0, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd h2]
  simp

theorem opart_mul_odd (j m : ℕ) (hm : m % 2 = 1) : opart (2 ^ j * m) = m := by
  unfold opart
  rw [fac_odd_mul j m hm]
  exact Nat.mul_div_cancel_left m (pow_pos (by norm_num) j)

theorem opart_odd (k : ℕ) (hk : k ≠ 0) : opart k % 2 = 1 := by
  have h := Nat.not_dvd_ord_compl Nat.prime_two hk
  unfold opart
  rw [Nat.dvd_iff_mod_eq_zero] at h
  omega

theorem decomp_k (k : ℕ) (hk : k ≠ 0) : 2 ^ k.factorization 2 * opart k = k :=
  Nat.mul_div_cancel' (Nat.ord_proj_dvd k 2)

def ODDS (n : ℕ) : Set (ℕ → ℕ) :=
  {c | (∀ k, c k ≠ 0 → k % 2 = 1 ∧ k ≤ n) ∧ ∑ k ∈ Finset.range (n + 1), k * c k = n}

def DISTS (n : ℕ) : Set (ℕ → ℕ) :=
  {d | (∀ k, d k ≠ 0 → 0 < k ∧ k ≤ n) ∧ (∀ k, d k ≤ 1) ∧
    ∑ k ∈ Finset.range (n + 1), k * d k = n}

def PhiM (c : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k ≠ 0 ∧ (c (opart k) / 2 ^ k.factorization 2) % 2 = 1 then 1 else 0

def PsiM (n : ℕ) (d : ℕ → ℕ) (m : ℕ) : ℕ :=
  if m % 2 = 1 then ∑ j ∈ Finset.range (n + 1), 2 ^ j * d (2 ^ j * m) else 0

theorem mc_le {n : ℕ} {c : ℕ → ℕ} (hc : c ∈ ODDS n) (m : ℕ) (hm : m ≤ n) :
    m * c m ≤ n := by
  rw [← hc.2]
  exact Finset.single_le_sum (f := fun k => k * c k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

theorem val_le {n : ℕ} {c : ℕ → ℕ} (hc : c ∈ ODDS n) (m : ℕ) (hcm : c m ≠ 0) :
    m % 2 = 1 ∧ m ≤ n ∧ c m ≤ n := by
  have hmn := hc.1 m hcm
  have h1 : 1 ≤ m := by have := hmn.1; omega
  have hmc := mc_le hc m hmn.2
  exact ⟨hmn.1, hmn.2, by nlinarith⟩

theorem bit_phi (c : ℕ → ℕ) (j m : ℕ) (hm : m % 2 = 1) :
    PhiM c (2 ^ j * m) = c m / 2 ^ j % 2 := by
  unfold PhiM
  rw [fac_odd_mul j m hm, opart_mul_odd j m hm]
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hne : 2 ^ j * m ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) hm0
  by_cases hb : c m / 2 ^ j % 2 = 1
  · rw [if_pos ⟨hne, hb⟩, hb]
  · rw [if_neg (fun h => hb h.2)]
    omega

theorem phi_le {n : ℕ} {c : ℕ → ℕ} (hc : c ∈ ODDS n) (k : ℕ) (hk : PhiM c k ≠ 0) :
    0 < k ∧ k ≤ n := by
  unfold PhiM at hk
  by_cases hcond : k ≠ 0 ∧ (c (opart k) / 2 ^ k.factorization 2) % 2 = 1
  · have hk0 := hcond.1
    refine ⟨Nat.pos_of_ne_zero hk0, ?_⟩
    have hcm : c (opart k) ≠ 0 := by
      intro h; rw [h] at hcond; simp at hcond
    have hle2 : 2 ^ k.factorization 2 ≤ c (opart k) := by
      by_contra h
      push_neg at h
      rw [Nat.div_eq_of_lt h] at hcond
      simp at hcond
    obtain ⟨hmodd, hmn, _⟩ := val_le hc (opart k) hcm
    have hmc := mc_le hc (opart k) hmn
    have h1 : 2 ^ k.factorization 2 * opart k ≤ c (opart k) * opart k :=
      Nat.mul_le_mul_right _ hle2
    calc k = 2 ^ k.factorization 2 * opart k := (decomp_k k hk0).symm
      _ ≤ c (opart k) * opart k := h1
      _ = opart k * c (opart k) := mul_comm _ _
      _ ≤ n := hmc
  · exact absurd (by rw [if_neg hcond]) hk

theorem sum_split (n N : ℕ) (g : ℕ → ℕ) (hg0 : g 0 = 0) (hg : ∀ k, n < k → g k = 0)
    (hN : n < 2 ^ N) :
    ∑ k ∈ Finset.range (n + 1), g k =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m => m % 2 = 1), ∑ j ∈ Finset.range N, g (2 ^ j * m) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij_ne_zero (fun p _ _ => 2 ^ p.2 * p.1)
  · intro p h1 h2
    rw [Finset.mem_range]
    by_contra hc
    exact h2 (hg _ (Nat.lt_of_succ_le (not_lt.mp hc)))
  · intro p1 h1 _ p2 h2 _ heq
    have hodd1 : p1.1 % 2 = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    have hodd2 : p2.1 % 2 = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    have e1 := congrArg (fun x => x.factorization 2) heq
    simp only at e1
    rw [fac_odd_mul _ _ hodd1, fac_odd_mul _ _ hodd2] at e1
    have hpos : 0 < 2 ^ p1.2 := pow_pos (by norm_num) _
    have e2 : p1.1 = p2.1 := by
      rw [← e1] at heq
      exact Nat.eq_of_mul_eq_mul_left hpos heq
    exact Prod.ext e2 e1
  · intro b hb hgb
    have hb0 : b ≠ 0 := fun h => hgb (by rw [h]; exact hg0)
    have hbn : b ≤ n := by have := Finset.mem_range.mp hb; omega
    have hfac : b.factorization 2 < N := by
      by_contra h
      push_neg at h
      have h1 : 2 ^ N ≤ 2 ^ b.factorization 2 := Nat.pow_le_pow_right (by norm_num) h
      have h2 : 2 ^ b.factorization 2 ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (Nat.ord_proj_dvd b 2)
      omega
    refine ⟨(opart b, b.factorization 2), ?_, ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨?_, opart_odd b hb0⟩, hfac⟩
      have : opart b ≤ b := Nat.div_le_self _ _
      omega
    · show g (2 ^ b.factorization 2 * opart b) ≠ 0
      rw [decomp_k b hb0]
      exact hgb
    · show 2 ^ b.factorization 2 * opart b = b
      exact decomp_k b hb0
  · intro _ _ _
    rfl

theorem phi_mem {n : ℕ} {c : ℕ → ℕ} (hc : c ∈ ODDS n) : PhiM c ∈ DISTS n := by
  refine ⟨fun k hk => phi_le hc k hk, fun k => ?_, ?_⟩
  · unfold PhiM
    split_ifs <;> norm_num
  · have hsplit : ∑ k ∈ Finset.range (n + 1), k * PhiM c k =
        ∑ m ∈ (Finset.range (n + 1)).filter (fun m => m % 2 = 1),
          ∑ j ∈ Finset.range (n + 1), 2 ^ j * m * PhiM c (2 ^ j * m) :=
      sum_split n (n + 1) (fun k => k * PhiM c k) (by simp)
        (fun k hk => by
          have : PhiM c k = 0 := by
            by_contra h
            have := (phi_le hc k h).2
            omega
          simp [this])
        (lt_two_pow_le n n le_rfl)
    have hfilt : ∑ m ∈ (Finset.range (n + 1)).filter (fun m => m % 2 = 1),
          ∑ j ∈ Finset.range (n + 1), 2 ^ j * m * PhiM c (2 ^ j * m) =
        ∑ m ∈ (Finset.range (n + 1)).filter (fun m => m % 2 = 1), m * c m := by
      apply Finset.sum_congr rfl
      intro m hm
      have hmodd := (Finset.mem_filter.mp hm).2
      have hcn : c m ≤ n := by
        by_cases h0 : c m = 0
        · rw [h0]; exact Nat.zero_le _
        · exact (val_le hc m h0).2.2
      have hlt : c m < 2 ^ (n + 1) := lt_two_pow_le _ _ hcn
      have hsum : ∑ j ∈ Finset.range (n + 1), 2 ^ j * m * PhiM c (2 ^ j * m) =
          m * ∑ j ∈ Finset.range (n + 1), 2 ^ j * (c m / 2 ^ j % 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [bit_phi c j m hmodd]
        ring
      rw [hsum, bsum (n + 1) (c m) hlt]
    rw [hsplit, hfilt, Finset.sum_filter_of_ne (fun x _ hx => (val_le hc x (fun h => hx (by rw [h, mul_zero]))).1)]
    exact hc.2

theorem psi_phi {n : ℕ} {c : ℕ → ℕ} (hc : c ∈ ODDS n) : PsiM n (PhiM c) = c := by
  funext m
  unfold PsiM
  by_cases hm : m % 2 = 1
  · rw [if_pos hm]
    have hsum : ∑ j ∈ Finset.range (n + 1), 2 ^ j * PhiM c (2 ^ j * m) =
        ∑ j ∈ Finset.range (n + 1), 2 ^ j * (c m / 2 ^ j % 2) :=
      Finset.sum_congr rfl (fun j _ => by rw [bit_phi c j m hm])
    have hlt : c m < 2 ^ (n + 1) := by
      by_cases h0 : c m = 0
      · rw [h0]; positivity
      · exact lt_two_pow_le _ _ (val_le hc m h0).2.2
    rw [hsum]
    exact bsum (n + 1) (c m) hlt
  · rw [if_neg hm]
    have : c m = 0 := by
      by_contra h
      exact hm (val_le hc m h).1
    exact this.symm

theorem phi_psi {n : ℕ} {d : ℕ → ℕ} (hd : d ∈ DISTS n) : PhiM (PsiM n d) = d := by
  funext k
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : d 0 = 0 := by
      by_contra h
      have := (hd.1 0 h).1
      omega
    simp [PhiM, h0]
  · have hkm := decomp_k k hk0
    have hmodd := opart_odd k hk0
    have hPsi : PsiM n d (opart k) = ∑ j ∈ Finset.range (n + 1), 2 ^ j * d (2 ^ j * opart k) := by
      unfold PsiM
      rw [if_pos hmodd]
    have hS : ∑ j ∈ Finset.range (n + 1), 2 ^ j * d (2 ^ j * opart k) < 2 ^ (n + 1) :=
      pow_sum_bound (n + 1) (fun j => d (2 ^ j * opart k)) (fun j => hd.2.1 _)
    unfold PhiM
    rw [hPsi]
    by_cases hvn : k.factorization 2 < n + 1
    · have hbit : (∑ j ∈ Finset.range (n + 1), 2 ^ j * d (2 ^ j * opart k)) / 2 ^ k.factorization 2 % 2
          = d (2 ^ k.factorization 2 * opart k) :=
        bit_digit (n + 1) (fun j => d (2 ^ j * opart k)) (fun j => hd.2.1 _) _ hvn
      rw [hbit, hkm]
      rcases (by have := hd.2.1 k; omega : d k = 0 ∨ d k = 1) with h | h <;> simp [hk0, h]
    · have hbig : 2 ^ (n + 1) ≤ 2 ^ k.factorization 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hdiv : (∑ j ∈ Finset.range (n + 1), 2 ^ j * d (2 ^ j * opart k)) / 2 ^ k.factorization 2 = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hS hbig)
      have hdk : d k = 0 := by
        by_contra h
        have hkn := (hd.1 k h).2
        have hle : 2 ^ k.factorization 2 ≤ k :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.ord_proj_dvd k 2)
        have := lt_two_pow_le n n le_rfl
        omega
      rw [hdiv, hdk]
      simp [hk0]

theorem psi_mem {n : ℕ} {d : ℕ → ℕ} (hd : d ∈ DISTS n) : PsiM n d ∈ ODDS n := by
  refine ⟨fun m hm => ?_, ?_⟩
  · unfold PsiM at hm
    by_cases hodd : m % 2 = 1
    · refine ⟨hodd, ?_⟩
      rw [if_pos hodd] at hm
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have hdj : d (2 ^ j * m) ≠ 0 := right_ne_zero_of_mul hj
      have hle := (hd.1 _ hdj).2
      have : m ≤ 2 ^ j * m := Nat.le_mul_of_pos_left m (pow_pos (by norm_num) j)
      omega
    · rw [if_neg hodd] at hm
      exact absurd rfl hm
  · have h1 : ∑ k ∈ Finset.range (n + 1), k * PsiM n d k =
        ∑ m ∈ (Finset.range (n + 1)).filter (fun m => m % 2 = 1), m * PsiM n d m := by
      symm
      apply Finset.sum_filter_of_ne
      intro x _ hx
      by_contra h
      apply hx
      unfold PsiM
      rw [if_neg h]
      simp
    have h2 : ∑ m ∈ (Finset.range (n + 1)).filter (fun m => m % 2 = 1), m * PsiM n d m =
        ∑ m ∈ (Finset.range (n + 1)).filter (fun m => m % 2 = 1),
          ∑ j ∈ Finset.range (n + 1), 2 ^ j * m * d (2 ^ j * m) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hodd := (Finset.mem_filter.mp hm).2
      unfold PsiM
      rw [if_pos hodd, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h3 : ∑ k ∈ Finset.range (n + 1), k * d k =
        ∑ m ∈ (Finset.range (n + 1)).filter (fun m => m % 2 = 1),
          ∑ j ∈ Finset.range (n + 1), 2 ^ j * m * d (2 ^ j * m) :=
      sum_split n (n + 1) (fun k => k * d k) (by simp)
        (fun k hk => by
          have : d k = 0 := by
            by_contra h
            have := (hd.1 k h).2
            omega
          simp [this])
        (lt_two_pow_le n n le_rfl)
    rw [h1, h2, ← h3, hd.2.2]

noncomputable def eqvEuler (n : ℕ) : ↥(ODDS n) ≃ ↥(DISTS n) where
  toFun c := ⟨PhiM c.1, phi_mem c.2⟩
  invFun d := ⟨PsiM n d.1, psi_mem d.2⟩
  left_inv c := Subtype.ext (psi_phi c.2)
  right_inv d := Subtype.ext (phi_psi d.2)

theorem euler_partition (n : ℕ) : Nonempty (↥(ODDS n) ≃ ↥(DISTS n)) := ⟨eqvEuler n⟩

def MSET (n : ℕ) : Set (ℕ → ℕ) :=
  {c | (∀ k, c k ≠ 0 → 0 < k ∧ k ≤ n) ∧ ∑ k ∈ Finset.range (n + 1), k * c k = n}

theorem mem_ODDS_iff {n : ℕ} {c : ℕ → ℕ} :
    c ∈ ODDS n ↔ c ∈ MSET n ∧ ∀ k, c k ≠ 0 → k % 2 = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun k hk => ⟨by have := (h1 k hk).1; omega, (h1 k hk).2⟩, h2⟩, fun k hk => (h1 k hk).1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun k hk => ⟨h3 k hk, (h1 k hk).2⟩, h2⟩

theorem mem_DISTS_iff {n : ℕ} {c : ℕ → ℕ} :
    c ∈ DISTS n ↔ c ∈ MSET n ∧ ∀ k, c k ≤ 1 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h3⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨h1, h2, h3⟩

theorem partToMset_mem {n : ℕ} (p : Nat.Partition n) :
    (fun k => p.parts.count k) ∈ MSET n := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have hmem : k ∈ p.parts := Multiset.count_ne_zero.mp hk
    refine ⟨p.parts_pos hmem, ?_⟩
    have := Multiset.le_sum_of_mem hmem
    rw [p.parts_sum] at this
    exact this
  · have hsub : p.parts.toFinset ⊆ Finset.range (n + 1) := by
      intro k hk
      rw [Multiset.mem_toFinset] at hk
      have := Multiset.le_sum_of_mem hk
      rw [p.parts_sum] at this
      exact Finset.mem_range.mpr (by omega)
    have key := Finset.sum_subset hsub (f := fun k => k * p.parts.count k)
      (fun k _ hk => by
        have : p.parts.count k = 0 := Multiset.count_eq_zero.mpr (by simpa using hk)
        simp [this])
    show ∑ k ∈ Finset.range (n + 1), k * p.parts.count k = n
    rw [← key]
    have hs := p.parts_sum
    rw [Finset.sum_multiset_count] at hs
    exact (Finset.sum_congr rfl (fun k _ => by
      show k * p.parts.count k = p.parts.count k • k
      rw [smul_eq_mul, mul_comm])).trans hs

theorem count_rep {n : ℕ} {c : ℕ → ℕ} (hc : c ∈ MSET n) (k : ℕ) :
    Multiset.count k (∑ j ∈ Finset.range (n + 1), Multiset.replicate (c j) j) = c k := by
  rw [Multiset.count_sum']
  by_cases hk : k < n + 1
  · simp [Multiset.count_replicate, hk]
  · have hck : c k = 0 := by
      by_contra h
      have := (hc.1 k h).2
      omega
    rw [hck]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : j ≠ k := by
      intro e
      rw [Finset.mem_range] at hj
      omega
    simp [Multiset.count_replicate, hjk]

theorem rep_pos {n : ℕ} {c : ℕ → ℕ} (hc : c ∈ MSET n) :
    ∀ {i}, i ∈ ∑ j ∈ Finset.range (n + 1), Multiset.replicate (c j) j → 0 < i := by
  intro i hi
  rw [Multiset.mem_sum] at hi
  obtain ⟨j, _, hij⟩ := hi
  obtain ⟨hne, rfl⟩ := Multiset.mem_replicate.mp hij
  exact (hc.1 _ hne).1

theorem sum_rep_sum (f : ℕ → ℕ) (s : Finset ℕ) :
    (∑ j ∈ s, Multiset.replicate (f j) j).sum = ∑ j ∈ s, f j * j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, ih,
      Multiset.sum_replicate, smul_eq_mul]

theorem rep_sum {n : ℕ} {c : ℕ → ℕ} (hc : c ∈ MSET n) :
    (∑ j ∈ Finset.range (n + 1), Multiset.replicate (c j) j).sum = n := by
  rw [sum_rep_sum]
  exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans hc.2

noncomputable def partEquiv (n : ℕ) : Nat.Partition n ≃ ↥(MSET n) where
  toFun p := ⟨fun k => p.parts.count k, partToMset_mem p⟩
  invFun c := ⟨∑ j ∈ Finset.range (n + 1), Multiset.replicate (c.1 j) j,
    fun {i} hi => rep_pos c.2 hi, rep_sum c.2⟩
  left_inv p := by
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro k
    exact count_rep (partToMset_mem p) k
  right_inv c := Subtype.ext (funext fun k => count_rep c.2 k)

theorem odd_iff_partEquiv {n : ℕ} (p : Nat.Partition n) :
    (∀ i ∈ p.parts, ¬ Even i) ↔ ∀ k, (partEquiv n p).1 k ≠ 0 → k % 2 = 1 := by
  constructor
  · intro h k hk
    have hmem : k ∈ p.parts := Multiset.count_ne_zero.mp hk
    have := h k hmem
    rw [Nat.not_even_iff_odd, Nat.odd_iff] at this
    exact this
  · intro h i hi hev
    have := h i (Multiset.count_ne_zero.mpr hi)
    rw [Nat.even_iff] at hev
    omega

theorem nodup_iff_partEquiv {n : ℕ} (p : Nat.Partition n) :
    p.parts.Nodup ↔ ∀ k, (partEquiv n p).1 k ≤ 1 := by
  rw [Multiset.nodup_iff_count_le_one]
  rfl

noncomputable def oddEquiv (n : ℕ) :
    {p : Nat.Partition n // ∀ i ∈ p.parts, ¬ Even i} ≃ ↥(ODDS n) :=
  ((Equiv.subtypeEquiv (partEquiv n) (fun p => odd_iff_partEquiv p)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun c => c ∈ MSET n)
      (fun c => ∀ k, c k ≠ 0 → k % 2 = 1))).trans
    (Equiv.subtypeEquivRight (fun c => mem_ODDS_iff.symm))

noncomputable def distEquiv (n : ℕ) :
    {p : Nat.Partition n // p.parts.Nodup} ≃ ↥(DISTS n) :=
  ((Equiv.subtypeEquiv (partEquiv n) (fun p => nodup_iff_partEquiv p)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun c => c ∈ MSET n)
      (fun c => ∀ k, c k ≤ 1))).trans
    (Equiv.subtypeEquivRight (fun c => mem_DISTS_iff.symm))

theorem euler_partition_mathlib (n : ℕ) :
    Nonempty ({p : Nat.Partition n // ∀ i ∈ p.parts, ¬ Even i} ≃
      {p : Nat.Partition n // p.parts.Nodup}) :=
  ⟨(oddEquiv n).trans ((eqvEuler n).trans (distEquiv n).symm)⟩

end EulerPartition
