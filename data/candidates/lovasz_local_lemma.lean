import Mathlib

open Finset

namespace LLL

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]

def pr (μ : Ω → ℝ) (E : Finset Ω) : ℝ := E.sum μ

def Bset (A : ι → Finset Ω) (S : Finset ι) : Finset Ω :=
  univ.filter (fun ω => ∀ j ∈ S, ω ∉ A j)

def ABset (A : ι → Finset Ω) (i : ι) (S : Finset ι) : Finset Ω :=
  univ.filter (fun ω => ω ∈ A i ∧ ∀ j ∈ S, ω ∉ A j)

theorem pr_nonneg (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (E : Finset Ω) : 0 ≤ pr μ E :=
  Finset.sum_nonneg (fun ω _ => hμ ω)

theorem pr_mono (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) {E F : Finset Ω} (h : E ⊆ F) :
    pr μ E ≤ pr μ F :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun ω _ _ => hμ ω)

theorem split (μ : Ω → ℝ) (A : ι → Finset Ω) {U : Finset ι} {j : ι} (hj : j ∉ U) :
    pr μ (Bset A U) = pr μ (Bset A (insert j U)) + pr μ (ABset A j U) := by
  have h1 : Bset A (insert j U) = (Bset A U).filter (fun ω => ω ∉ A j) := by
    ext ω
    simp only [Bset, ABset, mem_filter, mem_univ, true_and, Finset.forall_mem_insert]
    tauto
  have h2 : ABset A j U = (Bset A U).filter (fun ω => ω ∈ A j) := by
    ext ω
    simp only [Bset, ABset, mem_filter, mem_univ, true_and]
    tauto
  unfold pr
  rw [h1, h2, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not (Bset A U) (fun ω => ω ∈ A j) μ).symm

theorem ABset_mono (A : ι → Finset Ω) (i : ι) {U S : Finset ι} (h : S ⊆ U) :
    ABset A i U ⊆ ABset A i S := by
  intro ω hω
  simp only [ABset, mem_filter, mem_univ, true_and] at hω ⊢
  exact ⟨hω.1, fun k hk => hω.2 k (h hk)⟩

theorem chain (μ : Ω → ℝ) (A : ι → Finset Ω) (x : ℝ) (hx1 : x ≤ 1)
    (U S2 S1 : Finset ι) (hS2U : S2 ⊆ U) (hS1U : S1 ⊆ U) (hdis : Disjoint S2 S1)
    (H : ∀ T : Finset ι, T ⊂ U → ∀ k ∈ U, k ∉ T → pr μ (ABset A k T) ≤ x * pr μ (Bset A T)) :
    ∀ R : Finset ι, R ⊆ S1 → (1 - x) ^ R.card * pr μ (Bset A S2) ≤ pr μ (Bset A (S2 ∪ R)) := by
  intro R
  induction R using Finset.induction_on with
  | empty => intro _; simp
  | @insert k R hk ih =>
    intro hsub
    have hkS1 : k ∈ S1 := hsub (mem_insert_self k R)
    have hRS1 : R ⊆ S1 := (subset_insert k R).trans hsub
    have hkU : k ∈ U := hS1U hkS1
    have hkS2 : k ∉ S2 := fun h => Finset.disjoint_left.mp hdis h hkS1
    have hkT : k ∉ S2 ∪ R := by
      rw [mem_union]
      exact fun h => h.elim hkS2 hk
    have hTU : S2 ∪ R ⊂ U := by
      rw [ssubset_iff_of_subset (union_subset hS2U (hRS1.trans hS1U))]
      exact ⟨k, hkU, hkT⟩
    have hbound := H (S2 ∪ R) hTU k hkU hkT
    have hsplit := split μ A hkT
    have ih' := ih hRS1
    have hP : 0 ≤ 1 - x := by linarith
    rw [union_insert, card_insert_of_not_mem hk, pow_succ]
    calc (1 - x) ^ R.card * (1 - x) * pr μ (Bset A S2)
        = (1 - x) * ((1 - x) ^ R.card * pr μ (Bset A S2)) := by ring
      _ ≤ (1 - x) * pr μ (Bset A (S2 ∪ R)) := mul_le_mul_of_nonneg_left ih' hP
      _ = pr μ (Bset A (S2 ∪ R)) - x * pr μ (Bset A (S2 ∪ R)) := by ring
      _ ≤ pr μ (Bset A (S2 ∪ R)) - pr μ (ABset A k (S2 ∪ R)) := by linarith
      _ = pr μ (Bset A (insert k (S2 ∪ R))) := by linarith

theorem key (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (A : ι → Finset Ω) (N : ι → Finset ι) (d : ℕ)
    (p : ℝ) (hp0 : 0 ≤ p) (hNd : ∀ j, (N j).card ≤ d)
    (hprob : ∀ i, pr μ (A i) ≤ p)
    (hind : ∀ i (T : Finset ι), (∀ j ∈ T, j ≠ i ∧ j ∉ N i) →
      pr μ (ABset A i T) = pr μ (A i) * pr μ (Bset A T))
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hmpos : 0 < (1 - x) ^ d) (hpx : p / (1 - x) ^ d ≤ x) :
    ∀ n : ℕ, ∀ U : Finset ι, U.card = n → ∀ j, j ∉ U →
      pr μ (ABset A j U) ≤ (p / (1 - x) ^ d) * pr μ (Bset A U) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hUn j hjU
  have hm0 : 0 ≤ 1 - x := by linarith
  have H : ∀ T : Finset ι, T ⊂ U → ∀ k ∈ U, k ∉ T →
      pr μ (ABset A k T) ≤ x * pr μ (Bset A T) := by
    intro T hTU k _ hkT
    have hcard : T.card < n := by rw [← hUn]; exact Finset.card_lt_card hTU
    exact (ih T.card hcard T rfl k hkT).trans
      (mul_le_mul_of_nonneg_right hpx (pr_nonneg μ hμ _))
  have hdis : Disjoint (U \ N j) (U ∩ N j) :=
    Finset.disjoint_left.mpr (fun a ha hb => (mem_sdiff.mp ha).2 (mem_inter.mp hb).2)
  have hch := chain μ A x hx1 U (U \ N j) (U ∩ N j) sdiff_subset inter_subset_left hdis H
    (U ∩ N j) subset_rfl
  rw [sdiff_union_inter] at hch
  have hcard : (U ∩ N j).card ≤ d := (card_le_card inter_subset_right).trans (hNd j)
  have hpow : (1 - x) ^ d ≤ (1 - x) ^ (U ∩ N j).card :=
    pow_le_pow_of_le_one hm0 (by linarith) hcard
  have hBU : (1 - x) ^ d * pr μ (Bset A (U \ N j)) ≤ pr μ (Bset A U) :=
    le_trans (mul_le_mul_of_nonneg_right hpow (pr_nonneg μ hμ _)) hch
  have hindep := hind j (U \ N j) (fun k hk => ⟨by
      rintro rfl
      exact hjU (mem_sdiff.mp hk).1, (mem_sdiff.mp hk).2⟩)
  have hPA : pr μ (ABset A j (U \ N j)) ≤ p * pr μ (Bset A (U \ N j)) := by
    rw [hindep]
    exact mul_le_mul_of_nonneg_right (hprob j) (pr_nonneg μ hμ _)
  have hmono : pr μ (ABset A j U) ≤ pr μ (ABset A j (U \ N j)) :=
    pr_mono μ hμ (ABset_mono A j sdiff_subset)
  have hmne : (1 - x) ^ d ≠ 0 := hmpos.ne'
  calc pr μ (ABset A j U) ≤ pr μ (ABset A j (U \ N j)) := hmono
    _ ≤ p * pr μ (Bset A (U \ N j)) := hPA
    _ = (p / (1 - x) ^ d) * ((1 - x) ^ d * pr μ (Bset A (U \ N j))) := by
        field_simp
        ring
    _ ≤ (p / (1 - x) ^ d) * pr μ (Bset A U) :=
        mul_le_mul_of_nonneg_left hBU (div_nonneg hp0 hmpos.le)

theorem lower (μ : Ω → ℝ) (hμ1 : ∑ ω, μ ω = 1) (A : ι → Finset Ω) [Fintype ι] (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : ∀ i (S : Finset ι), i ∉ S → pr μ (ABset A i S) ≤ c * pr μ (Bset A S)) :
    ∀ S : Finset ι, (1 - c) ^ S.card ≤ pr μ (Bset A S) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hB : Bset A ∅ = univ := by
      ext ω; simp [Bset]
    rw [hB]
    simp [pr, hμ1]
  | @insert a S hk ih =>
    have hsplit := split μ A hk
    have hcs := hc a S hk
    have hP : 0 ≤ 1 - c := by linarith
    have e : (1 - c) * pr μ (Bset A S) = pr μ (Bset A S) - c * pr μ (Bset A S) := by ring
    have h1 : (1 - c) * pr μ (Bset A S) ≤ pr μ (Bset A (insert a S)) := by linarith
    rw [card_insert_of_not_mem hk, pow_succ]
    calc (1 - c) ^ S.card * (1 - c) = (1 - c) * (1 - c) ^ S.card := by ring
      _ ≤ (1 - c) * pr μ (Bset A S) := mul_le_mul_of_nonneg_left ih hP
      _ ≤ pr μ (Bset A (insert a S)) := h1

theorem num (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hlll : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    0 ≤ 1 / ((d : ℝ) + 1) ∧ 1 / ((d : ℝ) + 1) ≤ 1 ∧
    0 < (1 - 1 / ((d : ℝ) + 1)) ^ d ∧
    p / (1 - 1 / ((d : ℝ) + 1)) ^ d ≤ 1 / ((d : ℝ) + 1) ∧
    p / (1 - 1 / ((d : ℝ) + 1)) ^ d < 1 := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hx0 : 0 ≤ 1 / ((d : ℝ) + 1) := by positivity
  have hx1 : 1 / ((d : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hd1]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
  -- positivity of the normaliser m = (1 - 1/(d+1))^d
  have hmpos : 0 < (1 - 1 / ((d : ℝ) + 1)) ^ d := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; norm_num
    · have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hb : 0 < 1 - 1 / ((d : ℝ) + 1) := by
        rw [sub_pos, div_lt_one hd1]; linarith
      exact pow_pos hb d
  -- 1 ≤ e * m
  have hF1 : 1 ≤ Real.exp 1 * (1 - 1 / ((d : ℝ) + 1)) ^ d := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; norm_num
    · have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hd' : (d : ℝ) ≠ 0 := by positivity
      have hprod : (1 - 1 / ((d : ℝ) + 1)) * (1 + 1 / (d : ℝ)) = 1 := by
        field_simp
      have hmq : (1 - 1 / ((d : ℝ) + 1)) ^ d * (1 + 1 / (d : ℝ)) ^ d = 1 := by
        rw [← mul_pow, hprod, one_pow]
      have h1 : 1 + 1 / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
        have := Real.add_one_le_exp (1 / (d : ℝ)); linarith
      have h2 : (1 + 1 / (d : ℝ)) ^ d ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
        pow_le_pow_left (by positivity) h1 d
      have h3 : (Real.exp (1 / (d : ℝ))) ^ d = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
      have hm0 : 0 ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := hmpos.le
      calc (1 : ℝ) = (1 + 1 / (d : ℝ)) ^ d * (1 - 1 / ((d : ℝ) + 1)) ^ d := by
            rw [mul_comm]; exact hmq.symm
        _ ≤ Real.exp 1 * (1 - 1 / ((d : ℝ) + 1)) ^ d :=
            mul_le_mul_of_nonneg_right (h3 ▸ h2) hm0
  refine ⟨hx0, hx1, hmpos, ?_, ?_⟩
  · rw [div_le_div_iff hmpos hd1]
    have h : Real.exp 1 * (p * ((d : ℝ) + 1)) ≤ Real.exp 1 * (1 * (1 - 1 / ((d : ℝ) + 1)) ^ d) := by
      nlinarith
    exact le_of_mul_le_mul_left h (Real.exp_pos 1)
  · rw [div_lt_one hmpos]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      norm_num at hlll ⊢
      nlinarith
    · have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hpm : p * ((d : ℝ) + 1) ≤ 1 * (1 - 1 / ((d : ℝ) + 1)) ^ d := by
        have h : Real.exp 1 * (p * ((d : ℝ) + 1)) ≤ Real.exp 1 * (1 * (1 - 1 / ((d : ℝ) + 1)) ^ d) := by
          nlinarith
        exact le_of_mul_le_mul_left h (Real.exp_pos 1)
      nlinarith

theorem lovasz_local_lemma_symm [Fintype ι] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (A : ι → Finset Ω) (N : ι → Finset ι) (d : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hNd : ∀ j, (N j).card ≤ d)
    (hprob : ∀ i, pr μ (A i) ≤ p)
    (hind : ∀ i (T : Finset ι), (∀ j ∈ T, j ≠ i ∧ j ∉ N i) →
      pr μ (ABset A i T) = pr μ (A i) * pr μ (Bset A T))
    (hlll : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    0 < pr μ (Bset A univ) := by
  obtain ⟨hx0, hx1, hmpos, hpx, hpm⟩ := num d p hp0 hlll
  have hK := key μ hμ A N d p hp0 hNd hprob hind (1 / ((d : ℝ) + 1)) hx0 hx1 hmpos hpx
  have hc : ∀ i (S : Finset ι), i ∉ S →
      pr μ (ABset A i S) ≤ (p / (1 - 1 / ((d : ℝ) + 1)) ^ d) * pr μ (Bset A S) :=
    fun i S hi => hK S.card S rfl i hi
  have hlow := lower μ hμ1 A (p / (1 - 1 / ((d : ℝ) + 1)) ^ d)
    (div_nonneg hp0 hmpos.le) (by linarith [hpm.le]) hc univ
  exact lt_of_lt_of_le (pow_pos (by linarith) _) hlow

end LLL
