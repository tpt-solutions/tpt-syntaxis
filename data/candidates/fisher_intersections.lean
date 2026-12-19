import Mathlib

open Finset Matrix

namespace FisherIntersections

theorem fisher_equal_intersections {n m : ℕ} (hm : 2 ≤ m) (S : Fin m → Finset (Fin n))
    (hinj : Function.Injective S) (lam : ℕ) (hlam : 0 < lam)
    (heq : ∀ i j, i ≠ j → (S i ∩ S j).card = lam) : m ≤ n := by
  classical
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hLpos : (0 : ℚ) < (lam : ℚ) := by exact_mod_cast hlam
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin m) (Fin n) ℚ,
      ∀ i u, N i u = if u ∈ S i then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  have hGij : ∀ i j, (N * Nᵀ) i j = if i = j then ((S i).card : ℚ) else (lam : ℚ) := by
    intro i j
    rw [mul_apply]
    have hp : ∀ u, N i u * Nᵀ u j = if u ∈ S i ∩ S j then 1 else 0 := by
      intro u
      rw [transpose_apply, hN, hN]
      by_cases h1 : u ∈ S i <;> by_cases h2 : u ∈ S j <;> simp [h1, h2]
    simp only [hp]
    have hf : univ.filter (fun u => u ∈ S i ∩ S j) = S i ∩ S j := by
      ext u
      simp
    rw [sum_boole, hf]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, inter_self]
    · rw [if_neg hij, heq i j hij]
  have hk : ∀ i, (lam : ℚ) ≤ ((S i).card : ℚ) := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    have h1 := heq i j (Ne.symm hj)
    have h2 := card_le_card (inter_subset_left (s₁ := S i) (s₂ := S j))
    rw [h1] at h2
    exact_mod_cast h2
  have hzero : ∀ i j, i ≠ j → (S i).card = lam → (S j).card = lam → False := by
    intro i j hij hi hj
    have h := heq i j hij
    have e1 : S i ∩ S j = S i := eq_of_subset_of_card_le inter_subset_left (by rw [h, hi])
    have e2 : S i ∩ S j = S j := eq_of_subset_of_card_le inter_subset_right (by rw [h, hj])
    exact hij (hinj (e1.symm.trans e2))
  have hG0 : ∀ z : Fin m → ℚ, (N * Nᵀ) *ᵥ z = 0 → z = 0 := by
    intro z hz
    obtain ⟨s, hsdef⟩ : ∃ s : ℚ, s = ∑ j, z j := ⟨_, rfl⟩
    have hrow : ∀ i, (lam : ℚ) * s + (((S i).card : ℚ) - lam) * z i = 0 := by
      intro i
      have h := congrFun hz i
      simp only [mulVec, dotProduct, hGij, Pi.zero_apply] at h
      have e : ∀ j, (if i = j then ((S i).card : ℚ) else (lam : ℚ)) * z j =
          (lam : ℚ) * z j + (if i = j then ((S i).card : ℚ) - lam else 0) * z j := by
        intro j
        split_ifs <;> ring
      rw [sum_congr rfl (fun j _ => e j), sum_add_distrib, ← mul_sum] at h
      simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true] at h
      rw [← hsdef] at h
      exact h
    have hq : ∑ i, z i * ((lam : ℚ) * s + (((S i).card : ℚ) - lam) * z i) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hrow i, mul_zero])
    have hnn : 0 ≤ ∑ i, (((S i).card : ℚ) - lam) * (z i * z i) :=
      sum_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hk i)) (mul_self_nonneg _))
    have hexp : ∑ i, z i * ((lam : ℚ) * s + (((S i).card : ℚ) - lam) * z i) =
        (lam : ℚ) * (s * s) + ∑ i, (((S i).card : ℚ) - lam) * (z i * z i) := by
      have e2 : ∑ i, z i * ((lam : ℚ) * s + (((S i).card : ℚ) - lam) * z i) =
          ∑ i, ((lam : ℚ) * s * z i + (((S i).card : ℚ) - lam) * (z i * z i)) :=
        sum_congr rfl (fun i _ => by ring)
      rw [e2, sum_add_distrib, ← mul_sum, ← hsdef]
      ring
    have hss : s * s = 0 := by
      have hle' : s * s ≤ 0 := by
        by_contra hc
        push_neg at hc
        have := mul_pos hLpos hc
        linarith
      exact le_antisymm hle' (mul_self_nonneg s)
    have hs0 : s = 0 := mul_self_eq_zero.mp hss
    have hd_z : ∀ i, (((S i).card : ℚ) - lam) * z i = 0 := by
      intro i
      have := hrow i
      rw [hs0, mul_zero, zero_add] at this
      exact this
    funext i
    by_cases hdi : ((S i).card : ℚ) - lam = 0
    · have hother : ∀ k, k ≠ i → z k = 0 := by
        intro k hk'
        have hdk : ((S k).card : ℚ) - lam ≠ 0 := by
          intro hdk
          have hi' : (S i).card = lam := by
            have : ((S i).card : ℚ) = lam := by linarith
            exact_mod_cast this
          have hk'' : (S k).card = lam := by
            have : ((S k).card : ℚ) = lam := by linarith
            exact_mod_cast this
          exact hzero i k (Ne.symm hk') hi' hk''
        rcases mul_eq_zero.mp (hd_z k) with h | h
        · exact absurd h hdk
        · exact h
      have hsum : ∑ k, z k = z i :=
        sum_eq_single i (fun k _ hk' => hother k hk') (fun h => absurd (mem_univ i) h)
      rw [← hsdef, hs0] at hsum
      simp only [Pi.zero_apply]
      exact hsum.symm
    · rcases mul_eq_zero.mp (hd_z i) with h | h
      · exact absurd h hdi
      · simp only [Pi.zero_apply]
        exact h

  by_contra hlt
  push_neg at hlt
  have hker : LinearMap.ker (Matrix.mulVecLin Nᵀ) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [FiniteDimensional.finrank_fintype_fun_eq_card, FiniteDimensional.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_fin]
    exact hlt
  obtain ⟨z, hzk, hz0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hNz : Nᵀ *ᵥ z = 0 := LinearMap.mem_ker.mp hzk
  apply hz0
  apply hG0 z
  rw [← mulVec_mulVec, hNz, mulVec_zero]

end FisherIntersections
