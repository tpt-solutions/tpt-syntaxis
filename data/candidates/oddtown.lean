import Mathlib

open Finset Matrix

namespace Oddtown

lemma cast_of_odd (a : ℕ) (h : a % 2 = 1) : (a : ZMod 2) = 1 := by
  rw [← ZMod.natCast_mod, h]
  simp

lemma cast_of_even (a : ℕ) (h : a % 2 = 0) : (a : ZMod 2) = 0 := by
  rw [← ZMod.natCast_mod, h]
  simp

theorem oddtown {n m : ℕ} (S : Fin m → Finset (Fin n))
    (hodd : ∀ i, (S i).card % 2 = 1)
    (heven : ∀ i j, i ≠ j → (S i ∩ S j).card % 2 = 0) :
    m ≤ n := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin m) (Fin n) (ZMod 2),
      ∀ i u, M i u = if u ∈ S i then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  have hMM : M * Mᵀ = 1 := by
    ext i j
    rw [mul_apply, one_apply]
    have hsum : ∑ u, M i u * Mᵀ u j = ((S i ∩ S j).card : ZMod 2) := by
      simp only [hM, transpose_apply]
      have hp : ∀ u, (if u ∈ S i then (1 : ZMod 2) else 0) * (if u ∈ S j then 1 else 0) =
          if u ∈ S i ∩ S j then 1 else 0 := by
        intro u
        by_cases h1 : u ∈ S i <;> by_cases h2 : u ∈ S j <;> simp [h1, h2]
      have hf : univ.filter (fun u => u ∈ S i ∩ S j) = S i ∩ S j := by
        ext u
        simp
      simp only [hp]
      rw [sum_boole, hf]
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, inter_self]
      exact cast_of_odd _ (hodd i)
    · rw [if_neg hij]
      exact cast_of_even _ (heven i j hij)
  by_contra hlt
  push_neg at hlt
  have hker : LinearMap.ker (Matrix.vecMulLinear M) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [FiniteDimensional.finrank_fintype_fun_eq_card, FiniteDimensional.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_fin]
    exact hlt
  obtain ⟨y, hyk, hy0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hyM : y ᵥ* M = 0 := LinearMap.mem_ker.mp hyk
  apply hy0
  have h1 : y ᵥ* (M * Mᵀ) = 0 := by
    rw [← vecMul_vecMul, hyM, zero_vecMul]
  rw [hMM, vecMul_one] at h1
  exact h1

end Oddtown
