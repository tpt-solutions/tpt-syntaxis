import Mathlib

open Finset

namespace ErdosGallai

/-- Double counting for a symmetric 0/1 matrix with zero diagonal: the degree sum over a set `S`
of vertices is at most `|S|(|S|-1)` plus the number of edges leaving `S`, each counted at most
`|S|` times. -/
theorem degree_sum_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (hle : ∀ i j, A i j ≤ 1)
    (hdiag : ∀ i, A i i = 0) (hsymm : ∀ i j, A i j = A j i) (S : Finset (Fin n)) :
    ∑ i ∈ S, ∑ j, A i j ≤
      S.card * (S.card - 1) + ∑ j ∈ Sᶜ, min (∑ i, A j i) S.card := by
  have key : ∑ i ∈ S, ∑ j, A i j = ∑ i ∈ S, ∑ j ∈ S, A i j + ∑ i ∈ S, ∑ j ∈ Sᶜ, A i j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.sum_add_sum_compl S _).symm
  rw [key]
  apply add_le_add
  · calc ∑ i ∈ S, ∑ j ∈ S, A i j ≤ ∑ i ∈ S, (S.card - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have h1 : ∑ j ∈ S, A i j = ∑ j ∈ S.erase i, A i j := by
            rw [← Finset.add_sum_erase S (fun j => A i j) hi, hdiag i, zero_add]
          have h2 := Finset.sum_le_card_nsmul (S.erase i) (fun j => A i j) 1
            (fun j _ => hle i j)
          rw [Finset.card_erase_of_mem hi, smul_eq_mul, mul_one] at h2
          rw [h1]
          exact h2
      _ = S.card * (S.card - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
  · calc ∑ i ∈ S, ∑ j ∈ Sᶜ, A i j = ∑ j ∈ Sᶜ, ∑ i ∈ S, A j i := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          exact hsymm i j
      _ ≤ ∑ j ∈ Sᶜ, min (∑ i, A j i) S.card := by
          apply Finset.sum_le_sum
          intro j _
          apply le_min
          · exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
          · have h := Finset.sum_le_card_nsmul S (fun i => A j i) 1 (fun i _ => hle j i)
            rw [smul_eq_mul, mul_one] at h
            exact h

end ErdosGallai
