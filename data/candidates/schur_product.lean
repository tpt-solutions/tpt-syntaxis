import Mathlib

open Matrix Finset

namespace SchurProduct

theorem hadamard_posSemidef {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.of fun i j => A i j * B i j).PosSemidef := by
  obtain ⟨M, hMB⟩ := posSemidef_iff_eq_transpose_mul_self.mp hB
  have hBij : ∀ i j, B i j = ∑ k, M k i * M k j := by
    intro i j
    rw [hMB]
    simp [mul_apply, conjTranspose_apply, star_trivial]
  have hAs : ∀ i j, A i j = A j i := by
    intro i j
    have := congrFun (congrFun hA.1 j) i
    simpa [conjTranspose_apply] using this
  have hBs : ∀ i j, B i j = B j i := by
    intro i j
    have := congrFun (congrFun hB.1 j) i
    simpa [conjTranspose_apply] using this
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [conjTranspose_apply, star_trivial, of_apply]
    rw [hAs i j, hBs i j]
  · intro x
    have expand : ∑ i, x i * ∑ j, A i j * B i j * x j =
        ∑ k, ∑ i, ∑ j, (x i * M k i) * A i j * (x j * M k j) := by
      simp only [hBij, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
      ring
    have term : ∀ k, 0 ≤ ∑ i, ∑ j, (x i * M k i) * A i j * (x j * M k j) := by
      intro k
      have h := hA.2 (fun i => x i * M k i)
      have e : star (fun i => x i * M k i) ⬝ᵥ (A *ᵥ fun i => x i * M k i) =
          ∑ i, ∑ j, (x i * M k i) * A i j * (x j * M k j) := by
        simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        ring
      rw [← e]
      exact h
    show 0 ≤ star x ⬝ᵥ ((Matrix.of fun i j => A i j * B i j) *ᵥ x)
    simp only [dotProduct, mulVec, star_trivial, of_apply]
    rw [expand]
    exact Finset.sum_nonneg (fun k _ => term k)

end SchurProduct
