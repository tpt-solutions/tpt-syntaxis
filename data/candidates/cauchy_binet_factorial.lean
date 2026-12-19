import Mathlib

open Finset Matrix

namespace CauchyBinet

variable {R : Type*} [CommRing R]

lemma det_expand {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    M.det = ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, M (σ i) i := by
  rw [Matrix.det_apply]
  refine sum_congr rfl (fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]

/-- Factorial form of the Cauchy–Binet formula: over all functions `f : Fin m → Fin n`,
`m! · det (A * B) = Σ_f det(A_f) · det(B_f)`, where `A_f` takes the columns `f` of `A`
and `B_f` takes the rows `f` of `B`. -/
theorem cauchy_binet_factorial {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) :
    (m.factorial : R) * (A * B).det =
      ∑ f : Fin m → Fin n, (A.submatrix id f).det * (B.submatrix f id).det := by
  have key : ∀ σ τ : Equiv.Perm (Fin m),
      ∑ f : Fin m → Fin n, (∏ i, A (σ i) (f i)) * (∏ i, B (f (τ i)) i) =
        ∏ j, (A * B) (σ j) (τ⁻¹ j) := by
    intro σ τ
    have hB : ∀ f : Fin m → Fin n, ∏ i, B (f (τ i)) i = ∏ j, B (f j) (τ⁻¹ j) := by
      intro f
      have := Equiv.prod_comp τ (fun j => B (f j) (τ⁻¹ j))
      simpa using this
    have hstep : ∀ f : Fin m → Fin n, (∏ i, A (σ i) (f i)) * (∏ i, B (f (τ i)) i) =
        ∏ j, (A (σ j) (f j) * B (f j) (τ⁻¹ j)) := by
      intro f
      rw [hB f, ← Finset.prod_mul_distrib]
    simp only [hstep]
    have hAB : ∀ j, (A * B) (σ j) (τ⁻¹ j) = ∑ x, A (σ j) x * B x (τ⁻¹ j) :=
      fun j => by simp [Matrix.mul_apply]
    rw [show (∏ j, (A * B) (σ j) (τ⁻¹ j)) = ∏ j, ∑ x, A (σ j) x * B x (τ⁻¹ j) from
      prod_congr rfl (fun j _ => hAB j)]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have hdetA : ∀ f : Fin m → Fin n, (A.submatrix id f).det =
      ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A (σ i) (f i) := by
    intro f
    rw [det_expand]
    simp [Matrix.submatrix_apply]
  have hdetB : ∀ f : Fin m → Fin n, (B.submatrix f id).det =
      ∑ τ : Equiv.Perm (Fin m), ((Equiv.Perm.sign τ : ℤ) : R) * ∏ i, B (f (τ i)) i := by
    intro f
    rw [det_expand]
    simp [Matrix.submatrix_apply]
  have hR : ∑ f : Fin m → Fin n, (A.submatrix id f).det * (B.submatrix f id).det =
      ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) *
          ∏ j, (A * B) (σ j) (τ⁻¹ j) := by
    have h1 : ∀ f : Fin m → Fin n, (A.submatrix id f).det * (B.submatrix f id).det =
        ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) *
            ((∏ i, A (σ i) (f i)) * (∏ i, B (f (τ i)) i)) := by
      intro f
      rw [hdetA f, hdetB f, Finset.sum_mul_sum]
      refine sum_congr rfl (fun σ _ => sum_congr rfl (fun τ _ => ?_))
      ring
    simp only [h1]
    rw [Finset.sum_comm]
    refine sum_congr rfl (fun σ _ => ?_)
    rw [Finset.sum_comm]
    refine sum_congr rfl (fun τ _ => ?_)
    rw [← key σ τ, Finset.mul_sum]
  calc (m.factorial : R) * (A * B).det
      = ∑ _τ : Equiv.Perm (Fin m), (A * B).det := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    _ = ∑ _τ : Equiv.Perm (Fin m), ∑ ρ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign ρ : ℤ) : R) * ∏ k, (A * B) (ρ k) k := by
        refine sum_congr rfl (fun τ _ => ?_)
        exact det_expand (A * B)
    _ = ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign (σ * τ) : ℤ) : R) * ∏ k, (A * B) ((σ * τ) k) k := by
        conv_rhs => rw [Finset.sum_comm]
        refine sum_congr rfl (fun τ _ => ?_)
        exact (Equiv.sum_comp (Equiv.mulRight τ)
          (fun ρ : Equiv.Perm (Fin m) => ((Equiv.Perm.sign ρ : ℤ) : R) * ∏ k, (A * B) (ρ k) k)).symm
    _ = ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) *
            ∏ j, (A * B) (σ j) (τ⁻¹ j) := by
        refine sum_congr rfl (fun σ _ => sum_congr rfl (fun τ _ => ?_))
        have hp : ∏ k, (A * B) ((σ * τ) k) k = ∏ j, (A * B) (σ j) (τ⁻¹ j) := by
          calc ∏ k, (A * B) ((σ * τ) k) k
              = ∏ k, (fun j => (A * B) (σ j) (τ⁻¹ j)) (τ k) :=
                prod_congr rfl (fun k _ => by simp [Equiv.Perm.mul_apply])
            _ = ∏ j, (fun j => (A * B) (σ j) (τ⁻¹ j)) j :=
                Equiv.prod_comp τ (fun j => (A * B) (σ j) (τ⁻¹ j))
        rw [hp, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
    _ = ∑ f : Fin m → Fin n, (A.submatrix id f).det * (B.submatrix f id).det := hR.symm

end CauchyBinet
