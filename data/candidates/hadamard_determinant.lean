import Mathlib

open Matrix Classical

namespace HadamardDet

theorem posDef_submatrix_equiv' {m n : Type} [Fintype m] [Fintype n] (M : Matrix n n ℝ) (e : m ≃ n)
    (h : M.PosDef) : (M.submatrix e e).PosDef := by
  refine ⟨h.1.submatrix e, fun x hx => ?_⟩
  have hx' : x ∘ e.symm ≠ 0 := by
    intro h0
    apply hx
    funext i
    have := congrFun h0 (e i)
    simpa using this
  have key := h.2 (x ∘ e.symm) hx'
  convert key using 1
  simp [dotProduct, mulVec, Function.comp_def]
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]

theorem posDef_inl {α : Type} [Fintype α] (N : Matrix (α ⊕ Unit) (α ⊕ Unit) ℝ) (h : N.PosDef) :
    (N.submatrix Sum.inl Sum.inl).PosDef := by
  refine ⟨h.1.submatrix _, fun x hx => ?_⟩
  set x' : α ⊕ Unit → ℝ := Sum.elim x (fun _ => 0)
  have hx' : x' ≠ 0 := by
    intro h0
    apply hx
    funext i
    have := congrFun h0 (Sum.inl i)
    simpa [x'] using this
  have key := h.2 x' hx'
  convert key using 1
  simp [dotProduct, mulVec, x', Fintype.sum_sum_type]

theorem step {α : Type} [Fintype α]
    (ih : ∀ A : Matrix α α ℝ, A.PosDef → A.det ≤ ∏ i, A i i)
    (M : Matrix (Option α) (Option α) ℝ) (hM : M.PosDef) :
    M.det ≤ ∏ i, M i i := by
  set e : Option α ≃ α ⊕ Unit := Equiv.optionEquivSumPUnit α
  set N : Matrix (α ⊕ Unit) (α ⊕ Unit) ℝ := reindex e e M with hN
  have hdet : N.det = M.det := det_reindex_self e M
  have hprod : ∏ i, M i i = ∏ i, N i i := by
    refine Fintype.prod_equiv e _ _ ?_
    intro i
    simp [hN, reindex_apply]
  have hNPD : N.PosDef := posDef_submatrix_equiv' M e.symm hM
  have hsym : ∀ j : α, N (Sum.inr ()) (Sum.inl j) = N (Sum.inl j) (Sum.inr ()) := by
    intro j
    have := hNPD.1.apply (Sum.inl j) (Sum.inr ())
    simpa using this
  set A : Matrix α α ℝ := N.submatrix Sum.inl Sum.inl with hA
  set B : Matrix α Unit ℝ := N.submatrix Sum.inl (fun _ => Sum.inr ()) with hB
  set c : ℝ := N (Sum.inr ()) (Sum.inr ()) with hc
  have hApd : A.PosDef := posDef_inl N hNPD
  haveI : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hApd.det_pos.ne')
  have hsplit : N = Matrix.fromBlocks A B Bᴴ (Matrix.of fun _ _ => c) := by
    ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
      simp [hA, hB, hc, Matrix.fromBlocks, hsym]
  have hdetN : N.det = A.det * (c - (Bᴴ * A⁻¹ * B) () ()) := by
    rw [hsplit, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    congr 1
    rw [det_unique]
    simp [Matrix.sub_apply]
  have hq : 0 ≤ (Bᴴ * A⁻¹ * B) () () := by
    have hpsd : A⁻¹.PosSemidef := hApd.posSemidef.inv
    have h := hpsd.conjTranspose_mul_mul_same B
    have h2 := h.2 (Pi.single () 1)
    simpa [dotProduct, mulVec, Pi.single_apply] using h2
  have hc0 : 0 ≤ c := by
    have hne : (Pi.single (Sum.inr ()) (1 : ℝ) : α ⊕ Unit → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 (Sum.inr ())
      simp at this
    have := hNPD.2 _ hne
    simp [dotProduct, mulVec, Pi.single_apply] at this
    exact this.le
  have hdiag : ∏ i, N i i = (∏ i, A i i) * c := by
    rw [Fintype.prod_sum_type]
    simp [hA, hc]
  have hih := ih A hApd
  have hdA : 0 ≤ A.det := hApd.det_pos.le
  rw [hprod, hdiag, ← hdet, hdetN]
  calc A.det * (c - (Bᴴ * A⁻¹ * B) () ()) = A.det * c - A.det * (Bᴴ * A⁻¹ * B) () () := by ring
    _ ≤ A.det * c := by linarith [mul_nonneg hdA hq]
    _ ≤ (∏ i, A i i) * c := mul_le_mul_of_nonneg_right hih hc0

theorem hadamard (α : Type) [Fintype α] (A : Matrix α α ℝ) (hA : A.PosDef) :
    A.det ≤ ∏ i, A i i := by
  refine Fintype.induction_empty_option
    (P := fun α _ => ∀ A : Matrix α α ℝ, A.PosDef → A.det ≤ ∏ i, A i i) ?_ ?_ ?_ α A hA
  · intro α β _ e ih A' hA'
    letI : Fintype α := Fintype.ofEquiv β e.symm
    have h1 := ih (A'.submatrix e e) (posDef_submatrix_equiv' A' e hA')
    have h2 : det (A'.submatrix e e) = det A' := det_submatrix_equiv_self e A'
    have h3 : ∏ i, (A'.submatrix e e) i i = ∏ i, A' i i :=
      Fintype.prod_equiv e _ _ (fun i => rfl)
    rw [h2, h3] at h1
    exact h1
  · intro A _
    simp
  · intro α _ ih M hM
    convert step ih M hM


theorem hadamard_psd {α : Type} [Fintype α] (M : Matrix α α ℝ) (hM : M.PosSemidef) :
    M.det ≤ ∏ i, M i i := by
  let g : ℝ → ℝ := fun ε => (M + ε • (1 : Matrix α α ℝ)).det - ∏ i, (M i i + ε)
  have hg : Continuous g := by
    apply Continuous.sub
    · exact Continuous.matrix_det (by fun_prop)
    · fun_prop
  have hle : ∀ ε ∈ Set.Ioi (0 : ℝ), g ε ≤ 0 := by
    intro ε hε
    have hε' : (0 : ℝ) < ε := hε
    have hD : (ε • (1 : Matrix α α ℝ)) = Matrix.diagonal (fun _ => ε) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hPD : (M + ε • (1 : Matrix α α ℝ)).PosDef := by
      rw [hD]
      rw [add_comm]
      exact (Matrix.PosDef.diagonal (fun _ => hε')).add_posSemidef hM
    have h1 := hadamard α _ hPD
    have h2 : ∏ i, (M + ε • (1 : Matrix α α ℝ)) i i = ∏ i, (M i i + ε) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Matrix.one_apply]
    show (M + ε • (1 : Matrix α α ℝ)).det - ∏ i, (M i i + ε) ≤ 0
    linarith
  have ht : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : g 0 ≤ 0 :=
    le_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin hle)
  simp only [g, zero_smul, add_zero] at h0
  linarith

end HadamardDet
