import Mathlib

open Finset Matrix Classical

namespace CauchyBinet

variable {R : Type*} [CommRing R]

lemma det_expand {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    M.det = ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, M (σ i) i := by
  rw [Matrix.det_apply]
  refine sum_congr rfl (fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]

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

lemma sign_sq {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
  have h : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have := congrArg (Int.cast (R := R)) h
  push_cast at this
  exact this

/-- The summand `det(A_f)·det(B_f)` is invariant under precomposing `f` with a permutation. -/
lemma D_comp_perm {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (f : Fin m → Fin n) (σ : Equiv.Perm (Fin m)) :
    (A.submatrix id (f ∘ σ)).det * (B.submatrix (f ∘ σ) id).det =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  have h1 : A.submatrix id (f ∘ σ) = (A.submatrix id f).submatrix id σ := by
    ext i j
    simp [Matrix.submatrix_apply]
  have h2 : B.submatrix (f ∘ σ) id = (B.submatrix f id).submatrix σ id := by
    ext i j
    simp [Matrix.submatrix_apply]
  rw [h1, h2, det_permute', det_permute]
  have hs := sign_sq (R := R) σ
  calc ((Equiv.Perm.sign σ : ℤ) : R) * (A.submatrix id f).det *
        (((Equiv.Perm.sign σ : ℤ) : R) * (B.submatrix f id).det)
      = (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R)) *
          ((A.submatrix id f).det * (B.submatrix f id).det) := by ring
    _ = (A.submatrix id f).det * (B.submatrix f id).det := by rw [hs, one_mul]

lemma D_noninj {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (f : Fin m → Fin n) (hf : ¬ Function.Injective f) :
    (A.submatrix id f).det * (B.submatrix f id).det = 0 := by
  obtain ⟨i, j, hfij, hij⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    simpa [Function.Injective] using hf
  have hcol : (A.submatrix id f).det = 0 :=
    det_zero_of_column_eq hij (fun k => by simp [hfij])
  rw [hcol, zero_mul]

/-- For each `f`, exactly one column permutation `σ` makes `f ∘ σ` strictly monotone
(when `f` is injective), and none does otherwise. -/
lemma fibre {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (f : Fin m → Fin n) :
    ∑ σ : Equiv.Perm (Fin m), (if StrictMono (f ∘ σ) then
      (A.submatrix id f).det * (B.submatrix f id).det else 0) =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  by_cases hinj : Function.Injective f
  · have hs : StrictMono (f ∘ Tuple.sort f) :=
      Monotone.strictMono_of_injective (Tuple.monotone_sort f)
        (hinj.comp (Equiv.injective _))
    rw [Finset.sum_eq_single (Tuple.sort f)]
    · rw [if_pos hs]
    · intro τ _ hτ
      rw [if_neg]
      intro hτs
      apply hτ
      have hr : Set.range (f ∘ τ) = Set.range (f ∘ Tuple.sort f) := by
        rw [Function.Surjective.range_comp τ.surjective,
          Function.Surjective.range_comp (Tuple.sort f).surjective]
      haveI : WellFoundedLT (Fin m) := Finite.to_wellFoundedLT
      have heq : f ∘ τ = f ∘ Tuple.sort f :=
        (StrictMono.range_inj (f := f ∘ τ) (g := f ∘ Tuple.sort f) hτs hs).1 hr
      exact Equiv.ext (fun i => hinj (congrFun heq i))
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hzero : ∀ σ : Equiv.Perm (Fin m), ¬ StrictMono (f ∘ σ) := by
      intro σ hsm
      apply hinj
      have hfeq : f = (f ∘ σ) ∘ σ.symm := by
        ext i
        simp
      rw [hfeq]
      exact hsm.injective.comp σ.symm.injective
    rw [D_noninj A B f hinj]
    exact sum_eq_zero (fun σ _ => if_neg (hzero σ))

theorem cauchy_binet [IsDomain R] [CharZero R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det = ∑ f ∈ (univ : Finset (Fin m → Fin n)).filter (fun f => StrictMono f),
      (A.submatrix id f).det * (B.submatrix f id).det := by
  set G : (Fin m → Fin n) → R := fun g =>
    if StrictMono g then (A.submatrix id g).det * (B.submatrix g id).det else 0 with hG
  have hsum : ∑ f : Fin m → Fin n, (A.submatrix id f).det * (B.submatrix f id).det =
      ∑ _σ : Equiv.Perm (Fin m), ∑ g : Fin m → Fin n, G g := by
    calc ∑ f : Fin m → Fin n, (A.submatrix id f).det * (B.submatrix f id).det
        = ∑ f : Fin m → Fin n, ∑ σ : Equiv.Perm (Fin m), (if StrictMono (f ∘ σ) then
            (A.submatrix id f).det * (B.submatrix f id).det else 0) :=
          sum_congr rfl (fun f _ => (fibre A B f).symm)
      _ = ∑ σ : Equiv.Perm (Fin m), ∑ f : Fin m → Fin n, (if StrictMono (f ∘ σ) then
            (A.submatrix id f).det * (B.submatrix f id).det else 0) := Finset.sum_comm
      _ = ∑ _σ : Equiv.Perm (Fin m), ∑ g : Fin m → Fin n, G g := by
          refine sum_congr rfl (fun σ _ => ?_)
          have hbij : Function.Bijective (fun f : Fin m → Fin n => f ∘ σ) := by
            constructor
            · intro f g h
              funext i
              have := congrFun h (σ.symm i)
              simpa using this
            · intro g
              exact ⟨g ∘ σ.symm, by ext i; simp⟩
          refine Fintype.sum_bijective (fun f : Fin m → Fin n => f ∘ σ) hbij _ _ (fun f => ?_)
          simp only [hG]
          rw [D_comp_perm A B f σ]
  have hfac := cauchy_binet_factorial A B
  have hsum2 : ∑ _σ : Equiv.Perm (Fin m), ∑ g : Fin m → Fin n, G g =
      (m.factorial : R) * ∑ g ∈ (univ : Finset (Fin m → Fin n)).filter (fun f => StrictMono f),
        (A.submatrix id g).det * (B.submatrix g id).det := by
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Finset.sum_filter]
  have hm : (m.factorial : R) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  apply mul_left_cancel₀ hm
  rw [hfac, hsum, hsum2]

end CauchyBinet
