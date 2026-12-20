import Mathlib

open Matrix

namespace CauchyInterlace

theorem quad_eq {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ) (a : Fin m → ℝ) (x : Fin m → ℝ) :
    x ⬝ᵥ ((V * diagonal a * Vᵀ) *ᵥ x) = ∑ k, a k * (Vᵀ *ᵥ x) k ^ 2 := by
  have h1 : (V * diagonal a * Vᵀ) *ᵥ x = V *ᵥ (diagonal a *ᵥ (Vᵀ *ᵥ x)) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, dotProduct_mulVec, ← mulVec_transpose V x]
  unfold dotProduct
  simp only [mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem norm_eq {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ) (hV : V * Vᵀ = 1) (x : Fin m → ℝ) :
    x ⬝ᵥ x = ∑ k, (Vᵀ *ᵥ x) k ^ 2 := by
  calc x ⬝ᵥ x = x ⬝ᵥ ((V * Vᵀ) *ᵥ x) := by rw [hV, Matrix.one_mulVec]
    _ = x ⬝ᵥ (V *ᵥ (Vᵀ *ᵥ x)) := by rw [mulVec_mulVec]
    _ = (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ x) := by rw [dotProduct_mulVec, ← mulVec_transpose V x]
    _ = ∑ k, (Vᵀ *ᵥ x) k ^ 2 := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem lo_bound {m : ℕ} (a : Fin m → ℝ) (ha : Monotone a) (i : Fin m) (d : Fin m → ℝ)
    (hd : ∀ k, k < i → d k = 0) :
    a i * ∑ k, d k ^ 2 ≤ ∑ k, a k * d k ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k < i
  · simp [hd k hk]
  · exact mul_le_mul_of_nonneg_right (ha (not_lt.mp hk)) (sq_nonneg _)

theorem hi_bound {m : ℕ} (b : Fin m → ℝ) (hb : Monotone b) (i : Fin m) (d : Fin m → ℝ)
    (hd : ∀ k, i < k → d k = 0) :
    ∑ k, b k * d k ^ 2 ≤ b i * ∑ k, d k ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : i < k
  · simp [hd k hk]
  · exact mul_le_mul_of_nonneg_right (hb (not_lt.mp hk)) (sq_nonneg _)

def emb {n : ℕ} (y : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) y 0

theorem mulVec_emb {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (y : Fin n → ℝ)
    (j : Fin (n + 1)) : (M *ᵥ emb y) j = ∑ l : Fin n, M j (Fin.castSucc l) * y l := by
  simp [emb, mulVec, dotProduct, Fin.sum_univ_castSucc]

theorem quad_emb {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (y : Fin n → ℝ) :
    y ⬝ᵥ ((A.submatrix Fin.castSucc Fin.castSucc) *ᵥ y) = emb y ⬝ᵥ (A *ᵥ emb y) := by
  simp [emb, dotProduct, mulVec, Fin.sum_univ_castSucc, submatrix]

theorem norm_emb {n : ℕ} (y : Fin n → ℝ) : y ⬝ᵥ y = emb y ⬝ᵥ emb y := by
  simp [emb, dotProduct, Fin.sum_univ_castSucc]

theorem exists_kernel {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (hrow : ∀ j, M i j = 0) : ∃ y : Fin n → ℝ, y ≠ 0 ∧ M *ᵥ y = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mpr (Matrix.det_eq_zero_of_row_eq_zero i hrow)

theorem interlace {n : ℕ} (A V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (a : Fin (n + 1) → ℝ)
    (hV : V * Vᵀ = 1) (hA : A = V * diagonal a * Vᵀ) (ha : Monotone a)
    (W : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hW : W * Wᵀ = 1) (hB : A.submatrix Fin.castSucc Fin.castSucc = W * diagonal b * Wᵀ)
    (hb : Monotone b) (i : Fin n) :
    a i.castSucc ≤ b i ∧ b i ≤ a i.succ := by
  have hQA : ∀ x, x ⬝ᵥ (A *ᵥ x) = ∑ k, a k * (Vᵀ *ᵥ x) k ^ 2 := fun x => by
    rw [hA]; exact quad_eq V a x
  have hQB : ∀ y, y ⬝ᵥ ((A.submatrix Fin.castSucc Fin.castSucc) *ᵥ y) =
      ∑ k, b k * (Wᵀ *ᵥ y) k ^ 2 := fun y => by
    rw [hB]; exact quad_eq W b y
  have hpos : ∀ y : Fin n → ℝ, y ≠ 0 → 0 < y ⬝ᵥ y := by
    intro y hy
    have h0 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg (fun k _ => mul_self_nonneg (y k))
    rcases h0.lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hy
  constructor
  · -- a i ≤ b i
    obtain ⟨y, hy0, hy⟩ := exists_kernel
      (fun k l => if k < i then Vᵀ (Fin.castSucc k) (Fin.castSucc l)
        else if i < k then Wᵀ k l else 0) i (fun j => by simp)
    have hA1 : ∀ j : Fin (n + 1), j < Fin.castSucc i → (Vᵀ *ᵥ emb y) j = 0 := by
      intro j hj
      have hjn : (j : ℕ) < n := by
        have := Fin.lt_def.mp hj
        simp at this
        omega
      have hk : (⟨j, hjn⟩ : Fin n) < i := by
        rw [Fin.lt_def]
        have := Fin.lt_def.mp hj
        simp at this
        simpa using this
      have hjk : j = Fin.castSucc (⟨j, hjn⟩ : Fin n) := Fin.ext rfl
      have hc := congrFun hy (⟨j, hjn⟩ : Fin n)
      simp only [mulVec, dotProduct, hk, if_true, Pi.zero_apply] at hc
      rw [hjk, mulVec_emb]
      exact hc
    have hB2 : ∀ k : Fin n, i < k → (Wᵀ *ᵥ y) k = 0 := by
      intro k hk
      have hc := congrFun hy k
      have hk' : ¬ k < i := not_lt.mpr hk.le
      simp only [mulVec, dotProduct, hk', hk, if_true, if_false, Pi.zero_apply] at hc ⊢
      exact hc
    have e1 : ∑ k, a k * (Vᵀ *ᵥ emb y) k ^ 2 = ∑ k, b k * (Wᵀ *ᵥ y) k ^ 2 := by
      rw [← hQA, ← quad_emb, hQB]
    have e2 : ∑ k, (Vᵀ *ᵥ emb y) k ^ 2 = ∑ k, (Wᵀ *ᵥ y) k ^ 2 := by
      rw [← norm_eq V hV, ← norm_emb, ← norm_eq W hW]
    have key : a i.castSucc * (y ⬝ᵥ y) ≤ b i * (y ⬝ᵥ y) := by
      calc a i.castSucc * (y ⬝ᵥ y) = a i.castSucc * ∑ k, (Wᵀ *ᵥ y) k ^ 2 := by
            rw [norm_eq W hW y]
        _ = a i.castSucc * ∑ k, (Vᵀ *ᵥ emb y) k ^ 2 := by rw [e2]
        _ ≤ ∑ k, a k * (Vᵀ *ᵥ emb y) k ^ 2 := lo_bound a ha i.castSucc _ hA1
        _ = ∑ k, b k * (Wᵀ *ᵥ y) k ^ 2 := e1
        _ ≤ b i * ∑ k, (Wᵀ *ᵥ y) k ^ 2 := hi_bound b hb i _ hB2
        _ = b i * (y ⬝ᵥ y) := by rw [norm_eq W hW y]
    exact le_of_mul_le_mul_right key (hpos y hy0)
  · obtain ⟨y, hy0, hy⟩ := exists_kernel
      (fun k l => if k < i then Wᵀ k l
        else if i < k then Vᵀ (Fin.succ k) (Fin.castSucc l) else 0) i (fun j => by simp)
    have hB1 : ∀ k : Fin n, k < i → (Wᵀ *ᵥ y) k = 0 := by
      intro k hk
      have hc := congrFun hy k
      simp only [mulVec, dotProduct, hk, if_true, Pi.zero_apply] at hc ⊢
      exact hc
    have hA2 : ∀ j : Fin (n + 1), Fin.succ i < j → (Vᵀ *ᵥ emb y) j = 0 := by
      intro j hj
      have hjlt := Fin.lt_def.mp hj
      have hjn : (j : ℕ) - 1 < n := by
        have := j.isLt
        simp at hjlt
        omega
      have hk : i < (⟨(j : ℕ) - 1, hjn⟩ : Fin n) := by
        rw [Fin.lt_def]
        simp at hjlt ⊢
        omega
      have hjk : j = Fin.succ (⟨(j : ℕ) - 1, hjn⟩ : Fin n) := by
        apply Fin.ext
        simp at hjlt ⊢
        omega
      have hc := congrFun hy (⟨(j : ℕ) - 1, hjn⟩ : Fin n)
      have hk' : ¬ (⟨(j : ℕ) - 1, hjn⟩ : Fin n) < i := not_lt.mpr hk.le
      simp only [mulVec, dotProduct, hk', hk, if_true, if_false, Pi.zero_apply] at hc
      rw [hjk, mulVec_emb]
      exact hc
    have key : b i * (y ⬝ᵥ y) ≤ a i.succ * (y ⬝ᵥ y) := by
      calc b i * (y ⬝ᵥ y) = b i * ∑ k, (Wᵀ *ᵥ y) k ^ 2 := by rw [norm_eq W hW y]
        _ ≤ ∑ k, b k * (Wᵀ *ᵥ y) k ^ 2 := lo_bound b hb i _ hB1
        _ = ∑ k, a k * (Vᵀ *ᵥ emb y) k ^ 2 := by rw [← hQB, quad_emb, hQA]
        _ ≤ a i.succ * ∑ k, (Vᵀ *ᵥ emb y) k ^ 2 := hi_bound a ha i.succ _ hA2
        _ = a i.succ * (y ⬝ᵥ y) := by rw [← norm_eq V hV, ← norm_emb]
    exact le_of_mul_le_mul_right key (hpos y hy0)

end CauchyInterlace
