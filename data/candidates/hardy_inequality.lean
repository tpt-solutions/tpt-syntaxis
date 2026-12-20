import Mathlib

open Finset

namespace HardyIneq

noncomputable def A (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), a k

noncomputable def B (a : ℕ → ℝ) (n : ℕ) : ℝ := A a n / (n + 1)

theorem A_eq (a : ℕ → ℝ) (n : ℕ) : A a n = (n + 1) * B a n := by
  unfold B
  field_simp

theorem key (a : ℕ → ℝ) (n : ℕ) :
    a (n + 1) * B a (n + 1) ≥ ((n + 3) / 2) * (B a (n + 1)) ^ 2 - ((n + 1) / 2) * (B a n) ^ 2 := by
  have hsucc : a (n + 1) = A a (n + 1) - A a n := by
    unfold A
    rw [sum_range_succ _ (n + 1)]
    ring
  have h1 : A a (n + 1) = (n + 2) * B a (n + 1) := by
    rw [A_eq]; push_cast; ring
  have h2 : A a n = (n + 1) * B a n := A_eq a n
  have h3 : a (n + 1) = (n + 2) * B a (n + 1) - (n + 1) * B a n := by
    rw [hsucc, h1, h2]
  rw [h3]
  nlinarith [sq_nonneg (B a (n + 1) - B a n), (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]

theorem Q (a : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range (N + 1), a n * B a n ≥
      (1 / 2) * ∑ n ∈ range (N + 1), (B a n) ^ 2 + ((N + 1) / 2) * (B a N) ^ 2 := by
  induction N with
  | zero =>
    have hA0 : a 0 = B a 0 := by
      have := A_eq a 0
      unfold A at this
      simp at this
      linarith
    simp only [zero_add, sum_range_one]
    rw [hA0]
    push_cast
    ring_nf
    linarith
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ (fun n => (B a n) ^ 2)]
    have hk := key a N
    push_cast at hk ⊢
    nlinarith [ih, hk]

theorem hardy_two (a : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, (B a n) ^ 2 ≤ 4 * ∑ n ∈ range N, (a n) ^ 2 := by
  cases N with
  | zero => simp
  | succ N =>
    have hQ := Q a N
    have hamgm : ∑ n ∈ range (N + 1), 2 * a n * B a n ≤
        ∑ n ∈ range (N + 1), (2 * (a n) ^ 2 + (1 / 2) * (B a n) ^ 2) := by
      apply sum_le_sum
      intro n _
      nlinarith [sq_nonneg (a n - B a n / 2)]
    have e1 : ∑ n ∈ range (N + 1), 2 * a n * B a n = 2 * ∑ n ∈ range (N + 1), a n * B a n := by
      rw [mul_sum]
      exact sum_congr rfl fun n _ => by ring
    have e2 : ∑ n ∈ range (N + 1), (2 * (a n) ^ 2 + (1 / 2) * (B a n) ^ 2) =
        2 * ∑ n ∈ range (N + 1), (a n) ^ 2 + (1 / 2) * ∑ n ∈ range (N + 1), (B a n) ^ 2 := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    rw [e1, e2] at hamgm
    have hnonneg : 0 ≤ ((N + 1) / 2) * (B a N) ^ 2 := by positivity
    linarith [hQ, hamgm, hnonneg]

end HardyIneq
