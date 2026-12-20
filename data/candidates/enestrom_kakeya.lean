import Mathlib

open Finset

namespace EnestromKakeya

theorem ident (a : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    (z - 1) * ∑ k ∈ range (n + 1), (a k : ℂ) * z ^ k =
      (a n : ℂ) * z ^ (n + 1) - a 0 - ∑ j ∈ range n, ((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ (fun j => ((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1))]
    push_cast
    ring

theorem bound (n : ℕ) (a : ℕ → ℝ) (h0 : 0 < a 0) (hmono : ∀ k < n, a k ≤ a (k + 1))
    (z : ℂ) (hz : ∑ k ∈ range (n + 1), (a k : ℂ) * z ^ k = 0) : ‖z‖ ≤ 1 := by
  by_contra hlt
  push_neg at hlt
  set r := ‖z‖
  have hd : ∀ j ∈ range n, 0 ≤ a (j + 1) - a j := fun j hj =>
    sub_nonneg.mpr (hmono j (mem_range.mp hj))
  have htel : ∑ j ∈ range n, (a (j + 1) - a j) = a n - a 0 := sum_range_sub a n
  have han : a 0 ≤ a n := by
    have := sum_nonneg hd
    linarith
  have han_pos : 0 < a n := lt_of_lt_of_le h0 han
  have hid := ident a z n
  rw [hz, mul_zero] at hid
  have heq : (a n : ℂ) * z ^ (n + 1) = a 0 + ∑ j ∈ range n, ((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1) := by
    linear_combination -hid
  have hnorm := congrArg (fun w : ℂ => ‖w‖) heq
  simp only at hnorm
  have hL : ‖(a n : ℂ) * z ^ (n + 1)‖ = a n * r ^ (n + 1) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg han_pos.le]
  have hR : ‖(a 0 : ℂ) + ∑ j ∈ range n, ((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1)‖
      ≤ a 0 + ∑ j ∈ range n, (a (j + 1) - a j) * r ^ n := by
    have h1 := norm_add_le (a 0 : ℂ) (∑ j ∈ range n, ((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1))
    have h2 := norm_sum_le (range n) (fun j => ((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1))
    have h3 : ∑ j ∈ range n, ‖((a (j + 1) - a j : ℝ) : ℂ) * z ^ (j + 1)‖
        ≤ ∑ j ∈ range n, (a (j + 1) - a j) * r ^ n := by
      apply sum_le_sum
      intro j hj
      have hdj := hd j hj
      have hjn : j + 1 ≤ n := mem_range.mp hj
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hdj]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right hlt.le hjn) hdj
    rw [Complex.norm_real, Real.norm_of_nonneg h0.le] at h1
    linarith [h1, h2, h3]
  rw [← hnorm, hL] at hR
  have hrn : 1 ≤ r ^ n := one_le_pow_of_one_le hlt.le n
  have hsum : ∑ j ∈ range n, (a (j + 1) - a j) * r ^ n = (a n - a 0) * r ^ n := by
    rw [← sum_mul, htel]
  rw [hsum] at hR
  have hpos : 0 < a n * r ^ n * (r - 1) := by
    apply mul_pos (mul_pos han_pos (by positivity)) (by linarith)
  have h4 : a 0 * (1 - r ^ n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith)
  have h5 : a n * r ^ (n + 1) = a n * r ^ n * r := by ring
  have h6 : a n * r ^ n * (r - 1) = a n * r ^ n * r - a n * r ^ n := by ring
  nlinarith [h4, h5, h6, hR, hpos]

end EnestromKakeya
