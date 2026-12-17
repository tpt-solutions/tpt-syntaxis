import Mathlib

-- Batch 2: screened with exact? (no single Mathlib lemma closes these). Kernel-verified, no sorry.
-- Absence from Mathlib is NOT established by this screen; a manual name search is still needed.

theorem c_nicomachus (n : ℕ) : ∑ i ∈ Finset.range n, i ^ 3 = (∑ i ∈ Finset.range n, i) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h := Finset.sum_range_id_mul_two k
    rcases k with _ | m
    · simp
    · have h' : (∑ i ∈ Finset.range (m + 1), i) * 2 = (m + 1) * m := by
        rw [h]; simp
      have h'' := congrArg (· * (m + 1)) h'
      simp only at h''
      nlinarith [h'']

theorem c_three_sum_prod (n : ℕ) :
    3 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem c_three_sum_odd_sq (n : ℕ) :
    3 * ∑ i ∈ Finset.range n, (2 * (i : ℤ) + 1) ^ 2 = (n : ℤ) * (2 * (n : ℤ) - 1) * (2 * (n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem c_thirty_sum_fourth (n : ℕ) :
    30 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 4
      = (n : ℤ) * (n + 1) * (2 * n + 1) * (3 * (n : ℤ) ^ 2 + 3 * n - 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem c_telescope_recip (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℚ) / ((i + 1) * (i + 2)) = 1 - 1 / (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem c_hm_le_gm (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    2 * x * y / (x + y) ≤ Real.sqrt (x * y) := by
  have hs : Real.sqrt (x * y) ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx.le hy.le)
  have hs0 : 0 ≤ Real.sqrt (x * y) := Real.sqrt_nonneg _
  have h2 : 2 * Real.sqrt (x * y) ≤ x + y := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (2 * Real.sqrt (x * y) - (x + y))]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hs0]

theorem c_sum_recip_product (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    4 ≤ (a + b) * (1 / a + 1 / b) := by
  have e : (a + b) * (1 / a + 1 / b) = (a + b) ^ 2 / (a * b) := by
    field_simp
    ring
  rw [e, le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (a - b)]

theorem c_fourth_power_ineq (a b : ℝ) :
    a ^ 3 * b + a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  nlinarith [mul_nonneg (sq_nonneg (a - b)) (by nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b] : (0 : ℝ) ≤ a ^ 2 + a * b + b ^ 2)]
