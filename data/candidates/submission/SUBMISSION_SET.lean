import Mathlib

-- Submission candidate set: 20 statements (helpers schur_ordered included). Kernel-verified, no sorry.
-- Absence from Mathlib is screened with exact? only; NOT confirmed by a maintainer. See SUBMISSION_SET.md.


-- C1: Nesbitt's inequality. Not found in Mathlib or Archive (grep). Kernel-verified.
theorem nesbitt (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_add_div _ _ (by positivity) (by positivity), le_div_iff (by positivity)]
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
    mul_pos ha hb, mul_pos hb hc, mul_pos ha hc, mul_pos (mul_pos ha hb) hc]

-- C2: Schur's inequality with exponent t = 1. Not found in Mathlib or Archive (grep). Kernel-verified.
theorem schur_ordered (x y z : ℝ) (hz : 0 ≤ z) (hxy : y ≤ x) (hyz : z ≤ y) :
    0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
  nlinarith [mul_nonneg (sq_nonneg (x - y)) (by linarith : (0:ℝ) ≤ x + y - z),
    mul_nonneg hz (mul_nonneg (by linarith : (0:ℝ) ≤ x - z) (by linarith : (0:ℝ) ≤ y - z))]

theorem schur_deg1 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  all_goals first
    | nlinarith [schur_ordered a b c hc (by linarith) (by linarith)]
    | nlinarith [schur_ordered a c b hb (by linarith) (by linarith)]
    | nlinarith [schur_ordered b a c hc (by linarith) (by linarith)]
    | nlinarith [schur_ordered b c a ha (by linarith) (by linarith)]
    | nlinarith [schur_ordered c a b hb (by linarith) (by linarith)]
    | nlinarith [schur_ordered c b a ha (by linarith) (by linarith)]


-- Batch 1: elementary identities and inequalities. Each theorem is kernel-verified (no sorry).
-- Screened with `exact?`: none of these is closed by a single Mathlib lemma (the four duplicate-screen
-- hits were left out). That does not prove absence from Mathlib; each needs a manual name search
-- before any PR.

theorem c_odd_sum (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

theorem c_sum_sq (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem c_fib_sum (n : ℕ) : ∑ i ∈ Finset.range n, Nat.fib i + 1 = Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show k + 1 + 1 = k + 2 from rfl, Nat.fib_add_two]
    omega

theorem c_six_dvd (n : ℤ) : 6 ∣ n ^ 3 - n := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp [pow_succ, Int.sub_emod, Int.mul_emod, h]

theorem c_cassini (n : ℕ) :
    (Nat.fib (n + 2) : ℤ) * Nat.fib n - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    show (Nat.fib (k + 3) : ℤ) * Nat.fib (k + 1) - (Nat.fib (k + 2) : ℤ) ^ 2 = (-1) ^ (k + 2)
    rw [h2, h1]
    rw [h1] at ih
    push_cast at ih ⊢
    linear_combination (-1 : ℤ) * ih

theorem c_sum_sq_choose (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 = (2 * n).choose n := by
  rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.choose_symm hk', sq]

theorem c_weighted_choose (n : ℕ) :
    2 * ∑ k ∈ Finset.range (n + 1), k * n.choose k = n * 2 ^ n := by
  have hle : ∀ k ∈ Finset.range (n + 1), k ≤ n :=
    fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsym : ∑ k ∈ Finset.range (n + 1), k * n.choose k
      = ∑ k ∈ Finset.range (n + 1), (n - k) * n.choose k := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := hle k hk
    rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm (by omega : k ≤ n)]
  have hadd : ∑ k ∈ Finset.range (n + 1), (k * n.choose k + (n - k) * n.choose k)
      = ∑ k ∈ Finset.range (n + 1), n * n.choose k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [← add_mul, Nat.add_sub_cancel' (hle k hk)]
  rw [Finset.sum_add_distrib, ← hsym, ← Finset.mul_sum, Nat.sum_range_choose] at hadd
  omega

theorem c_sum_three_sq (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem c_ratio_ge_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 2 ≤ a / b + b / a := by
  rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff (by positivity)]
  nlinarith [sq_nonneg (a - b)]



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


theorem c_four_triple_product (n : ℕ) :
    4 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

