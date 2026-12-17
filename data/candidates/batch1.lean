import Mathlib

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

