import Mathlib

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
