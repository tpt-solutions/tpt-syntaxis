import Mathlib

namespace NesbittInequality

theorem nesbitt (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  have h1 : 0 < b + c := by linarith
  have h2 : 0 < c + a := by linarith
  have h3 : 0 < a + b := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ (mul_pos h1 h2).ne' h3.ne',
    le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
    mul_pos ha hb, mul_pos hb hc, mul_pos hc ha,
    mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)),
    mul_nonneg hc.le (sq_nonneg (a - b))]

end NesbittInequality
