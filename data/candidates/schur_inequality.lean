import Mathlib

namespace SchurInequality

lemma ordered {x y z : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
  nlinarith [mul_nonneg (sq_nonneg (x - y)) (by linarith : (0 : ℝ) ≤ x + y - z),
    mul_nonneg hz (mul_nonneg (by linarith : (0 : ℝ) ≤ x - z) (by linarith : (0 : ℝ) ≤ y - z))]

theorem schur_degree_one (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3 <;>
    first
    | nlinarith [ordered (x := x) (y := y) (z := z) hz (by linarith) (by linarith)]
    | nlinarith [ordered (x := x) (y := z) (z := y) hy (by linarith) (by linarith)]
    | nlinarith [ordered (x := y) (y := x) (z := z) hz (by linarith) (by linarith)]
    | nlinarith [ordered (x := y) (y := z) (z := x) hx (by linarith) (by linarith)]
    | nlinarith [ordered (x := z) (y := x) (z := y) hy (by linarith) (by linarith)]
    | nlinarith [ordered (x := z) (y := y) (z := x) hx (by linarith) (by linarith)]

end SchurInequality

