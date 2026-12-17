import Mathlib

-- C18: Pappus' theorem in normal coordinates. Points A, B, C lie on the x-axis and A', B', C' lie on
-- the vertical line x = p (the two lines are not parallel, meeting at (p, 0)). Let X = AB' ∩ A'B,
-- Y = BC' ∩ B'C, Z = CA' ∩ C'A. Then X, Y, Z are collinear. Every pair of non-parallel lines is
-- carried to this position by an affine change of coordinates, so this is Pappus in normal form.
-- Mathlib has no Pappus result (grep: no matches).

theorem pappus_coord (a b c α β γ p x1 y1 x2 y2 x3 y3 : ℝ)
    (hΔ1 : α * (p - a) - β * (p - b) ≠ 0)
    (hΔ2 : β * (p - b) - γ * (p - c) ≠ 0)
    (hΔ3 : γ * (p - c) - α * (p - a) ≠ 0)
    (hX1 : β * (x1 - a) - (p - a) * y1 = 0) (hX2 : α * (x1 - b) - (p - b) * y1 = 0)
    (hY1 : γ * (x2 - b) - (p - b) * y2 = 0) (hY2 : β * (x2 - c) - (p - c) * y2 = 0)
    (hZ1 : α * (x3 - c) - (p - c) * y3 = 0) (hZ2 : γ * (x3 - a) - (p - a) * y3 = 0) :
    (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) = 0 := by
  have ex1 : x1 = (-β * a * (p - b) + α * b * (p - a)) / (α * (p - a) - β * (p - b)) := by
    rw [eq_div_iff hΔ1]
    linear_combination (-(p - b)) * hX1 + (p - a) * hX2
  have ey1 : y1 = α * β * (b - a) / (α * (p - a) - β * (p - b)) := by
    rw [eq_div_iff hΔ1]
    linear_combination (-α) * hX1 + β * hX2
  have ex2 : x2 = (-γ * b * (p - c) + β * c * (p - b)) / (β * (p - b) - γ * (p - c)) := by
    rw [eq_div_iff hΔ2]
    linear_combination (-(p - c)) * hY1 + (p - b) * hY2
  have ey2 : y2 = β * γ * (c - b) / (β * (p - b) - γ * (p - c)) := by
    rw [eq_div_iff hΔ2]
    linear_combination (-β) * hY1 + γ * hY2
  have ex3 : x3 = (-α * c * (p - a) + γ * a * (p - c)) / (γ * (p - c) - α * (p - a)) := by
    rw [eq_div_iff hΔ3]
    linear_combination (-(p - a)) * hZ1 + (p - c) * hZ2
  have ey3 : y3 = γ * α * (a - c) / (γ * (p - c) - α * (p - a)) := by
    rw [eq_div_iff hΔ3]
    linear_combination (-γ) * hZ1 + α * hZ2
  rw [ex1, ey1, ex2, ey2, ex3, ey3]
  field_simp
  ring
