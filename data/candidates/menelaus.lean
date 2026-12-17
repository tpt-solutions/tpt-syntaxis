import Mathlib

-- C14: Menelaus' theorem for a non-degenerate triangle ABC in ℝ × ℝ. The points D, E, F lie on the
-- lines BC, CA, AB with parameters d, e, f ∈ ℝ (unrestricted). They are collinear exactly when
-- d·e·f + (1-d)(1-e)(1-f) = 0. Mathlib has no Menelaus result (grep: no matches).

theorem menelaus_collinear_iff (A B C : ℝ × ℝ)
    (hdet : (A.1 - C.1) * (B.2 - C.2) - (A.2 - C.2) * (B.1 - C.1) ≠ 0)
    (d e f : ℝ) :
    let D := (1 - d) • B + d • C
    let E := (1 - e) • C + e • A
    let F := (1 - f) • A + f • B
    (E.1 - D.1) * (F.2 - D.2) - (E.2 - D.2) * (F.1 - D.1) = 0 ↔
      d * e * f + (1 - d) * (1 - e) * (1 - f) = 0 := by
  intro D E F
  have key : (E.1 - D.1) * (F.2 - D.2) - (E.2 - D.2) * (F.1 - D.1) =
      ((A.1 - C.1) * (B.2 - C.2) - (A.2 - C.2) * (B.1 - C.1)) *
        (d * e * f + (1 - d) * (1 - e) * (1 - f)) := by
    simp only [D, E, F, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [key]
  constructor
  · intro h
    exact (mul_eq_zero.1 h).resolve_left hdet
  · intro h
    rw [h, mul_zero]
