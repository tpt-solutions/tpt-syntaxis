import Mathlib

-- C15: Desargues' theorem in ℝ × ℝ. Triangles ABC and A'B'C' are perspective from O: A' = O + t(A-O),
-- B' = O + u(B-O), C' = O + v(C-O). Intersection points X = AB ∩ A'B', Y = BC ∩ B'C', Z = CA ∩ C'A'
-- are collinear. Mathlib has no Desargues result (grep: no matches).

theorem coeff_zero_of_det (a1 a2 b1 b2 α β : ℝ) (hd : a1 * b2 - a2 * b1 ≠ 0)
    (h1 : α * a1 + β * b1 = 0) (h2 : α * a2 + β * b2 = 0) : α = 0 ∧ β = 0 := by
  have hα : α * (a1 * b2 - a2 * b1) = 0 := by linear_combination b2 * h1 - b1 * h2
  have hβ : β * (a1 * b2 - a2 * b1) = 0 := by linear_combination a1 * h2 - a2 * h1
  exact ⟨(mul_eq_zero.1 hα).resolve_right hd, (mul_eq_zero.1 hβ).resolve_right hd⟩

theorem desargues_step (O P Q X : ℝ × ℝ) (t u x x' : ℝ)
    (hd : (P.1 - O.1) * (Q.2 - O.2) - (P.2 - O.2) * (Q.1 - O.1) ≠ 0)
    (h1 : X = P + x • (Q - P))
    (h2 : X = (O + t • (P - O)) + x' • ((O + u • (Q - O)) - (O + t • (P - O)))) :
    x * (t - u) = u * (t - 1) := by
  have e1 := congrArg Prod.fst (h1.symm.trans h2)
  have e2 := congrArg Prod.snd (h1.symm.trans h2)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul] at e1 e2
  obtain ⟨hα, hβ⟩ := coeff_zero_of_det (P.1 - O.1) (P.2 - O.2) (Q.1 - O.1) (Q.2 - O.2)
    (1 - x - t + x' * t) (x - x' * u) hd (by linear_combination e1) (by linear_combination e2)
  linear_combination u * hα + t * hβ

theorem desargues (O A B C X Y Z : ℝ × ℝ) (t u v x x' y y' z z' : ℝ)
    (hOA : (A.1 - O.1) * (B.2 - O.2) - (A.2 - O.2) * (B.1 - O.1) ≠ 0)
    (hOB : (B.1 - O.1) * (C.2 - O.2) - (B.2 - O.2) * (C.1 - O.1) ≠ 0)
    (hOC : (C.1 - O.1) * (A.2 - O.2) - (C.2 - O.2) * (A.1 - O.1) ≠ 0)
    (htu : t ≠ u) (huv : u ≠ v) (hvt : v ≠ t)
    (hX1 : X = A + x • (B - A))
    (hX2 : X = (O + t • (A - O)) + x' • ((O + u • (B - O)) - (O + t • (A - O))))
    (hY1 : Y = B + y • (C - B))
    (hY2 : Y = (O + u • (B - O)) + y' • ((O + v • (C - O)) - (O + u • (B - O))))
    (hZ1 : Z = C + z • (A - C))
    (hZ2 : Z = (O + v • (C - O)) + z' • ((O + t • (A - O)) - (O + v • (C - O)))) :
    (Y.1 - X.1) * (Z.2 - X.2) - (Y.2 - X.2) * (Z.1 - X.1) = 0 := by
  have hx := desargues_step O A B X t u x x' hOA hX1 hX2
  have hy := desargues_step O B C Y u v y y' hOB hY1 hY2
  have hz := desargues_step O C A Z v t z z' hOC hZ1 hZ2
  have htu' : t - u ≠ 0 := sub_ne_zero.2 htu
  have huv' : u - v ≠ 0 := sub_ne_zero.2 huv
  have hvt' : v - t ≠ 0 := sub_ne_zero.2 hvt
  have hx' : x = u * (t - 1) / (t - u) := by rw [eq_div_iff htu']; exact hx
  have hy' : y = v * (u - 1) / (u - v) := by rw [eq_div_iff huv']; exact hy
  have hz' : z = t * (v - 1) / (v - t) := by rw [eq_div_iff hvt']; exact hz
  have hm : (1 - x) * (1 - y) * (1 - z) + x * y * z = 0 := by
    rw [hx', hy', hz']
    field_simp
    ring
  have key : (Y.1 - X.1) * (Z.2 - X.2) - (Y.2 - X.2) * (Z.1 - X.1) =
      ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) *
        ((1 - x) * (1 - y) * (1 - z) + x * y * z) := by
    subst hX1 hY1 hZ1
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  rw [key, hm, mul_zero]
