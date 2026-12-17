import Mathlib

-- C13: Ceva's theorem for a non-degenerate triangle ABC in ℝ × ℝ. The points on the open sides are
--   D = (1-d)B + dC  (on BC),   E = (1-e)C + eA  (on CA),   F = (1-f)A + fB  (on AB),
-- with d, e, f ∈ (0,1). The cevians AD, BE, CF are concurrent (share a point, each line given by a
-- real parameter) if and only if (1-d)(1-e)(1-f) = d·e·f. Mathlib has no Ceva or Menelaus result
-- (grep: no matches).

/-- Affine independence from a nonzero determinant: a linear relation with coefficients summing
to zero forces all coefficients to vanish. -/
theorem ceva_coef_zero (A B C : ℝ × ℝ)
    (hdet : (A.1 - C.1) * (B.2 - C.2) - (A.2 - C.2) * (B.1 - C.1) ≠ 0)
    (a b c : ℝ) (hsum : a + b + c = 0)
    (h1 : a * A.1 + b * B.1 + c * C.1 = 0) (h2 : a * A.2 + b * B.2 + c * C.2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc : c = -a - b := by linarith
  subst hc
  have ha : a * ((A.1 - C.1) * (B.2 - C.2) - (A.2 - C.2) * (B.1 - C.1)) = 0 := by
    linear_combination (B.2 - C.2) * h1 - (B.1 - C.1) * h2
  have hb : b * ((A.1 - C.1) * (B.2 - C.2) - (A.2 - C.2) * (B.1 - C.1)) = 0 := by
    linear_combination (A.1 - C.1) * h2 - (A.2 - C.2) * h1
  have ha0 : a = 0 := (mul_eq_zero.1 ha).resolve_right hdet
  have hb0 : b = 0 := (mul_eq_zero.1 hb).resolve_right hdet
  subst ha0
  subst hb0
  exact ⟨rfl, rfl, by ring⟩

theorem ceva_concurrent_iff (A B C : ℝ × ℝ)
    (hdet : (A.1 - C.1) * (B.2 - C.2) - (A.2 - C.2) * (B.1 - C.1) ≠ 0)
    (d e f : ℝ) (hd : 0 < d) (hd' : d < 1) (he : 0 < e) (he' : e < 1) (hf : 0 < f) (hf' : f < 1) :
    (∃ P : ℝ × ℝ,
        (∃ s : ℝ, P = (1 - s) • A + s • ((1 - d) • B + d • C)) ∧
        (∃ u : ℝ, P = (1 - u) • B + u • ((1 - e) • C + e • A)) ∧
        (∃ v : ℝ, P = (1 - v) • C + v • ((1 - f) • A + f • B))) ↔
      (1 - d) * (1 - e) * (1 - f) = d * e * f := by
  constructor
  · rintro ⟨P, ⟨s, hs⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩
    have eq1 : (1 - s) • A + s • ((1 - d) • B + d • C) = (1 - v) • C + v • ((1 - f) • A + f • B) :=
      hs.symm.trans hv
    have eq2 : (1 - u) • B + u • ((1 - e) • C + e • A) = (1 - v) • C + v • ((1 - f) • A + f • B) :=
      hu.symm.trans hv
    have h1a := congrArg Prod.fst eq1
    have h2a := congrArg Prod.snd eq1
    have h1b := congrArg Prod.fst eq2
    have h2b := congrArg Prod.snd eq2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1a h2a h1b h2b
    obtain ⟨E1, E2, _⟩ := ceva_coef_zero A B C hdet
      ((1 - s) - v * (1 - f)) (s * (1 - d) - v * f) (s * d - (1 - v)) (by ring)
      (by linear_combination h1a) (by linear_combination h2a)
    obtain ⟨G1, G5, _⟩ := ceva_coef_zero A B C hdet
      (u * e - v * (1 - f)) ((1 - u) - v * f) (u * (1 - e) - (1 - v)) (by ring)
      (by linear_combination h1b) (by linear_combination h2b)
    have ha : s * (1 - e + e * d) - (1 - e) = 0 := by
      linear_combination e * (G5 - E2) + (G1 - E1)
    have hc : s * ((1 - d) * (1 - f) + f) - f = 0 := by
      linear_combination (1 - f) * E2 - f * E1
    linear_combination (-((1 - d) * (1 - f) + f)) * ha + (1 - e + e * d) * hc
  · intro hC
    have hX : 0 < (1 - d) * (1 - f) + f := by
      have := mul_pos (sub_pos.2 hd') (sub_pos.2 hf')
      linarith
    obtain ⟨s, hsX⟩ : ∃ s : ℝ, s * ((1 - d) * (1 - f) + f) = f :=
      ⟨f / ((1 - d) * (1 - f) + f), div_mul_cancel₀ f hX.ne'⟩
    have hsY_aux : ((1 - d) * (1 - f) + f) * (s * (1 - e + e * d) - (1 - e)) = 0 := by
      linear_combination (1 - e + e * d) * hsX - hC
    have hsY : s * (1 - e + e * d) - (1 - e) = 0 :=
      (mul_eq_zero.1 hsY_aux).resolve_left hX.ne'
    obtain ⟨v, hvf⟩ : ∃ v : ℝ, v * f = s * (1 - d) :=
      ⟨s * (1 - d) / f, div_mul_cancel₀ _ hf.ne'⟩
    have hvC : 1 - v = s * d := by
      have : f * (1 - v) = f * (s * d) := by
        linear_combination (-1 : ℝ) * hvf - hsX
      exact mul_left_cancel₀ hf.ne' this
    have hvA : v * (1 - f) = 1 - s := by
      linear_combination (-1 : ℝ) * hvC - hvf
    refine ⟨(1 - s) • A + s • ((1 - d) • B + d • C), ⟨s, rfl⟩, ⟨1 - s * (1 - d), ?_⟩,
      ⟨v, ?_⟩⟩
    · ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination (C.1 - A.1) * hsY
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination (C.2 - A.2) * hsY
    · ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination (-A.1) * hvA - B.1 * hvf - C.1 * hvC
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination (-A.2) * hvA - B.2 * hvf - C.2 * hvC
