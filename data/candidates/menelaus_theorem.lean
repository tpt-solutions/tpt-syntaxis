import Mathlib

namespace Menelaus

lemma cross_zero_of_normal (α β u1 u2 w1 w2 : ℝ) (hn : α ≠ 0 ∨ β ≠ 0)
    (hu : α * u1 + β * u2 = 0) (hw : α * w1 + β * w2 = 0) :
    u1 * w2 - u2 * w1 = 0 := by
  rcases hn with h | h
  · have h' : α * (u1 * w2 - u2 * w1) = 0 := by linear_combination w2 * hu - u2 * hw
    exact (mul_eq_zero.1 h').resolve_left h
  · have h' : β * (u1 * w2 - u2 * w1) = 0 := by linear_combination u1 * hw - w1 * hu
    exact (mul_eq_zero.1 h').resolve_left h

lemma exists_normal (u1 u2 w1 w2 : ℝ) (h : u1 * w2 - u2 * w1 = 0) :
    ∃ n1 n2 : ℝ, (n1 ≠ 0 ∨ n2 ≠ 0) ∧ n1 * u1 + n2 * u2 = 0 ∧ n1 * w1 + n2 * w2 = 0 := by
  by_cases hu : u1 ≠ 0 ∨ u2 ≠ 0
  · refine ⟨-u2, u1, ?_, by ring, by linear_combination h⟩
    rcases hu with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (neg_ne_zero.2 h1)
  · push_neg at hu
    obtain ⟨hu1, hu2⟩ := hu
    by_cases hw : w1 ≠ 0 ∨ w2 ≠ 0
    · refine ⟨-w2, w1, ?_, by rw [hu1, hu2]; ring, by ring⟩
      rcases hw with h1 | h1
      · exact Or.inr h1
      · exact Or.inl (neg_ne_zero.2 h1)
    · push_neg at hw
      obtain ⟨hw1, hw2⟩ := hw
      exact ⟨1, 0, Or.inl one_ne_zero, by rw [hu1, hu2]; ring, by rw [hw1, hw2]; ring⟩

theorem menelaus (a1 a2 b1 b2 c1 c2 d e f D1 D2 E1 E2 F1 F2 : ℝ)
    (hdet : (b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1) ≠ 0)
    (hD1 : D1 = (1 - d) * b1 + d * c1) (hD2 : D2 = (1 - d) * b2 + d * c2)
    (hE1 : E1 = (1 - e) * c1 + e * a1) (hE2 : E2 = (1 - e) * c2 + e * a2)
    (hF1 : F1 = (1 - f) * a1 + f * b1) (hF2 : F2 = (1 - f) * a2 + f * b2) :
    (∃ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α * D1 + β * D2 = γ ∧ α * E1 + β * E2 = γ ∧
        α * F1 + β * F2 = γ) ↔
      d * e * f = -((1 - d) * (1 - e) * (1 - f)) := by
  have hid : (E1 - D1) * (F2 - D2) - (E2 - D2) * (F1 - D1) =
      (1 - d - e - f + d * e + d * f + e * f) *
        ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) := by
    rw [hD1, hD2, hE1, hE2, hF1, hF2]
    ring
  constructor
  · rintro ⟨α, β, γ, hn, hD, hE, hF⟩
    have hu : α * (E1 - D1) + β * (E2 - D2) = 0 := by linear_combination hE - hD
    have hw : α * (F1 - D1) + β * (F2 - D2) = 0 := by linear_combination hF - hD
    have hcross := cross_zero_of_normal α β (E1 - D1) (E2 - D2) (F1 - D1) (F2 - D2) hn hu hw
    have hK : (1 - d - e - f + d * e + d * f + e * f) *
        ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) = 0 := by
      linear_combination hcross - hid
    have hKz := (mul_eq_zero.1 hK).resolve_right hdet
    linear_combination hKz
  · intro h
    have hKz : 1 - d - e - f + d * e + d * f + e * f = 0 := by linear_combination h
    have hdetDEF : (E1 - D1) * (F2 - D2) - (E2 - D2) * (F1 - D1) = 0 := by
      linear_combination hid + ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) * hKz
    obtain ⟨n1, n2, hn, hu, hw⟩ := exists_normal _ _ _ _ hdetDEF
    refine ⟨n1, n2, n1 * D1 + n2 * D2, hn, rfl, ?_, ?_⟩
    · linear_combination hu
    · linear_combination hw

end Menelaus
