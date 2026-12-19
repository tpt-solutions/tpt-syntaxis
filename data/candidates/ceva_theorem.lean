import Mathlib

namespace Ceva

theorem ceva (a1 a2 b1 b2 c1 c2 d e f D1 D2 E1 E2 F1 F2 : ℝ)
    (hdet : (a1 - c1) * (b2 - c2) - (a2 - c2) * (b1 - c1) ≠ 0)
    (hd0 : 0 < d) (he0 : 0 < e) (he1 : e < 1)
    (hD1 : D1 = (1 - d) * b1 + d * c1) (hD2 : D2 = (1 - d) * b2 + d * c2)
    (hE1 : E1 = (1 - e) * c1 + e * a1) (hE2 : E2 = (1 - e) * c2 + e * a2)
    (hF1 : F1 = (1 - f) * a1 + f * b1) (hF2 : F2 = (1 - f) * a2 + f * b2) :
    (∃ p1 p2 s t u : ℝ,
        p1 = a1 + s * (D1 - a1) ∧ p2 = a2 + s * (D2 - a2) ∧
        p1 = b1 + t * (E1 - b1) ∧ p2 = b2 + t * (E2 - b2) ∧
        p1 = c1 + u * (F1 - c1) ∧ p2 = c2 + u * (F2 - c2)) ↔
      d * e * f = (1 - d) * (1 - e) * (1 - f) := by
  subst hD1 hD2 hE1 hE2 hF1 hF2
  constructor
  · rintro ⟨p1, p2, s, t, u, h1, h2, h3, h4, h5, h6⟩
    have e1 : (1 - s - t * e) * (a1 - c1) + (s * (1 - d) - (1 - t)) * (b1 - c1) = 0 := by
      linear_combination h3 - h1
    have e2 : (1 - s - t * e) * (a2 - c2) + (s * (1 - d) - (1 - t)) * (b2 - c2) = 0 := by
      linear_combination h4 - h2
    have hα : 1 - s - t * e = 0 := by
      have h : (1 - s - t * e) * ((a1 - c1) * (b2 - c2) - (a2 - c2) * (b1 - c1)) = 0 := by
        linear_combination (b2 - c2) * e1 - (b1 - c1) * e2
      exact (mul_eq_zero.1 h).resolve_right hdet
    have hβ : s * (1 - d) - (1 - t) = 0 := by
      have h : (s * (1 - d) - (1 - t)) * ((a1 - c1) * (b2 - c2) - (a2 - c2) * (b1 - c1)) = 0 := by
        linear_combination (a1 - c1) * e2 - (a2 - c2) * e1
      exact (mul_eq_zero.1 h).resolve_right hdet
    have hγ : s * d - t * (1 - e) = 0 := by
      linear_combination (-1) * hα + (-1) * hβ
    have f1 : (t * e - u * (1 - f)) * (a1 - c1) + ((1 - t) - u * f) * (b1 - c1) = 0 := by
      linear_combination h5 - h3
    have f2 : (t * e - u * (1 - f)) * (a2 - c2) + ((1 - t) - u * f) * (b2 - c2) = 0 := by
      linear_combination h6 - h4
    have hα' : t * e - u * (1 - f) = 0 := by
      have h : (t * e - u * (1 - f)) * ((a1 - c1) * (b2 - c2) - (a2 - c2) * (b1 - c1)) = 0 := by
        linear_combination (b2 - c2) * f1 - (b1 - c1) * f2
      exact (mul_eq_zero.1 h).resolve_right hdet
    have hβ' : (1 - t) - u * f = 0 := by
      have h : ((1 - t) - u * f) * ((a1 - c1) * (b2 - c2) - (a2 - c2) * (b1 - c1)) = 0 := by
        linear_combination (a1 - c1) * f2 - (a2 - c2) * f1
      exact (mul_eq_zero.1 h).resolve_right hdet
    have hγ' : t * (1 - e) - (1 - u) = 0 := by
      linear_combination (-1) * hα' + (-1) * hβ'
    have k1 : d - t * (1 - e + d * e) = 0 := by
      linear_combination d * hα + hγ
    have k2 : 1 - f - t * (1 - f + f * e) = 0 := by
      linear_combination hβ' + f * hγ'
    have key : d * (1 - f + f * e) - (1 - f) * (1 - e + d * e) = 0 := by
      linear_combination (1 - f + f * e) * k1 - (1 - e + d * e) * k2
    linear_combination key
  · intro hC
    have hKpos : 0 < 1 - e + d * e := by nlinarith [mul_pos hd0 he0]
    have hK : (1 - e + d * e) ≠ 0 := hKpos.ne'
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (1 - e + d * e) = 1 - e :=
      ⟨(1 - e) / (1 - e + d * e), div_mul_cancel₀ _ hK⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (1 - e + d * e) = d :=
      ⟨d / (1 - e + d * e), div_mul_cancel₀ _ hK⟩
    have hA : 1 - s - t * e = 0 := by
      have h : (1 - e + d * e) * (1 - s - t * e) = 0 := by
        linear_combination (-1) * hs + (-e) * ht
      exact (mul_eq_zero.1 h).resolve_left hK
    have hB : s * (1 - d) - (1 - t) = 0 := by
      have h : (1 - e + d * e) * (s * (1 - d) - (1 - t)) = 0 := by
        linear_combination (1 - d) * hs + ht
      exact (mul_eq_zero.1 h).resolve_left hK
    have hC0 : s * d - t * (1 - e) = 0 := by
      have h : (1 - e + d * e) * (s * d - t * (1 - e)) = 0 := by
        linear_combination d * hs - (1 - e) * ht
      exact (mul_eq_zero.1 h).resolve_left hK
    have hA2 : t * e - (1 - t * (1 - e)) * (1 - f) = 0 := by
      have h : (1 - e + d * e) * (t * e - (1 - t * (1 - e)) * (1 - f)) = 0 := by
        linear_combination (e + (1 - f) * (1 - e)) * ht + hC
      exact (mul_eq_zero.1 h).resolve_left hK
    have hB2 : (1 - t) - (1 - t * (1 - e)) * f = 0 := by
      have h : (1 - e + d * e) * ((1 - t) - (1 - t * (1 - e)) * f) = 0 := by
        linear_combination (-1 + f * (1 - e)) * ht - hC
      exact (mul_eq_zero.1 h).resolve_left hK
    refine ⟨(1 - s) * a1 + s * (1 - d) * b1 + s * d * c1,
      (1 - s) * a2 + s * (1 - d) * b2 + s * d * c2, s, t, 1 - t * (1 - e), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · linear_combination a1 * hA + b1 * hB + c1 * hC0
    · linear_combination a2 * hA + b2 * hB + c2 * hC0
    · linear_combination a1 * hA + b1 * hB + c1 * hC0 + a1 * hA2 + b1 * hB2
    · linear_combination a2 * hA + b2 * hB + c2 * hC0 + a2 * hA2 + b2 * hB2

end Ceva
