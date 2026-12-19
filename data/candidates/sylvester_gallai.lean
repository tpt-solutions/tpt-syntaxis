import Mathlib

namespace SG

noncomputable def Dt (P Q R : ℝ × ℝ) : ℝ := (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)

noncomputable def N2 (P Q : ℝ × ℝ) : ℝ := (Q.1 - P.1) ^ 2 + (Q.2 - P.2) ^ 2

noncomputable def sp (a b x : ℝ × ℝ) : ℝ :=
  ((x.1 - a.1) * (b.1 - a.1) + (x.2 - a.2) * (b.2 - a.2)) / N2 a b

noncomputable def mm (a b p : ℝ × ℝ) : ℝ := (a.1 - p.1) * (b.1 - a.1) + (a.2 - p.2) * (b.2 - a.2)

noncomputable def Av (a b p x : ℝ × ℝ) : ℝ := sp a b x + mm a b p / N2 a b

theorem N2_pos {a b : ℝ × ℝ} (hab : a ≠ b) : 0 < N2 a b := by
  unfold N2
  by_contra h
  push_neg at h
  have h1 : (b.1 - a.1) ^ 2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
  have h2 : (b.2 - a.2) ^ 2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
  have e1 : b.1 - a.1 = 0 := (pow_eq_zero_iff two_ne_zero).mp h1
  have e2 : b.2 - a.2 = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
  exact hab (Prod.ext (by linarith) (by linarith))

theorem on_line {a b x : ℝ × ℝ} (hab : a ≠ b) (hx : Dt a b x = 0) :
    x = (a.1 + sp a b x * (b.1 - a.1), a.2 + sp a b x * (b.2 - a.2)) := by
  have hL := (N2_pos hab).ne'
  have key1 : (x.1 - a.1) * N2 a b
      = ((x.1 - a.1) * (b.1 - a.1) + (x.2 - a.2) * (b.2 - a.2)) * (b.1 - a.1) := by
    unfold N2 Dt at *
    linear_combination (-(b.2 - a.2)) * hx
  have key2 : (x.2 - a.2) * N2 a b
      = ((x.1 - a.1) * (b.1 - a.1) + (x.2 - a.2) * (b.2 - a.2)) * (b.2 - a.2) := by
    unfold N2 Dt at *
    linear_combination (b.1 - a.1) * hx
  have h1 : sp a b x * (b.1 - a.1) = x.1 - a.1 := by
    unfold sp
    rw [div_mul_eq_mul_div, div_eq_iff hL]
    linear_combination -key1
  have h2 : sp a b x * (b.2 - a.2) = x.2 - a.2 := by
    unfold sp
    rw [div_mul_eq_mul_div, div_eq_iff hL]
    linear_combination -key2
  apply Prod.ext
  · show x.1 = a.1 + sp a b x * (b.1 - a.1)
    linarith
  · show x.2 = a.2 + sp a b x * (b.2 - a.2)
    linarith

theorem contra_pair (S : Finset (ℝ × ℝ)) (p a b q r : ℝ × ℝ)
    (hmin : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Dt x y z ≠ 0 → y ≠ z →
      Dt p a b ^ 2 / N2 a b ≤ Dt x y z ^ 2 / N2 y z)
    (hpS : p ∈ S) (hqS : q ∈ S) (hrS : r ∈ S) (hab : a ≠ b) (hD : Dt p a b ≠ 0)
    (s1 s2 : ℝ) (hq : q = (a.1 + s1 * (b.1 - a.1), a.2 + s1 * (b.2 - a.2)))
    (hr : r = (a.1 + s2 * (b.1 - a.1), a.2 + s2 * (b.2 - a.2)))
    (hs : s1 ≠ s2) (hc : (s1 - s2) ^ 2 ≤ (s2 + mm a b p / N2 a b) ^ 2) : False := by
  have hL := N2_pos hab
  subst hq hr
  have hpr : p ≠ (a.1 + s2 * (b.1 - a.1), a.2 + s2 * (b.2 - a.2)) := by
    intro h
    apply hD
    rw [h]
    unfold Dt
    ring
  have hX := N2_pos hpr
  have hD2 : 0 < Dt p a b ^ 2 := by positivity
  have e1 : Dt (a.1 + s1 * (b.1 - a.1), a.2 + s1 * (b.2 - a.2)) p
      (a.1 + s2 * (b.1 - a.1), a.2 + s2 * (b.2 - a.2)) = (s1 - s2) * Dt p a b := by
    unfold Dt; ring
  have e2 : N2 p (a.1 + s2 * (b.1 - a.1), a.2 + s2 * (b.2 - a.2)) * N2 a b
      = (mm a b p + s2 * N2 a b) ^ 2 + Dt p a b ^ 2 := by
    unfold N2 mm Dt; ring
  have hcond : (s1 - s2) ^ 2 * N2 a b ^ 2 ≤ (mm a b p + s2 * N2 a b) ^ 2 := by
    have h3 : (mm a b p + s2 * N2 a b) ^ 2 = N2 a b ^ 2 * (s2 + mm a b p / N2 a b) ^ 2 := by
      field_simp
      ring
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (N2 a b))]
  have hkey : (s1 - s2) ^ 2 * N2 a b
      < N2 p (a.1 + s2 * (b.1 - a.1), a.2 + s2 * (b.2 - a.2)) := by
    nlinarith [e2, hcond, hD2, hL]
  have hsne : s1 - s2 ≠ 0 := sub_ne_zero.mpr hs
  have hDq : Dt (a.1 + s1 * (b.1 - a.1), a.2 + s1 * (b.2 - a.2)) p
      (a.1 + s2 * (b.1 - a.1), a.2 + s2 * (b.2 - a.2)) ≠ 0 := by
    rw [e1]
    exact mul_ne_zero hsne hD
  have hm := hmin _ hqS p hpS _ hrS hDq hpr
  rw [e1, div_le_div_iff hL hX] at hm
  nlinarith [mul_lt_mul_of_pos_left hkey hD2]

theorem three_pair (x y z : ℝ) :
    x * (x - 2 * y) ≤ 0 ∨ y * (y - 2 * x) ≤ 0 ∨ x * (x - 2 * z) ≤ 0 ∨
    z * (z - 2 * x) ≤ 0 ∨ y * (y - 2 * z) ≤ 0 ∨ z * (z - 2 * y) ≤ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [mul_pos_iff] at h1 h2 h3 h4 h5 h6
  rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
    rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
    rcases h3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
    rcases h4 with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;>
    rcases h5 with ⟨a5, b5⟩ | ⟨a5, b5⟩ <;>
    rcases h6 with ⟨a6, b6⟩ | ⟨a6, b6⟩ <;>
    linarith

theorem sylvester_gallai (S : Finset (ℝ × ℝ)) (hS : ∃ p ∈ S, ∃ a ∈ S, ∃ b ∈ S, Dt p a b ≠ 0) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∀ c ∈ S, Dt a b c = 0 → c = a ∨ c = b := by
  classical
  obtain ⟨p0, hp0, a0, ha0, b0, hb0, hD0⟩ := hS
  have hTne : ((S ×ˢ S ×ˢ S).filter (fun x : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      x.2.1 ≠ x.2.2 ∧ Dt x.1 x.2.1 x.2.2 ≠ 0)).Nonempty := by
    refine ⟨(p0, a0, b0), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hp0, ha0, hb0⟩, ?_, hD0⟩
    intro h
    apply hD0
    rw [h]
    unfold Dt
    ring
  obtain ⟨⟨p, a, b⟩, hmemT, hmin⟩ := Finset.exists_min_image _
    (fun x : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => Dt x.1 x.2.1 x.2.2 ^ 2 / N2 x.2.1 x.2.2) hTne
  simp only [Finset.mem_filter, Finset.mem_product] at hmemT
  obtain ⟨⟨hpS, haS, hbS⟩, hab, hD⟩ := hmemT
  have hmin' : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Dt x y z ≠ 0 → y ≠ z →
      Dt p a b ^ 2 / N2 a b ≤ Dt x y z ^ 2 / N2 y z := by
    intro x hx y hy z hz hxyz hyz
    exact hmin (x, y, z) (by
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hy, hz⟩, hyz, hxyz⟩)
  refine ⟨a, haS, b, hbS, hab, ?_⟩
  intro c hcS hDc
  by_contra hne
  obtain ⟨hca, hcb⟩ : c ≠ a ∧ c ≠ b := by
    constructor
    · intro h; exact hne (Or.inl h)
    · intro h; exact hne (Or.inr h)
  have hAinj : ∀ x y : ℝ × ℝ, Dt a b x = 0 → Dt a b y = 0 →
      Av a b p x = Av a b p y → x = y := by
    intro x y hx hy hxy
    have hs : sp a b x = sp a b y := by
      unfold Av at hxy
      linarith
    calc x = (a.1 + sp a b x * (b.1 - a.1), a.2 + sp a b x * (b.2 - a.2)) := on_line hab hx
      _ = (a.1 + sp a b y * (b.1 - a.1), a.2 + sp a b y * (b.2 - a.2)) := by rw [hs]
      _ = y := (on_line hab hy).symm
  have hAa : Dt a b a = 0 := by unfold Dt; ring
  have hAb : Dt a b b = 0 := by unfold Dt; ring
  have hAc : Dt a b c = 0 := hDc
  have d1 : Av a b p a ≠ Av a b p b := fun h => hab (hAinj a b hAa hAb h)
  have d2 : Av a b p b ≠ Av a b p c := fun h => hcb (hAinj c b hAc hAb h.symm)
  have d3 : Av a b p a ≠ Av a b p c := fun h => hca (hAinj c a hAc hAa h.symm)
  have pair : ∀ x y : ℝ × ℝ, x ∈ S → y ∈ S → Dt a b x = 0 → Dt a b y = 0 →
      Av a b p x ≠ Av a b p y → Av a b p x * (Av a b p x - 2 * Av a b p y) ≤ 0 → False := by
    intro x y hxS hyS hx hy hne' hle
    apply contra_pair S p a b x y hmin' hpS hxS hyS hab hD (sp a b x) (sp a b y)
      (on_line hab hx) (on_line hab hy)
      (fun h => hne' (by unfold Av; rw [h]))
    unfold Av at hle
    nlinarith [hle]
  rcases three_pair (Av a b p a) (Av a b p b) (Av a b p c) with h | h | h | h | h | h
  · exact pair a b haS hbS hAa hAb d1 h
  · exact pair b a hbS haS hAb hAa (Ne.symm d1) h
  · exact pair a c haS hcS hAa hAc d3 h
  · exact pair c a hcS haS hAc hAa (Ne.symm d3) h
  · exact pair b c hbS hcS hAb hAc d2 h
  · exact pair c b hcS hbS hAc hAb (Ne.symm d2) h

end SG
