import Mathlib

open Set MeasureTheory

namespace HermiteHadamard

theorem hermite_hadamard {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Icc a b) f) (hc : ContinuousOn f (Icc a b)) :
    f ((a + b) / 2) ≤ (∫ x in a..b, f x) / (b - a) ∧
      (∫ x in a..b, f x) / (b - a) ≤ (f a + f b) / 2 := by
  have hint : IntervalIntegrable f volume a b := hc.intervalIntegrable_of_Icc hab.le
  have hmaps : MapsTo (fun x => a + b - x) (Icc a b) (Icc a b) := fun x hx => by
    dsimp only
    constructor <;> linarith [hx.1, hx.2]
  have hc' : ContinuousOn (fun x => f (a + b - x)) (Icc a b) :=
    hc.comp (by fun_prop) hmaps
  have hint' : IntervalIntegrable (fun x => f (a + b - x)) volume a b :=
    hc'.intervalIntegrable_of_Icc hab.le
  have hsymm : ∫ x in a..b, f (a + b - x) = ∫ x in a..b, f x := by
    rw [intervalIntegral.integral_comp_sub_left, show a + b - b = a by ring,
      show a + b - a = b by ring]
  have hba : 0 < b - a := by linarith
  have hpt_right : ∀ x ∈ Icc a b, f x + f (a + b - x) ≤ f a + f b := by
    intro x hx
    set t := (b - x) / (b - a) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.2]) hba.le
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one hba]
      linarith [hx.1]
    have hx_eq : x = t * a + (1 - t) * b := by
      rw [ht]
      field_simp
      ring
    have hy_eq : a + b - x = (1 - t) * a + t * b := by
      rw [hx_eq]; ring
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have h1 := hf.2 ha hb (by linarith : (0 : ℝ) ≤ t) (by linarith : (0 : ℝ) ≤ 1 - t)
      (by ring)
    have h2 := hf.2 ha hb (by linarith : (0 : ℝ) ≤ 1 - t) (by linarith : (0 : ℝ) ≤ t)
      (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [hy_eq, hx_eq]
    nlinarith [h1, h2]
  have hpt_mid : ∀ x ∈ Icc a b, f ((a + b) / 2) ≤ (f x + f (a + b - x)) / 2 := by
    intro x hx
    have hxI : x ∈ Icc a b := hx
    have hyI : a + b - x ∈ Icc a b := hmaps hx
    have h := hf.2 hxI hyI (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at h
    have hm : (1 / 2 : ℝ) * x + (1 / 2) * (a + b - x) = (a + b) / 2 := by ring
    rw [hm] at h
    linarith
  constructor
  · have hI : (b - a) * f ((a + b) / 2) ≤ ∫ x in a..b, f x := by
      have := intervalIntegral.integral_mono_on hab.le
        (intervalIntegrable_const (c := f ((a + b) / 2)))
        (((hint.add hint').div_const 2))
        (fun x hx => hpt_mid x hx)
      rw [intervalIntegral.integral_const, intervalIntegral.integral_div,
        intervalIntegral.integral_add hint hint', hsymm] at this
      simp only [smul_eq_mul] at this
      linarith
    rw [le_div_iff₀ hba]
    linarith
  · have hI : ∫ x in a..b, f x ≤ (b - a) * ((f a + f b) / 2) := by
      have := intervalIntegral.integral_mono_on hab.le
        ((hint.add hint').div_const 2 |> fun h => h) (intervalIntegrable_const (c := (f a + f b) / 2))
        (fun x hx => by
          have := hpt_right x hx
          linarith)
      rw [intervalIntegral.integral_const, intervalIntegral.integral_div,
        intervalIntegral.integral_add hint hint', hsymm] at this
      simp only [smul_eq_mul] at this
      linarith
    rw [div_le_iff₀ hba]
    linarith

end HermiteHadamard
