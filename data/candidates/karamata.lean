import Mathlib

open Finset

namespace Karamata

noncomputable def L (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  sSup {t | ∃ b, b < a ∧ t = (f a - f b) / (a - b)}

theorem L_bdd {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (a : ℝ) :
    BddAbove {t | ∃ b, b < a ∧ t = (f a - f b) / (a - b)} := by
  refine ⟨(f (a + 1) - f a) / (a + 1 - a), ?_⟩
  rintro t ⟨b, hb, rfl⟩
  have := hf.slope_mono_adjacent (Set.mem_univ b) (Set.mem_univ (a + 1)) hb (by linarith)
  exact this

theorem supp {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (a t : ℝ) :
    f a + L f a * (t - a) ≤ f t := by
  rcases lt_trichotomy a t with h | h | h
  · have hle : L f a ≤ (f t - f a) / (t - a) := by
      apply csSup_le
      · exact ⟨(f a - f (a - 1)) / (a - (a - 1)), a - 1, by linarith, rfl⟩
      · rintro s ⟨b, hb, rfl⟩
        exact hf.slope_mono_adjacent (Set.mem_univ b) (Set.mem_univ t) hb h
    have hpos : 0 < t - a := by linarith
    have := (le_div_iff₀ hpos).mp hle
    nlinarith
  · subst h
    simp
  · have hle : (f a - f t) / (a - t) ≤ L f a :=
      le_csSup (L_bdd hf a) ⟨t, h, rfl⟩
    have hpos : 0 < a - t := by linarith
    have := (div_le_iff₀ hpos).mp hle
    nlinarith

theorem L_mono {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {a a' : ℝ} (h : a ≤ a') :
    L f a ≤ L f a' := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · have h1 : L f a ≤ (f a' - f a) / (a' - a) := by
      apply csSup_le
      · exact ⟨(f a - f (a - 1)) / (a - (a - 1)), a - 1, by linarith, rfl⟩
      · rintro s ⟨b, hb, rfl⟩
        exact hf.slope_mono_adjacent (Set.mem_univ b) (Set.mem_univ a') hb hlt
    have h2 : (f a' - f a) / (a' - a) ≤ L f a' :=
      le_csSup (L_bdd hf a') ⟨a, hlt, rfl⟩
    linarith

theorem abel (c d : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, c i * d i =
      ∑ k ∈ range n, (c k - c (k + 1)) * (∑ i ∈ range (k + 1), d i)
        + c n * (∑ i ∈ range n, d i) - c 0 * (∑ i ∈ range 0, d i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [sum_range_succ]
    ring

theorem karamata {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (n : ℕ) (x y : ℕ → ℝ)
    (hy : ∀ i j, i ≤ j → j < n → y j ≤ y i)
    (hmaj : ∀ k ≤ n, ∑ i ∈ range k, y i ≤ ∑ i ∈ range k, x i)
    (htot : ∑ i ∈ range n, x i = ∑ i ∈ range n, y i) :
    ∑ i ∈ range n, f (y i) ≤ ∑ i ∈ range n, f (x i) := by
  have hsupp : ∑ i ∈ range n, (f (y i) + L f (y i) * (x i - y i)) ≤ ∑ i ∈ range n, f (x i) :=
    sum_le_sum fun i _ => by
      have := supp hf (y i) (x i)
      linarith
  have hDn : ∑ i ∈ range n, (x i - y i) = 0 := by
    rw [sum_sub_distrib, htot, sub_self]
  have hcd : 0 ≤ ∑ i ∈ range n, L f (y i) * (x i - y i) := by
    have key := abel (fun i => L f (y i)) (fun i => x i - y i) n
    simp only at key
    rw [key, hDn, sum_range_zero]
    simp only [mul_zero, sub_zero, add_zero]
    apply sum_nonneg
    intro k hk
    have hk' : k < n := mem_range.mp hk
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk') with h | h
    · apply mul_nonneg
      · have := L_mono hf (hy k (k + 1) (Nat.le_succ k) h)
        linarith
      · have hm := hmaj (k + 1) (by omega)
        rw [sum_sub_distrib]
        linarith
    · have h' : k + 1 = n := h
      rw [h', hDn]
      simp
  rw [sum_add_distrib] at hsupp
  linarith

end Karamata
