import Mathlib

open Finset

namespace PickBoundary

/-- Lattice points of the closed segment from `(0,0)` to `(p,q)` in the first quadrant. -/
def segPts (p q : ℕ) : Finset (ℕ × ℕ) :=
  ((range (p + 1)) ×ˢ (range (q + 1))).filter (fun z => z.1 * q = z.2 * p)

theorem segPts_eq_image (p q g p' q' : ℕ) (hg : 0 < g) (hp : p = g * p') (hq : q = g * q')
    (hcop : Nat.gcd p' q' = 1) :
    segPts p q = (range (g + 1)).image (fun s => (p' * s, q' * s)) := by
  subst hp hq
  ext ⟨x, y⟩
  simp only [segPts, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy⟩
    have h1 : x * q' = y * p' := by
      apply Nat.eq_of_mul_eq_mul_left hg
      linarith [hxy]
    rcases Nat.eq_zero_or_pos p' with hp0 | hp0
    · subst hp0
      have hq1 : q' = 1 := by simpa using hcop
      subst hq1
      have hx0 : x = 0 := by simpa using h1
      refine ⟨y, ?_, ?_⟩
      · omega
      · simp [hx0]
    · have hdvd : p' ∣ x := by
        apply Nat.Coprime.dvd_of_dvd_mul_right hcop
        exact ⟨y, by linarith [h1]⟩
      obtain ⟨s, rfl⟩ := hdvd
      have hys : y = q' * s := by
        apply Nat.eq_of_mul_eq_mul_left hp0
        linarith [h1]
      refine ⟨s, ?_, by simp, by simp [hys]⟩
      have hs : p' * s < p' * (g + 1) := by
        nlinarith
      have := (Nat.mul_lt_mul_left hp0).mp hs
      omega
  · rintro ⟨s, hs, rfl, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : s ≤ g := by omega
      have : p' * s ≤ p' * g := Nat.mul_le_mul_left p' this
      nlinarith
    · have : s ≤ g := by omega
      have : q' * s ≤ q' * g := Nat.mul_le_mul_left q' this
      nlinarith
    · ring

theorem segPts_card (p q : ℕ) : (segPts p q).card = Nat.gcd p q + 1 := by
  rcases Nat.eq_zero_or_pos (Nat.gcd p q) with hg0 | hgpos
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp hg0
    decide
  · obtain ⟨g, hgdef⟩ : ∃ g, Nat.gcd p q = g := ⟨_, rfl⟩
    rw [hgdef] at hgpos ⊢
    obtain ⟨p', hp⟩ := Nat.gcd_dvd_left p q
    obtain ⟨q', hq⟩ := Nat.gcd_dvd_right p q
    rw [hgdef] at hp hq
    have hcop : Nat.gcd p' q' = 1 := by
      have h := Nat.gcd_mul_left g p' q'
      rw [← hp, ← hq, hgdef] at h
      have h2 : g * Nat.gcd p' q' = g * 1 := by rw [mul_one, ← h]
      exact Nat.eq_of_mul_eq_mul_left hgpos h2
    rw [segPts_eq_image p q g p' q' hgpos hp hq hcop, card_image_of_injOn, card_range]
    intro s _ t _ hst
    simp only [Prod.mk.injEq] at hst
    rcases Nat.eq_zero_or_pos p' with hp0 | hp0
    · subst hp0
      have hq1 : q' = 1 := by simpa using hcop
      subst hq1
      simpa using hst.2
    · exact Nat.eq_of_mul_eq_mul_left hp0 hst.1

end PickBoundary
