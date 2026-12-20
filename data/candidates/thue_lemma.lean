import Mathlib

open Finset

namespace ThueLemma

theorem thue (a : ℤ) (m t : ℕ) (hm : m < (t + 1) ^ 2) (ht : t < m) :
    ∃ x y : ℤ, x ≠ 0 ∧ |x| ≤ t ∧ |y| ≤ t ∧ (m : ℤ) ∣ a * x - y := by
  have hmpos : 0 < m := by omega
  let f : ℕ × ℕ → ℕ := fun p => (((a * (p.1 : ℤ) - (p.2 : ℤ)) % (m : ℤ))).toNat
  have hcard : (range m).card < ((range (t + 1)) ×ˢ (range (t + 1))).card := by
    simp only [Finset.card_range, Finset.card_product]
    nlinarith
  obtain ⟨p, hp, q, hq, hpq, hfpq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := f) (fun p _ => by
      rw [mem_range]
      have h0 : 0 ≤ (a * (p.1 : ℤ) - (p.2 : ℤ)) % (m : ℤ) := Int.emod_nonneg _ (by omega)
      have h1 : (a * (p.1 : ℤ) - (p.2 : ℤ)) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
      show ((a * (p.1 : ℤ) - (p.2 : ℤ)) % (m : ℤ)).toNat < m
      exact (Int.toNat_lt h0).mpr h1)
  simp only [mem_product, mem_range] at hp hq
  have hmod : (a * (p.1 : ℤ) - (p.2 : ℤ)) % (m : ℤ) = (a * (q.1 : ℤ) - (q.2 : ℤ)) % (m : ℤ) := by
    have h0 : 0 ≤ (a * (p.1 : ℤ) - (p.2 : ℤ)) % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have h0' : 0 ≤ (a * (q.1 : ℤ) - (q.2 : ℤ)) % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have h2 := congrArg (fun n : ℕ => (n : ℤ)) hfpq
    simp only [f] at h2
    rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h0'] at h2
    exact h2
  have hdvd : (m : ℤ) ∣ (a * ((p.1 : ℤ) - (q.1 : ℤ)) - ((p.2 : ℤ) - (q.2 : ℤ))) := by
    have h := Int.ModEq.dvd (hmod.symm : (a * (q.1 : ℤ) - (q.2 : ℤ)) ≡ (a * (p.1 : ℤ) - (p.2 : ℤ)) [ZMOD (m : ℤ)])
    have e : a * ((p.1 : ℤ) - (q.1 : ℤ)) - ((p.2 : ℤ) - (q.2 : ℤ)) =
        (a * (p.1 : ℤ) - (p.2 : ℤ)) - (a * (q.1 : ℤ) - (q.2 : ℤ)) := by ring
    rw [e]
    exact h
  refine ⟨(p.1 : ℤ) - (q.1 : ℤ), (p.2 : ℤ) - (q.2 : ℤ), ?_, ?_, ?_, hdvd⟩
  · intro hx
    have hy : ((p.2 : ℤ) - (q.2 : ℤ)) ≠ 0 := by
      intro hy0
      apply hpq
      have h1 : p.1 = q.1 := by omega
      have h2 : p.2 = q.2 := by omega
      exact Prod.ext h1 h2
    have hdiv : (m : ℤ) ∣ ((p.2 : ℤ) - (q.2 : ℤ)) := by
      have := hdvd
      rw [hx, mul_zero, zero_sub, dvd_neg] at this
      exact this
    have hlt : |((p.2 : ℤ) - (q.2 : ℤ))| < (m : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    exact hy (Int.eq_zero_of_abs_lt_dvd hdiv hlt)
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega

theorem thue_sqrt (a : ℤ) (m : ℕ) (hm : 2 ≤ m) :
    ∃ x y : ℤ, x ≠ 0 ∧ |x| ≤ Nat.sqrt m ∧ |y| ≤ Nat.sqrt m ∧ (m : ℤ) ∣ a * x - y := by
  exact thue a m (Nat.sqrt m) (by rw [sq]; exact Nat.lt_succ_sqrt m) (Nat.sqrt_lt_self (by omega))

end ThueLemma
