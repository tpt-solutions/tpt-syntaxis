import Mathlib

-- C11: There are infinitely many primes congruent to 3 mod 4. Euclid-style proof: 4·n! − 1 ≡ 3
-- (mod 4) has a prime factor ≡ 3 (mod 4), and that prime exceeds n.
-- Mathlib has `infinite_setOf_prime_modEq_one` (p ≡ 1 mod k) but nothing for residue 3 mod 4
-- (exact? finds no proof for `primes_mod_four_infinite`).

/-- A natural number ≡ 3 (mod 4) has a prime factor ≡ 3 (mod 4). -/
theorem exists_prime_mod_four_eq_three (m : ℕ) (hm : m % 4 = 3) :
    ∃ p, p.Prime ∧ p ∣ m ∧ p % 4 = 3 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm1 : m ≠ 1 := by
      rintro rfl
      norm_num at hm
    have hmin : (Nat.minFac m).Prime := Nat.minFac_prime hm1
    have hdvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
    by_cases h3 : Nat.minFac m % 4 = 3
    · exact ⟨Nat.minFac m, hmin, hdvd, h3⟩
    · -- the smallest prime factor is odd (m is odd), and not 3 mod 4, so it is 1 mod 4
      have hodd : Nat.minFac m % 2 = 1 := by
        rcases hmin.eq_two_or_odd with h2 | h2
        · exfalso
          rw [h2] at hdvd
          have : 2 ∣ m := hdvd
          omega
        · exact h2
      have hp1 : Nat.minFac m % 4 = 1 := by omega
      obtain ⟨q, hq⟩ := hdvd
      have hq4 : q % 4 = 3 := by
        have h := hm
        rw [hq, Nat.mul_mod, hp1] at h
        simpa using h
      have hpos : 0 < m := by omega
      have hqlt : q < m := by
        have hp2 : 1 < Nat.minFac m := hmin.one_lt
        rw [hq]
        have : 0 < q := by
          rcases Nat.eq_zero_or_pos q with h0 | h0
          · rw [h0] at hq
            omega
          · exact h0
        nlinarith
      obtain ⟨r, hr, hrq, hr4⟩ := ih q hqlt hq4
      exact ⟨r, hr, hrq.trans (Dvd.intro_left _ hq.symm), hr4⟩

/-- There are infinitely many primes congruent to 3 mod 4. -/
theorem primes_mod_four_infinite : Set.Infinite {p : ℕ | p.Prime ∧ p % 4 = 3} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  have hfac : 0 < n.factorial := Nat.factorial_pos n
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 4 * n.factorial := ⟨4 * n.factorial - 1, by omega⟩
  have hm4 : m % 4 = 3 := by omega
  obtain ⟨p, hp, hpm, hp4⟩ := exists_prime_mod_four_eq_three m hm4
  refine ⟨p, ⟨hp, hp4⟩, ?_⟩
  by_contra hle
  push_neg at hle
  have hpf : p ∣ n.factorial := Nat.dvd_factorial hp.pos hle
  have h1 : p ∣ m + 1 := by
    rw [hm]
    exact Dvd.dvd.mul_left (Dvd.dvd.trans hpf (dvd_refl _)) 4
  have h2 : p ∣ 1 := (Nat.dvd_add_right hpm).1 h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)
