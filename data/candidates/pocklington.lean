import Mathlib

open Finset

namespace Pocklington

theorem prime_factor_mod (n q a : ℕ) (hq : q.Prime) (hn : 1 < n) (hdiv : q ∣ n - 1)
    (ha : (a : ZMod n) ^ (n - 1) = 1)
    (hb : ∀ p : ℕ, p.Prime → p ∣ n → (a : ZMod p) ^ ((n - 1) / q) ≠ 1)
    (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) : q ∣ p - 1 := by
  haveI := Fact.mk hp
  let φ : ZMod n →+* ZMod p := ZMod.castHom hpn (ZMod p)
  have hx : (a : ZMod p) ^ (n - 1) = 1 := by
    have h := congrArg φ ha
    rw [map_pow, map_natCast, map_one] at h
    exact h
  have hx0 : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hx
    exact zero_ne_one hx
  have hord1 : orderOf (a : ZMod p) ∣ n - 1 := orderOf_dvd_of_pow_eq_one hx
  have hord2 : orderOf (a : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  have hqord : q ∣ orderOf (a : ZMod p) := by
    by_contra hnq
    have hcop : Nat.Coprime (orderOf (a : ZMod p)) q :=
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnq))
    have hdvd : orderOf (a : ZMod p) ∣ q * ((n - 1) / q) := by
      rw [Nat.mul_div_cancel' hdiv]
      exact hord1
    have hR : orderOf (a : ZMod p) ∣ (n - 1) / q :=
      hcop.dvd_of_dvd_mul_left hdvd
    exact hb p hp hpn (orderOf_dvd_iff_pow_eq_one.mp hR)
  exact hqord.trans hord2

theorem pocklington_prime (n q a : ℕ) (hq : q.Prime) (hn : 1 < n) (hdiv : q ∣ n - 1)
    (hqsq : n < q * q)
    (ha : (a : ZMod n) ^ (n - 1) = 1)
    (hb : ∀ p : ℕ, p.Prime → p ∣ n → (a : ZMod p) ^ ((n - 1) / q) ≠ 1) :
    n.Prime := by
  have hge : ∀ p : ℕ, p.Prime → p ∣ n → q + 1 ≤ p := by
    intro p hp hpn
    have h1 := prime_factor_mod n q a hq hn hdiv ha hb p hp hpn
    have h2 := hp.two_le
    have h3 : q ≤ p - 1 := Nat.le_of_dvd (by omega) h1
    omega
  have hn1 : n ≠ 1 := by omega
  by_contra hnp
  have hp := Nat.minFac_prime hn1
  set p := n.minFac
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hm1 : m ≠ 1 := by
    intro h
    rw [h, mul_one] at hm
    exact hnp (hm ▸ hp)
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm
    omega
  have hm2 : 2 ≤ m := by omega
  have hq' := Nat.minFac_prime hm1
  set p' := m.minFac
  have hp'dvd : p' ∣ n := by
    rw [hm]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd m) p
  have hpp' : p ≤ p' := Nat.minFac_le_of_dvd hq'.two_le hp'dvd
  have hp'm : p' ≤ m := Nat.le_of_dvd (by omega) (Nat.minFac_dvd m)
  have hpq : q + 1 ≤ p := hge p hp (Nat.minFac_dvd n)
  have h1 : p * p ≤ p * m := Nat.mul_le_mul_left p (hpp'.trans hp'm)
  nlinarith

end Pocklington
