import Mathlib

namespace MuirheadTwo

theorem muirhead_two (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (a1 a2 b1 b2 : ℕ)
    (ha : a2 ≤ a1) (hb : b2 ≤ b1) (hsum : a1 + a2 = b1 + b2) (hmax : b1 ≤ a1) :
    x ^ b1 * y ^ b2 + x ^ b2 * y ^ b1 ≤ x ^ a1 * y ^ a2 + x ^ a2 * y ^ a1 := by
  obtain ⟨k, rfl⟩ : ∃ k, b2 = a2 + k := ⟨b2 - a2, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, a1 = a2 + d := ⟨a1 - a2, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, b1 = a2 + k + e := ⟨b1 - (a2 + k), by omega⟩
  obtain rfl : d = e + 2 * k := by omega
  have key : x ^ (a2 + (e + 2 * k)) * y ^ a2 + x ^ a2 * y ^ (a2 + (e + 2 * k)) -
      (x ^ (a2 + k + e) * y ^ (a2 + k) + x ^ (a2 + k) * y ^ (a2 + k + e)) =
      (x * y) ^ a2 * ((x ^ (e + k) - y ^ (e + k)) * (x ^ k - y ^ k)) := by
    ring
  have hnn : 0 ≤ (x ^ (e + k) - y ^ (e + k)) * (x ^ k - y ^ k) := by
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [pow_le_pow_left hx h (e + k)])
        (by linarith [pow_le_pow_left hx h k])
    · exact mul_nonneg (by linarith [pow_le_pow_left hy h (e + k)])
        (by linarith [pow_le_pow_left hy h k])
  have hprod : 0 ≤ (x * y) ^ a2 * ((x ^ (e + k) - y ^ (e + k)) * (x ^ k - y ^ k)) :=
    mul_nonneg (pow_nonneg (mul_nonneg hx hy) _) hnn
  linarith

end MuirheadTwo
