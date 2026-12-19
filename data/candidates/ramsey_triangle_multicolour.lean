import Mathlib

namespace RamseyTriangle

def R : ℕ → ℕ
  | 0 => 2
  | k + 1 => (k + 1) * R k + 2

theorem tri {α : Type} [DecidableEq α] (k : ℕ) : ∀ (C : Finset α), C.card = k →
    ∀ (V : Finset ℕ) (c : ℕ → ℕ → α),
    (∀ i ∈ V, ∀ j ∈ V, i < j → c i j ∈ C) → R k ≤ V.card →
    ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x < y ∧ y < z ∧ c x y = c x z ∧ c x y = c y z := by
  induction k with
  | zero =>
    intro C hC V c hc hV
    exfalso
    have h2 : 2 ≤ V.card := by simpa [R] using hV
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < V.card)
    have hCe : C = ∅ := Finset.card_eq_zero.mp hC
    rcases lt_or_gt_of_ne hab with h | h
    · have := hc a ha b hb h
      rw [hCe] at this
      simp at this
    · have := hc b hb a ha h
      rw [hCe] at this
      simp at this
  | succ k ih =>
    intro C hC V c hc hV
    have hR : R (k + 1) = (k + 1) * R k + 2 := rfl
    have hVne : V.Nonempty := by
      rw [← Finset.card_pos]
      have : 2 ≤ R (k + 1) := by rw [hR]; exact Nat.le_add_left _ _
      omega
    have hvV : V.min' hVne ∈ V := Finset.min'_mem _ _
    set v := V.min' hVne with hvdef
    set W := V.erase v with hWdef
    have hlt : ∀ u ∈ W, v < u := fun u hu =>
      lt_of_le_of_ne (Finset.min'_le V u (Finset.mem_of_mem_erase hu))
        (Ne.symm (Finset.ne_of_mem_erase hu))
    have hWcard : (k + 1) * R k < W.card := by
      rw [hWdef, Finset.card_erase_of_mem hvV]
      rw [hR] at hV
      generalize (k + 1) * R k = m at *
      omega
    have hmaps : ∀ u ∈ W, c v u ∈ C := fun u hu =>
      hc v hvV u (Finset.mem_of_mem_erase hu) (hlt u hu)
    have hcard : C.card * R k < W.card := by rw [hC]; exact hWcard
    obtain ⟨col, hcolC, hfib⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := fun u => c v u) hmaps hcard
    set X := W.filter (fun u => c v u = col)
    by_cases htri : ∃ a ∈ X, ∃ b ∈ X, a < b ∧ c a b = col
    · obtain ⟨a, ha, b, hb, hab, hcab⟩ := htri
      have hva : c v a = col := (Finset.mem_filter.mp ha).2
      have hvb : c v b = col := (Finset.mem_filter.mp hb).2
      refine ⟨v, hvV, a, Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1,
        b, Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1, hlt a (Finset.mem_filter.mp ha).1,
        hab, ?_, ?_⟩
      · rw [hva, hvb]
      · rw [hva, hcab]
    · push_neg at htri
      have hX : ∀ i ∈ X, ∀ j ∈ X, i < j → c i j ∈ C.erase col := by
        intro i hi j hj hij
        exact Finset.mem_erase.mpr ⟨htri i hi j hj hij,
          hc i (Finset.mem_of_mem_erase (Finset.mem_filter.mp hi).1) j
            (Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).1) hij⟩
      have hCe : (C.erase col).card = k := by
        rw [Finset.card_erase_of_mem hcolC, hC]
        omega
      obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, h1, h2⟩ :=
        ih (C.erase col) hCe X c hX hfib.le
      exact ⟨x, Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1,
        y, Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1,
        z, Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1, hxy, hyz, h1, h2⟩

/-- Finite multicolour Ramsey for triangles: any `k`-colouring of the pairs of
`{0, …, R k − 1}` has a monochromatic triangle `x < y < z`. -/
theorem ramsey_triangle_multicolour (k : ℕ) : ∃ N : ℕ, ∀ c : ℕ → ℕ → Fin k,
    ∃ x y z : ℕ, x < N ∧ y < N ∧ z < N ∧ x < y ∧ y < z ∧
      c x y = c x z ∧ c x y = c y z := by
  refine ⟨R k, fun c => ?_⟩
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, h1, h2⟩ :=
    tri k Finset.univ (by simp) (Finset.range (R k)) c
      (fun _ _ _ _ _ => Finset.mem_univ _) (by simp)
  exact ⟨x, y, z, Finset.mem_range.mp hx, Finset.mem_range.mp hy, Finset.mem_range.mp hz,
    hxy, hyz, h1, h2⟩

end RamseyTriangle
