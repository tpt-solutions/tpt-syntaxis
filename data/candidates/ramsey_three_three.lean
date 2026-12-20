import Mathlib

open Finset Classical

namespace RamseyThreeThree

theorem ramsey_three_three {V : Type*} [Fintype V] (G : SimpleGraph V) (hV : 6 ≤ Fintype.card V) :
    ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ((G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) ∨ (¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c)) := by
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hPc : ((univ : Finset V).erase v0).card = Fintype.card V - 1 := by
    rw [card_erase_of_mem (mem_univ v0), card_univ]
  set P := (univ : Finset V).erase v0
  have hne : ∀ v ∈ P, v ≠ v0 := fun v hv => (mem_erase.mp hv).1
  have hsplit := filter_card_add_filter_neg_card_eq_card (s := P) (fun v => G.Adj v0 v)
  by_cases hN : 3 ≤ (P.filter (fun v => G.Adj v0 v)).card
  · obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
      two_lt_card.mp (show 2 < (P.filter (fun v => G.Adj v0 v)).card by omega)
    have ax : G.Adj v0 x := (mem_filter.mp hx).2
    have ay : G.Adj v0 y := (mem_filter.mp hy).2
    have az : G.Adj v0 z := (mem_filter.mp hz).2
    have x0 : v0 ≠ x := (hne x (mem_filter.mp hx).1).symm
    have y0 : v0 ≠ y := (hne y (mem_filter.mp hy).1).symm
    have z0 : v0 ≠ z := (hne z (mem_filter.mp hz).1).symm
    by_cases hxy' : G.Adj x y
    · exact ⟨v0, x, y, x0, hxy, y0, Or.inl ⟨ax, hxy', ay⟩⟩
    by_cases hxz' : G.Adj x z
    · exact ⟨v0, x, z, x0, hxz, z0, Or.inl ⟨ax, hxz', az⟩⟩
    by_cases hyz' : G.Adj y z
    · exact ⟨v0, y, z, y0, hyz, z0, Or.inl ⟨ay, hyz', az⟩⟩
    exact ⟨x, y, z, hxy, hyz, hxz, Or.inr ⟨hxy', hyz', hxz'⟩⟩
  · have hM : 3 ≤ (P.filter (fun v => ¬ G.Adj v0 v)).card := by omega
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
      two_lt_card.mp (show 2 < (P.filter (fun v => ¬ G.Adj v0 v)).card by omega)
    have nx : ¬ G.Adj v0 x := (mem_filter.mp hx).2
    have ny : ¬ G.Adj v0 y := (mem_filter.mp hy).2
    have nz : ¬ G.Adj v0 z := (mem_filter.mp hz).2
    have x0 : v0 ≠ x := (hne x (mem_filter.mp hx).1).symm
    have y0 : v0 ≠ y := (hne y (mem_filter.mp hy).1).symm
    have z0 : v0 ≠ z := (hne z (mem_filter.mp hz).1).symm
    by_cases hxy' : ¬ G.Adj x y
    · exact ⟨v0, x, y, x0, hxy, y0, Or.inr ⟨nx, hxy', ny⟩⟩
    by_cases hxz' : ¬ G.Adj x z
    · exact ⟨v0, x, z, x0, hxz, z0, Or.inr ⟨nx, hxz', nz⟩⟩
    by_cases hyz' : ¬ G.Adj y z
    · exact ⟨v0, y, z, y0, hyz, z0, Or.inr ⟨ny, hyz', nz⟩⟩
    exact ⟨x, y, z, hxy, hyz, hxz, Or.inl ⟨not_not.mp hxy', not_not.mp hyz', not_not.mp hxz'⟩⟩

end RamseyThreeThree
