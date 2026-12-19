import Mathlib

open Finset

namespace RamseyMulti

lemma small_case {k : ℕ} (ms : Fin k → ℕ) (i : Fin k) (hi : ms i ≤ 1) (V : Finset ℕ)
    (c : ℕ → ℕ → Fin k) (hV : 1 ≤ V.card) :
    ∃ S ⊆ V, S.card = ms i ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → c x y = i := by
  obtain ⟨S, hSV, hSc⟩ := exists_subset_card_eq (show ms i ≤ V.card by omega)
  refine ⟨S, hSV, hSc, fun x hx y hy hxy => ?_⟩
  have h1 : S.card ≤ 1 := by omega
  exact absurd (Finset.card_le_one.1 h1 x hx y hy) (ne_of_lt hxy)

lemma sum_update_dec {k : ℕ} (ms : Fin k → ℕ) (j : Fin k) (h : 1 ≤ ms j) :
    ∑ i, Function.update ms j (ms j - 1) i + 1 = ∑ i, ms i := by
  have e1 := Finset.add_sum_erase univ ms (mem_univ j)
  have e2 := Finset.add_sum_erase univ (Function.update ms j (ms j - 1)) (mem_univ j)
  have hrest : ∑ i ∈ univ.erase j, Function.update ms j (ms j - 1) i
      = ∑ i ∈ univ.erase j, ms i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_noteq (Finset.ne_of_mem_erase hi)]
  rw [Function.update_same] at e2
  rw [hrest] at e2
  omega

theorem ramsey_multi (k : ℕ) (hk : 0 < k) : ∀ s : ℕ, ∀ ms : Fin k → ℕ, ∑ i, ms i ≤ s →
    ∃ N : ℕ, ∀ (V : Finset ℕ) (c : ℕ → ℕ → Fin k), N ≤ V.card →
      ∃ i : Fin k, ∃ S ⊆ V, S.card = ms i ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → c x y = i := by
  intro s
  induction s with
  | zero =>
    intro ms hms
    have hi : ∃ i, ms i ≤ 1 := by
      refine ⟨⟨0, hk⟩, ?_⟩
      have := Finset.single_le_sum (f := ms) (fun _ _ => Nat.zero_le _) (mem_univ ⟨0, hk⟩)
      omega
    obtain ⟨i, hi⟩ := hi
    refine ⟨1, fun V c hV => ⟨i, small_case ms i hi V c hV⟩⟩
  | succ s ih =>
    intro ms hms
    by_cases hsm : ∃ i, ms i ≤ 1
    · obtain ⟨i, hi⟩ := hsm
      exact ⟨1, fun V c hV => ⟨i, small_case ms i hi V c hV⟩⟩
    · push_neg at hsm
      have hsub : ∀ j : Fin k, ∃ N : ℕ, ∀ (V : Finset ℕ) (c : ℕ → ℕ → Fin k), N ≤ V.card →
          ∃ i : Fin k, ∃ S ⊆ V, S.card = Function.update ms j (ms j - 1) i ∧
            ∀ x ∈ S, ∀ y ∈ S, x < y → c x y = i := by
        intro j
        apply ih
        have := sum_update_dec ms j (by have := hsm j; omega)
        omega
      choose N hN using hsub
      set M := ∑ j, N j
      refine ⟨k * M + 2, fun V c hV => ?_⟩
      have hne : V.Nonempty := by
        rw [← Finset.card_pos]; omega
      set v := V.min' hne
      have hvV : v ∈ V := min'_mem _ _
      set W := V.erase v
      have hWcard : W.card = V.card - 1 := card_erase_of_mem hvV
      have hmaps : ∀ u ∈ W, (fun u => c v u) u ∈ (univ : Finset (Fin k)) :=
        fun u _ => mem_univ _
      have hcard : (univ : Finset (Fin k)).card * M < W.card := by
        rw [Finset.card_univ, Fintype.card_fin, hWcard]
        omega
      obtain ⟨col, -, hfib⟩ :=
        Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
      set X := W.filter (fun u => c v u = col) with hXdef
      have hXN : N col ≤ X.card := by
        have : N col ≤ M := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_univ col)
        omega
      obtain ⟨i, S, hSX, hSc, hmono⟩ := hN col X c hXN
      have hXV : X ⊆ V := fun u hu => Finset.mem_of_mem_erase (Finset.mem_filter.1 hu).1
      have hvX : ∀ u ∈ X, v < u := fun u hu =>
        lt_of_le_of_ne (Finset.min'_le V u (Finset.mem_of_mem_erase (Finset.mem_filter.1 hu).1))
          (Ne.symm (Finset.ne_of_mem_erase (Finset.mem_filter.1 hu).1))
      by_cases hic : i = col
      · subst hic
        have hvS : v ∉ S := fun h => by
          have := hSX h
          exact (Finset.mem_erase.1 (Finset.mem_filter.1 this).1).1 rfl
        refine ⟨i, insert v S, insert_subset hvV (hSX.trans hXV), ?_, ?_⟩
        · rw [card_insert_of_not_mem hvS, hSc, Function.update_same]
          have : 1 ≤ ms i := by have := hsm i; omega
          omega
        · intro x hx y hy hxy
          rw [mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd hxy (lt_irrefl _)
          · exact (Finset.mem_filter.1 (hSX hy)).2
          · exact absurd hxy (not_lt.2 (le_of_lt (hvX x (hSX hx))))
          · exact hmono x hx y hy hxy
      · refine ⟨i, S, hSX.trans hXV, ?_, hmono⟩
        rw [hSc, Function.update_noteq hic]


theorem ramsey_clique (k m : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ (V : Finset ℕ) (c : ℕ → ℕ → Fin k), N ≤ V.card →
      ∃ i : Fin k, ∃ S ⊆ V, S.card = m ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → c x y = i := by
  obtain ⟨N, hN⟩ := ramsey_multi k hk (∑ _i : Fin k, m) (fun _ => m) le_rfl
  exact ⟨N, hN⟩

end RamseyMulti
