import Mathlib

-- C8: Finite two-colour Ramsey theorem for complete graphs on ℕ-indexed vertices.
-- Colours are given on ordered pairs (i < j). Mathlib has no finite Ramsey statement
-- (docs/100.yaml lists Ramsey's theorem as unformalized; the only hits are infinite/combinatorial
-- variants in HalesJewett and Hindman).

/-- Recursive bound: `rf k l` vertices guarantee a red k-clique or a blue l-clique. -/
def rf : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | k + 1, l + 1 => rf k (l + 1) + rf (k + 1) l + 1

theorem rf_succ_succ (k l : ℕ) : rf (k + 1) (l + 1) = rf k (l + 1) + rf (k + 1) l + 1 := by
  simp [rf]

theorem ramsey_aux (n : ℕ) : ∀ k l : ℕ, k + l ≤ n → ∀ (T : Finset ℕ) (c : ℕ → ℕ → Bool),
    rf k l ≤ T.card → ∃ S ⊆ T,
      (S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → c i j = true) ∨
      (S.card = l ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → c i j = false) := by
  classical
  induction n with
  | zero =>
    intro k l hkl T c _
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk
    subst hl
    exact ⟨∅, Finset.empty_subset _, Or.inl ⟨rfl, by simp⟩⟩
  | succ n ih =>
    intro k l hkl T c hT
    cases k with
    | zero => exact ⟨∅, Finset.empty_subset _, Or.inl ⟨rfl, by simp⟩⟩
    | succ k =>
    cases l with
    | zero => exact ⟨∅, Finset.empty_subset _, Or.inr ⟨rfl, by simp⟩⟩
    | succ l =>
    rw [rf_succ_succ] at hT
    have hTpos : 0 < T.card := by omega
    have hne : T.Nonempty := Finset.card_pos.1 hTpos
    obtain ⟨v, hv⟩ : ∃ v, v = T.min' hne := ⟨_, rfl⟩
    have hvT : v ∈ T := hv ▸ Finset.min'_mem T hne
    have hvmin : ∀ x ∈ T, v ≤ x := fun x hx => hv ▸ Finset.min'_le T x hx
    obtain ⟨R, hR⟩ : ∃ R, R = (T.erase v).filter (fun x => c v x = true) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = (T.erase v).filter (fun x => ¬ (c v x = true)) := ⟨_, rfl⟩
    have hsum : R.card + B.card = (T.erase v).card := by
      rw [hR, hB]
      exact Finset.filter_card_add_filter_neg_card_eq_card _
    have hcardE : (T.erase v).card = T.card - 1 := Finset.card_erase_of_mem hvT
    have hRT : ∀ x ∈ R, x ∈ T ∧ x ≠ v ∧ c v x = true := by
      intro x hx
      rw [hR, Finset.mem_filter, Finset.mem_erase] at hx
      exact ⟨hx.1.2, hx.1.1, hx.2⟩
    have hBT : ∀ x ∈ B, x ∈ T ∧ x ≠ v ∧ c v x = false := by
      intro x hx
      rw [hB, Finset.mem_filter, Finset.mem_erase] at hx
      exact ⟨hx.1.2, hx.1.1, by simpa using hx.2⟩
    by_cases hA : rf k (l + 1) ≤ R.card
    · obtain ⟨S, hSR, hS⟩ := ih k (l + 1) (by omega) R c hA
      rcases hS with ⟨hcard, hred⟩ | ⟨hcard, hblue⟩
      · have hvS : v ∉ S := fun h => (hRT v (hSR h)).2.1 rfl
        refine ⟨insert v S, ?_, Or.inl ⟨?_, ?_⟩⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with h | h
          · rw [h]; exact hvT
          · exact (hRT x (hSR h)).1
        · rw [Finset.card_insert_of_not_mem hvS, hcard]
        · intro i hi j hj hij
          rcases Finset.mem_insert.1 hi with hi' | hi' <;>
            rcases Finset.mem_insert.1 hj with hj' | hj'
          · rw [hi', hj'] at hij; exact absurd hij (lt_irrefl _)
          · rw [hi']; exact (hRT j (hSR hj')).2.2
          · have := hvmin i (hRT i (hSR hi')).1
            omega
          · exact hred i hi' j hj' hij
      · exact ⟨S, fun x hx => (hRT x (hSR hx)).1, Or.inr ⟨hcard, hblue⟩⟩
    · have hA' : R.card < rf k (l + 1) := not_le.1 hA
      by_cases hB' : rf (k + 1) l ≤ B.card
      · obtain ⟨S, hSB, hS⟩ := ih (k + 1) l (by omega) B c hB'
        rcases hS with ⟨hcard, hred⟩ | ⟨hcard, hblue⟩
        · exact ⟨S, fun x hx => (hBT x (hSB hx)).1, Or.inl ⟨hcard, hred⟩⟩
        · have hvS : v ∉ S := fun h => (hBT v (hSB h)).2.1 rfl
          refine ⟨insert v S, ?_, Or.inr ⟨?_, ?_⟩⟩
          · intro x hx
            rcases Finset.mem_insert.1 hx with h | h
            · rw [h]; exact hvT
            · exact (hBT x (hSB h)).1
          · rw [Finset.card_insert_of_not_mem hvS, hcard]
          · intro i hi j hj hij
            rcases Finset.mem_insert.1 hi with hi' | hi' <;>
              rcases Finset.mem_insert.1 hj with hj' | hj'
            · rw [hi', hj'] at hij; exact absurd hij (lt_irrefl _)
            · rw [hi']; exact (hBT j (hSB hj')).2.2
            · have := hvmin i (hBT i (hSB hi')).1
              omega
            · exact hblue i hi' j hj' hij
      · exfalso
        have hB'' : B.card < rf (k + 1) l := not_le.1 hB'
        omega

/-- Finite Ramsey: for all `k l` there is `N` such that every 2-colouring of the pairs of
`{0, …, N-1}` has a red `k`-clique or a blue `l`-clique. -/
theorem ramsey_finite (k l : ℕ) : ∃ N : ℕ, ∀ c : ℕ → ℕ → Bool,
    ∃ S ⊆ Finset.range N,
      (S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → c i j = true) ∨
      (S.card = l ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → c i j = false) :=
  ⟨rf k l, fun c => ramsey_aux (k + l) k l le_rfl (Finset.range (rf k l)) c
    (le_of_eq (Finset.card_range _).symm)⟩
