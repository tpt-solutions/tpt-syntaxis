import Mathlib

open Finset

namespace CaroWei

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Caro–Wei bound, relative form: for every finite set W of vertices there is an independent
subset S ⊆ W with Σ_{u∈W} 1/(d_W(u)+1) ≤ |S|, where d_W(u) = number of neighbours of u in W. -/
theorem caro_wei_aux : ∀ k : ℕ, ∀ W : Finset V, W.card ≤ k →
    ∃ S ⊆ W, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b) ∧
      ∑ u ∈ W, (1 : ℚ) / ((W.filter (G.Adj u)).card + 1) ≤ S.card := by
  intro k
  induction k with
  | zero =>
    intro W hW
    have : W = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    exact ⟨∅, subset_refl _, by simp, by simp⟩
  | succ k ih =>
    intro W hW
    by_cases hWe : W = ∅
    · subst hWe
      exact ⟨∅, subset_refl _, by simp, by simp⟩
    have hne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWe
    -- a vertex v of minimum degree inside W
    obtain ⟨v, hvW, hvmin⟩ := Finset.exists_min_image W (fun u => (W.filter (G.Adj u)).card) hne
    set N := W.filter (G.Adj v) with hN
    have hvN : v ∉ N := by
      intro h
      rw [hN, mem_filter] at h
      exact G.loopless v h.2
    have hsub : insert v N ⊆ W := insert_subset hvW (filter_subset _ _)
    have hcardIns : (insert v N).card = N.card + 1 := card_insert_of_not_mem hvN
    set W' := W \ insert v N with hW'
    have hW'card : W'.card ≤ k := by
      have h1 : W'.card + (insert v N).card = W.card := card_sdiff_add_card_eq_card hsub
      omega
    obtain ⟨S', hS'W', hS'ind, hS'sum⟩ := ih W' hW'card
    -- removing vertices can only lower degrees, so 1/(d+1) can only rise
    have hdeg_le : ∀ u, (W'.filter (G.Adj u)).card ≤ (W.filter (G.Adj u)).card :=
      fun u => card_le_card (filter_subset_filter _ (sdiff_subset))
    -- the part of the sum over insert v N is at most 1
    have hbound : ∀ u ∈ insert v N,
        (1 : ℚ) / ((W.filter (G.Adj u)).card + 1) ≤ 1 / (N.card + 1 : ℚ) := by
      intro u hu
      have hnat : N.card ≤ (W.filter (G.Adj u)).card := by
        rcases mem_insert.mp hu with h | hu'
        · rw [h]
        · exact hvmin u (mem_filter.mp hu').1
      have hq : (N.card : ℚ) ≤ ((W.filter (G.Adj u)).card : ℚ) := by exact_mod_cast hnat
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hpart1 : ∑ u ∈ insert v N, (1 : ℚ) / ((W.filter (G.Adj u)).card + 1) ≤ 1 := by
      calc ∑ u ∈ insert v N, (1 : ℚ) / ((W.filter (G.Adj u)).card + 1)
          ≤ ∑ _u ∈ insert v N, (1 : ℚ) / (N.card + 1) := sum_le_sum hbound
        _ = 1 := by
          rw [sum_const, hcardIns, nsmul_eq_mul]
          push_cast
          field_simp
    -- inside W' the summands are at least as large
    have hpart2 : ∑ u ∈ W', (1 : ℚ) / ((W.filter (G.Adj u)).card + 1) ≤
        ∑ u ∈ W', (1 : ℚ) / ((W'.filter (G.Adj u)).card + 1) := by
      apply sum_le_sum
      intro u _
      have hnat := hdeg_le u
      have hq : ((W'.filter (G.Adj u)).card : ℚ) ≤ ((W.filter (G.Adj u)).card : ℚ) := by
        exact_mod_cast hnat
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hsplit : ∑ u ∈ W, (1 : ℚ) / ((W.filter (G.Adj u)).card + 1) =
        ∑ u ∈ insert v N, (1 : ℚ) / ((W.filter (G.Adj u)).card + 1) +
          ∑ u ∈ W', (1 : ℚ) / ((W.filter (G.Adj u)).card + 1) :=
      ((sum_sdiff hsub).symm).trans (add_comm _ _)
    have hvS' : v ∉ S' := fun h => by
      have := hS'W' h
      exact (mem_sdiff.mp this).2 (mem_insert_self v N)
    refine ⟨insert v S', ?_, ?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with h | hu'
      · rw [h]; exact hvW
      · exact (mem_sdiff.mp (hS'W' hu')).1
    · intro a ha b hb hab
      rcases mem_insert.mp ha with ha0 | ha' <;> rcases mem_insert.mp hb with hb0 | hb'
      · exact absurd (ha0.trans hb0.symm) hab
      · -- a = v, b ∈ S'
        rw [ha0]
        intro hadj
        have hbW' := mem_sdiff.mp (hS'W' hb')
        apply hbW'.2
        exact mem_insert_of_mem (mem_filter.mpr ⟨hbW'.1, hadj⟩)
      · -- a ∈ S', b = v
        rw [hb0]
        intro hadj
        have haW' := mem_sdiff.mp (hS'W' ha')
        apply haW'.2
        exact mem_insert_of_mem (mem_filter.mpr ⟨haW'.1, hadj.symm⟩)
      · exact hS'ind a ha' b hb' hab
    · rw [card_insert_of_not_mem hvS']
      push_cast
      rw [hsplit]
      linarith [hpart1, hpart2, hS'sum]

/-- Caro–Wei: some independent set S has |S| ≥ Σ_v 1/(deg v + 1). -/
theorem caro_wei [Fintype V] :
    ∃ S : Finset V, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b) ∧
      ∑ v, (1 : ℚ) / (G.degree v + 1) ≤ S.card := by
  obtain ⟨S, _, hind, hsum⟩ := caro_wei_aux G (Finset.univ : Finset V).card univ le_rfl
  refine ⟨S, hind, ?_⟩
  have hdeg : ∀ v : V, (univ.filter (G.Adj v)).card = G.degree v := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simpa [hdeg] using hsum

end CaroWei
