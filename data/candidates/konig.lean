import Mathlib

open Finset Classical

namespace Konig

variable {α β : Type*} [Fintype α] [Fintype β]

/-- `M` is a matching in the bipartite graph `r`: every chosen pair is an edge, and no two
chosen pairs share a left or a right endpoint. -/
def IsMatching (r : α → β → Prop) (M : Finset (α × β)) : Prop :=
  (∀ p ∈ M, r p.1 p.2) ∧
  (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧
  (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q)

/-- `(A, B)` covers the edges of `r`: every edge has an endpoint in `A` or in `B`. -/
def IsCover (r : α → β → Prop) (A : Finset α) (B : Finset β) : Prop :=
  ∀ x y, r x y → x ∈ A ∨ y ∈ B

omit [Fintype α] [Fintype β] in
/-- Weak duality: a matching never exceeds a vertex cover. -/
theorem matching_le_cover (r : α → β → Prop) {M : Finset (α × β)} {A : Finset α}
    {B : Finset β} (hM : IsMatching r M) (hA : IsCover r A B) :
    M.card ≤ A.card + B.card := by
  obtain ⟨hedge, hL, hR⟩ := hM
  rw [← Finset.filter_card_add_filter_neg_card_eq_card (fun p : α × β => p.1 ∈ A)]
  apply add_le_add
  · apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp q hq hpq
      exact hL p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
  · apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      rcases hA p.1 p.2 (hedge p (Finset.mem_filter.mp hp).1) with h | h
      · exact absurd h (Finset.mem_filter.mp hp).2
      · exact h
    · intro p hp q hq hpq
      exact hR p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq

/-- The neighbourhood of a set `S` of left vertices. -/
noncomputable def nb (r : α → β → Prop) (S : Finset α) : Finset β :=
  S.biUnion (fun x => univ.filter (fun y => r x y))

/-- The deficiency: the largest value of `|S| - |N(S)|` over sets of left vertices. -/
noncomputable def defi (r : α → β → Prop) : ℕ :=
  (univ : Finset α).powerset.sup (fun S => S.card - (nb r S).card)

theorem card_le_nb_add_defi (r : α → β → Prop) (S : Finset α) :
    S.card ≤ (nb r S).card + defi r := by
  have h : S.card - (nb r S).card ≤ defi r :=
    Finset.le_sup (f := fun S => S.card - (nb r S).card)
      (Finset.mem_powerset.mpr (Finset.subset_univ S))
  omega

/-- Each left vertex may go to a right vertex it is adjacent to, or to one of `defi r`
extra dummy vertices. -/
noncomputable def tt (r : α → β → Prop) (x : α) : Finset (β ⊕ Fin (defi r)) :=
  univ.filter (fun s => Sum.elim (fun y => r x y) (fun _ => True) s)

theorem hall_deficiency (r : α → β → Prop) :
    ∃ f : α → β ⊕ Fin (defi r), Function.Injective f ∧ ∀ x, f x ∈ tt r x := by
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective (tt r)).mp
  intro S
  rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  · have hsub : (nb r S).map Function.Embedding.inl ∪ univ.map Function.Embedding.inr ⊆
        S.biUnion (tt r) := by
      intro s hs
      rw [mem_union, mem_map, mem_map] at hs
      rcases hs with ⟨b, hb, rfl⟩ | ⟨k, _, rfl⟩
      · obtain ⟨x, hx, hxb⟩ := mem_biUnion.mp hb
        refine mem_biUnion.mpr ⟨x, hx, ?_⟩
        simp only [tt, mem_filter, mem_univ, true_and]
        exact (mem_filter.mp hxb).2
      · refine mem_biUnion.mpr ⟨x0, hx0, ?_⟩
        simp [tt]
    have hcard : ((nb r S).map Function.Embedding.inl ∪
        (univ.map Function.Embedding.inr : Finset (β ⊕ Fin (defi r)))).card =
        (nb r S).card + defi r := by
      rw [card_union_of_disjoint, card_map, card_map, card_univ, Fintype.card_fin]
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      obtain ⟨b, _, hb⟩ := mem_map.mp hs1
      obtain ⟨k, _, hk⟩ := mem_map.mp hs2
      rw [← hb] at hk
      simp at hk
    have h1 := card_le_card hsub
    have h2 := card_le_nb_add_defi r S
    omega

theorem konig (r : α → β → Prop) :
    ∃ (M : Finset (α × β)) (A : Finset α) (B : Finset β),
      IsMatching r M ∧ IsCover r A B ∧ M.card = A.card + B.card := by
  obtain ⟨f, hinj, hf⟩ := hall_deficiency r
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup (univ : Finset α).powerset
    ⟨∅, Finset.empty_mem_powerset _⟩ (fun S => S.card - (nb r S).card)
  have hS' : defi r = S.card - (nb r S).card := hS
  set M : Finset (α × β) := univ.filter (fun p => f p.1 = Sum.inl p.2) with hMdef
  have hM : IsMatching r M := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [hMdef, mem_filter] at hp
      have h := hf p.1
      rw [hp.2] at h
      simpa [tt] using h
    · intro p hp q hq hpq
      rw [hMdef, mem_filter] at hp hq
      have h1 : (Sum.inl p.2 : β ⊕ Fin (defi r)) = Sum.inl q.2 := by
        rw [← hp.2, ← hq.2]
        exact congrArg f hpq
      have h2 : p.2 = q.2 := Sum.inl_injective h1
      exact Prod.ext hpq h2
    · intro p hp q hq hpq
      rw [hMdef, mem_filter] at hp hq
      have h1 : f p.1 = f q.1 := by
        rw [hp.2, hq.2, hpq]
      have h2 : p.1 = q.1 := hinj h1
      exact Prod.ext h2 hpq
  -- every left vertex is matched to the right, or lies in the image of `M`, or goes to a dummy
  have hsize : (univ : Finset α).card ≤ M.card + defi r := by
    set R : Finset α := univ.filter (fun x => ∀ y, f x ≠ Sum.inl y) with hRdef
    have hsub : (univ : Finset α) ⊆ M.image Prod.fst ∪ R := by
      intro x _
      by_cases hx : ∃ y, f x = Sum.inl y
      · obtain ⟨y, hy⟩ := hx
        apply mem_union_left
        exact mem_image.mpr ⟨(x, y), by simp [hMdef, hy], rfl⟩
      · apply mem_union_right
        rw [hRdef, mem_filter]
        exact ⟨mem_univ _, fun y h => hx ⟨y, h⟩⟩
    have hRcard : R.card ≤ defi r := by
      have hR : R.card ≤ (univ.map Function.Embedding.inr : Finset (β ⊕ Fin (defi r))).card := by
        apply Finset.card_le_card_of_injOn f
        · intro x hx
          rw [hRdef, mem_filter] at hx
          rcases h : f x with y | k
          · exact absurd h (hx.2 y)
          · rw [mem_map]
            exact ⟨k, mem_univ _, by simp [h]⟩
        · intro x _ y _ hxy
          exact hinj hxy
      rw [card_map, card_univ, Fintype.card_fin] at hR
      exact hR
    have h1 := card_le_card hsub
    have h2 := card_union_le (M.image Prod.fst) R
    have h3 := card_image_le (s := M) (f := Prod.fst)
    omega
  have hcompl := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  by_cases hc : (nb r S).card ≤ S.card
  · have hcov : IsCover r (univ \ S) (nb r S) := by
      intro x y hxy
      by_cases hx : x ∈ S
      · right
        exact mem_biUnion.mpr ⟨x, hx, by simp [hxy]⟩
      · left
        simp [hx]
    have hle := matching_le_cover r hM hcov
    exact ⟨M, univ \ S, nb r S, hM, hcov, le_antisymm hle (by omega)⟩
  · have hcov : IsCover r univ ∅ := by
      intro x y _
      left
      exact mem_univ x
    have hle := matching_le_cover r hM hcov
    refine ⟨M, univ, ∅, hM, hcov, le_antisymm hle ?_⟩
    simp only [card_empty, add_zero]
    omega

end Konig
