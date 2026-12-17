import Mathlib

open Classical

-- C19: Dilworth's theorem. If every antichain in a finite set S of a partial order has at most w
-- elements, then S is covered by w chains. Stated as: a labelling g with values below w on S such that
-- two elements of S with the same label are comparable. Proof via Hall's marriage theorem (matching each
-- element to a strictly larger element or to one of w dummies) and successor chains.
-- Mathlib has no Dilworth theorem (grep: no matches).

section Dilworth

variable {α : Type*} [PartialOrder α]

theorem dilworth_card_bound (S : Finset α) (w : ℕ)
    (hw : ∀ A ⊆ S, IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ w) (Y : Finset α) (hY : Y ⊆ S) :
    Y.card ≤ (S.filter (fun z => ∃ y ∈ Y, y < z)).card + w := by
  set Z := Y.filter (fun y => ∀ y' ∈ Y, ¬ y' < y) with hZ
  have hZY : Z ⊆ Y := Finset.filter_subset _ _
  have hZS : Z ⊆ S := fun z hz => hY (hZY hz)
  have hZanti : IsAntichain (· ≤ ·) (Z : Set α) := by
    intro a ha b hb hne hle
    have haZ : a ∈ Z := Finset.mem_coe.1 ha
    have hbZ : b ∈ Z := Finset.mem_coe.1 hb
    have haY : a ∈ Y := hZY haZ
    have hbmin : ∀ y' ∈ Y, ¬ y' < b := (Finset.mem_filter.1 hbZ).2
    exact hbmin a haY (lt_of_le_of_ne hle hne)
  have h1 : Z.card ≤ w := hw Z hZS hZanti
  have h2 : Y \ Z ⊆ S.filter (fun z => ∃ y ∈ Y, y < z) := by
    intro y hy
    rw [Finset.mem_sdiff] at hy
    obtain ⟨hyY, hyZ⟩ := hy
    have hnot : ¬ (∀ y' ∈ Y, ¬ y' < y) := fun h => hyZ (Finset.mem_filter.2 ⟨hyY, h⟩)
    push_neg at hnot
    obtain ⟨y', hy'Y, hy'⟩ := hnot
    exact Finset.mem_filter.2 ⟨hY hyY, y', hy'Y, hy'⟩
  have h3 : (Y \ Z).card ≤ (S.filter (fun z => ∃ y ∈ Y, y < z)).card := Finset.card_le_card h2
  have h4 : (Y \ Z).card + Z.card = Y.card := Finset.card_sdiff_add_card_eq_card hZY
  omega



/-- Successor relation of a matching: `u` is matched to `v` via the left summand. -/
def dStep (S : Finset α) {w : ℕ} (f : S → α ⊕ Fin w) (u v : α) : Prop :=
  ∃ h : u ∈ S, f ⟨u, h⟩ = Sum.inl v

/-- Allowed targets of the matching: strictly larger elements of S, or any dummy. -/
noncomputable def dTarget (S : Finset α) (w : ℕ) (x : S) : Finset (α ⊕ Fin w) :=
  (S.filter (fun z => x.1 < z)).map Function.Embedding.inl ∪
    (Finset.univ : Finset (Fin w)).map Function.Embedding.inr

theorem dTarget_inl (S : Finset α) (w : ℕ) (x : S) (z : α)
    (h : Sum.inl z ∈ dTarget S w x) : z ∈ S ∧ x.1 < z := by
  unfold dTarget at h
  rcases Finset.mem_union.1 h with hm | hm
  · obtain ⟨a, ha, hae⟩ := Finset.mem_map.1 hm
    have hav : a = z := by simpa using hae
    subst hav
    exact ⟨(Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩
  · obtain ⟨d, _, hd⟩ := Finset.mem_map.1 hm
    simp at hd

theorem dStep_lt (S : Finset α) {w : ℕ} (f : S → α ⊕ Fin w)
    (hf : ∀ x : S, f x ∈ dTarget S w x) (u v : α) (h : dStep S f u v) : u < v := by
  obtain ⟨hu, hfu⟩ : ∃ hu : u ∈ S, f ⟨u, hu⟩ = Sum.inl v := h
  have hmem := hf ⟨u, hu⟩
  rw [hfu] at hmem
  exact (dTarget_inl S w ⟨u, hu⟩ v hmem).2

theorem dStep_reach_le (S : Finset α) {w : ℕ} (f : S → α ⊕ Fin w)
    (hf : ∀ x : S, f x ∈ dTarget S w x) (x y : α)
    (h : Relation.ReflTransGen (dStep S f) x y) : x ≤ y := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact ih.trans (dStep_lt S f hf _ _ hbc).le

theorem dStep_reach_comp (S : Finset α) {w : ℕ} (f : S → α ⊕ Fin w)
    (hfinj : Function.Injective f) (e x : α)
    (hx : Relation.ReflTransGen (dStep S f) x e) :
    ∀ y, Relation.ReflTransGen (dStep S f) y e →
      Relation.ReflTransGen (dStep S f) x y ∨ Relation.ReflTransGen (dStep S f) y x := by
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => intro y hy; exact Or.inr hy
  | @head a c hxx1 _ ih =>
    intro y hy
    rcases ih y hy with h | h
    · exact Or.inl (Relation.ReflTransGen.head hxx1 h)
    · rcases Relation.ReflTransGen.cases_tail h with h1 | ⟨d, hd, hdc⟩
      · subst h1
        exact Or.inl (Relation.ReflTransGen.single hxx1)
      · obtain ⟨hdS, hfd⟩ : ∃ hd : d ∈ S, f ⟨d, hd⟩ = Sum.inl c := hdc
        obtain ⟨haS, hfa⟩ : ∃ ha : a ∈ S, f ⟨a, ha⟩ = Sum.inl c := hxx1
        have hda : d = a := by
          have := hfinj (hfd.trans hfa.symm)
          exact congrArg Subtype.val this
        subst hda
        exact Or.inr hd

end Dilworth

theorem dilworth {α : Type*} [PartialOrder α] (S : Finset α) (w : ℕ)
    (hw : ∀ A ⊆ S, IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ w) :
    ∃ g : α → ℕ, (∀ x ∈ S, g x < w) ∧ ∀ x ∈ S, ∀ y ∈ S, g x = g y → x ≤ y ∨ y ≤ x := by
  have hall : ∀ s : Finset S, s.card ≤ (s.biUnion (dTarget S w)).card := by
    intro s
    rcases s.eq_empty_or_nonempty with hs | ⟨x0, hx0⟩
    · simp [hs]
    set Y : Finset α := s.image Subtype.val with hYdef
    have hYS : Y ⊆ S := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hy
      exact x.2
    have hcardY : s.card = Y.card :=
      (Finset.card_image_of_injective s Subtype.val_injective).symm
    have hN := dilworth_card_bound S w hw Y hYS
    have hsub : (S.filter (fun z => ∃ y ∈ Y, y < z)).map Function.Embedding.inl ∪
        (Finset.univ : Finset (Fin w)).map Function.Embedding.inr ⊆ s.biUnion (dTarget S w) := by
      intro u hu
      rcases Finset.mem_union.1 hu with hu | hu
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hu
        obtain ⟨hzS, y, hyY, hyz⟩ := Finset.mem_filter.1 hz
        obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.1 hyY
        refine Finset.mem_biUnion.2 ⟨x, hxs, ?_⟩
        unfold dTarget
        apply Finset.mem_union_left
        exact Finset.mem_map.2 ⟨z, Finset.mem_filter.2 ⟨hzS, hyz⟩, rfl⟩
      · refine Finset.mem_biUnion.2 ⟨x0, hx0, ?_⟩
        unfold dTarget
        exact Finset.mem_union_right _ hu
    have hdisj : Disjoint ((S.filter (fun z => ∃ y ∈ Y, y < z)).map Function.Embedding.inl)
        ((Finset.univ : Finset (Fin w)).map Function.Embedding.inr) := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨z, _, hz⟩ := Finset.mem_map.1 hu
      obtain ⟨d, _, hd⟩ := Finset.mem_map.1 hu'
      rw [← hz] at hd
      simp at hd
    have hcardU : ((S.filter (fun z => ∃ y ∈ Y, y < z)).map Function.Embedding.inl ∪
        (Finset.univ : Finset (Fin w)).map Function.Embedding.inr).card
        = (S.filter (fun z => ∃ y ∈ Y, y < z)).card + w := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin]
    calc s.card = Y.card := hcardY
      _ ≤ (S.filter (fun z => ∃ y ∈ Y, y < z)).card + w := hN
      _ = _ := hcardU.symm
      _ ≤ (s.biUnion (dTarget S w)).card := Finset.card_le_card hsub
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (dTarget S w)).1 hall
  have term : ∀ n : ℕ, ∀ x : α, ∀ hx : x ∈ S, (S.filter (fun z => x < z)).card = n →
      ∃ e, ∃ he : e ∈ S, ∃ d : Fin w,
        Relation.ReflTransGen (dStep S f) x e ∧ f ⟨e, he⟩ = Sum.inr d := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hn
      rcases hfx : f ⟨x, hx⟩ with z | d
      · have hstp : dStep S f x z := ⟨hx, hfx⟩
        have hxz := dStep_lt S f hf x z hstp
        have hzS : z ∈ S := by
          have hmem := hf ⟨x, hx⟩
          rw [hfx] at hmem
          exact (dTarget_inl S w ⟨x, hx⟩ z hmem).1
        have hlt : (S.filter (fun u => z < u)).card < n := by
          rw [← hn]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨z, Finset.mem_filter.2 ⟨hzS, hxz⟩, ?_⟩
            intro hz'
            exact lt_irrefl _ (Finset.mem_filter.1 hz').2
          · intro u hu
            obtain ⟨huS, hzu⟩ := Finset.mem_filter.1 hu
            exact Finset.mem_filter.2 ⟨huS, hxz.trans hzu⟩
        obtain ⟨e, he, d, hr, hd⟩ := ih _ hlt z hzS rfl
        exact ⟨e, he, d, Relation.ReflTransGen.head hstp hr, hd⟩
      · exact ⟨x, hx, d, Relation.ReflTransGen.refl, hfx⟩
  choose E HE D hR hF using fun (x : α) (hx : x ∈ S) => term _ x hx rfl
  refine ⟨fun x => if hx : x ∈ S then ((D x hx : Fin w) : ℕ) else 0, ?_, ?_⟩
  · intro x hx
    simp only [dif_pos hx]
    exact (D x hx).2
  · intro x hx y hy hxy
    simp only [dif_pos hx, dif_pos hy] at hxy
    have hDeq : D x hx = D y hy := Fin.ext hxy
    have hEq : E x hx = E y hy := by
      have h1 : f ⟨E x hx, HE x hx⟩ = f ⟨E y hy, HE y hy⟩ := by
        rw [hF x hx, hF y hy, hDeq]
      exact congrArg Subtype.val (hfinj h1)
    have hry : Relation.ReflTransGen (dStep S f) y (E x hx) := by
      rw [hEq]
      exact hR y hy
    rcases dStep_reach_comp S f hfinj (E x hx) x (hR x hx) y hry with h | h
    · exact Or.inl (dStep_reach_le S f hf x y h)
    · exact Or.inr (dStep_reach_le S f hf y x h)
