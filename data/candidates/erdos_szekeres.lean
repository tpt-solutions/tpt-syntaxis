import Mathlib

-- C7: Finite Erdős–Szekeres theorem. Mathlib has only the infinite version
-- (`exists_increasing_or_nonincreasing_subseq`), so this finite statement is a new formal target.
--
-- Chains are stored latest-index first: `Chain' Rel [x, y, ...]` means `Rel x y` with `y` an
-- earlier index. The statement reverses lists so they read earliest-first.

/-- Lengths of chains under `Rel` whose head (latest index) is `i`. -/
def erdosLenSet {N : ℕ} (Rel : Fin N → Fin N → Prop) (i : Fin N) : Set ℕ :=
  {k | ∃ l : List (Fin N), l.length = k ∧ l.Chain' Rel ∧ l.head? = some i}

/-- Length of the longest chain under `Rel` with head `i` (meaningful when lengths are bounded). -/
noncomputable def erdosLen {N : ℕ} (Rel : Fin N → Fin N → Prop) (i : Fin N) : ℕ :=
  sSup (erdosLenSet Rel i)

section
variable {N r : ℕ} {Rel : Fin N → Fin N → Prop}

theorem erdosLenSet_bdd (hb : ∀ l : List (Fin N), l.Chain' Rel → l.length < r) (i : Fin N) :
    BddAbove (erdosLenSet Rel i) := by
  refine ⟨r, ?_⟩
  rintro k ⟨l, hl, hc, _⟩
  exact hl ▸ (hb l hc).le

theorem erdosLen_lt (hb : ∀ l : List (Fin N), l.Chain' Rel → l.length < r) (i : Fin N) :
    erdosLen Rel i < r := by
  obtain ⟨l, hl, hc, _⟩ :=
    Nat.sSup_mem (s := erdosLenSet Rel i) ⟨1, [i], rfl, List.chain'_singleton i, rfl⟩
      (erdosLenSet_bdd hb i)
  unfold erdosLen
  rw [← hl]
  exact hb l hc

theorem le_erdosLen (hb : ∀ l : List (Fin N), l.Chain' Rel → l.length < r) (i : Fin N)
    (l : List (Fin N)) (hc : l.Chain' Rel) (hh : l.head? = some i) :
    l.length ≤ erdosLen Rel i :=
  le_csSup (erdosLenSet_bdd hb i) ⟨l, rfl, hc, hh⟩

theorem one_le_erdosLen (hb : ∀ l : List (Fin N), l.Chain' Rel → l.length < r) (i : Fin N) :
    1 ≤ erdosLen Rel i :=
  le_erdosLen hb i [i] (List.chain'_singleton i) rfl

theorem erdosLen_succ (hb : ∀ l : List (Fin N), l.Chain' Rel → l.length < r) {i j : Fin N}
    (hR : Rel i j) : erdosLen Rel j + 1 ≤ erdosLen Rel i := by
  obtain ⟨l, hl, hc, hh⟩ :=
    Nat.sSup_mem (s := erdosLenSet Rel j) ⟨1, [j], rfl, List.chain'_singleton j, rfl⟩
      (erdosLenSet_bdd hb j)
  cases l with
  | nil => simp at hh
  | cons x rest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    have hR' : Rel i x := by rw [hh]; exact hR
    have hc' : (i :: x :: rest).Chain' Rel := List.Chain'.cons hR' hc
    have hle := le_erdosLen hb i (i :: x :: rest) hc' rfl
    simp only [List.length_cons] at hle hl
    unfold erdosLen at hle ⊢
    omega

end

/-- Finite Erdős–Szekeres: among `N = (r-1)(s-1)+1` distinct reals indexed by `Fin N`, there is a
strictly increasing subsequence of length at least `r`, or a strictly decreasing one of length at
least `s`. -/
theorem erdos_szekeres_finite (r s N : ℕ) (hN : N = (r - 1) * (s - 1) + 1) (f : Fin N → ℝ)
    (hf : Function.Injective f) :
    (∃ l : List (Fin N), r ≤ l.length ∧ l.reverse.Chain' (fun a b => a < b ∧ f a < f b)) ∨
    (∃ l : List (Fin N), s ≤ l.length ∧ l.reverse.Chain' (fun a b => a < b ∧ f b < f a)) := by
  classical
  by_contra hcon
  push_neg at hcon
  let R1 : Fin N → Fin N → Prop := fun x y => y < x ∧ f y < f x
  let R2 : Fin N → Fin N → Prop := fun x y => y < x ∧ f x < f y
  have hb1 : ∀ l : List (Fin N), l.Chain' R1 → l.length < r := by
    intro l hl
    by_contra h
    exact (hcon.1 l (not_lt.1 h)) (by rw [List.chain'_reverse]; exact hl)
  have hb2 : ∀ l : List (Fin N), l.Chain' R2 → l.length < s := by
    intro l hl
    by_contra h
    exact (hcon.2 l (not_lt.1 h)) (by rw [List.chain'_reverse]; exact hl)
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      (fun i : Fin N => (erdosLen R1 i, erdosLen R2 i)) i ∈
        (Finset.Icc 1 (r - 1)) ×ˢ (Finset.Icc 1 (s - 1)) := by
    intro i _
    simp only [Finset.mem_product, Finset.mem_Icc]
    have h1 := erdosLen_lt hb1 i
    have h2 := erdosLen_lt hb2 i
    have h3 := one_le_erdosLen hb1 i
    have h4 := one_le_erdosLen hb2 i
    exact ⟨⟨h3, by omega⟩, ⟨h4, by omega⟩⟩
  have hcard : ((Finset.Icc 1 (r - 1)) ×ˢ (Finset.Icc 1 (s - 1))).card
      < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Finset.card_fin]
    simp only [Nat.add_sub_cancel]
    rw [hN]
    exact Nat.lt_succ_self _
  obtain ⟨i, _, j, _, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [Prod.mk.injEq] at heq
  obtain ⟨e1, e2⟩ := heq
  have key : ∀ a b : Fin N, a < b →
      (erdosLen R1 a + 1 ≤ erdosLen R1 b ∨ erdosLen R2 a + 1 ≤ erdosLen R2 b) := by
    intro a b hab
    rcases lt_or_gt_of_ne (show f a ≠ f b from fun h => ne_of_lt hab (hf h)) with h | h
    · exact Or.inl (erdosLen_succ hb1 (i := b) (j := a) ⟨hab, h⟩)
    · exact Or.inr (erdosLen_succ hb2 (i := b) (j := a) ⟨hab, h⟩)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · rcases key i j hlt with h | h <;> omega
  · rcases key j i hlt with h | h <;> omega
