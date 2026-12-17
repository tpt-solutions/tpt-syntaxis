import Mathlib

-- C9: Mirsky's theorem (dual of Dilworth). If every chain in a partial order has at most k
-- elements, the order splits into k antichains. Stated as a labelling g : α → ℕ with g x < k
-- and g strictly increasing along `<`; each fibre of g is then an antichain.
-- Mathlib has no Mirsky/Dilworth result (grep: no matches).

/-- Length of the longest chain whose maximum element is `x` (valid when chains are bounded). -/
noncomputable def mirLen {α : Type*} [PartialOrder α] (x : α) : ℕ :=
  sSup {n | ∃ l : List α, l.length = n ∧ l.Chain' (fun a b => b < a) ∧ l.head? = some x}

section
variable {α : Type*} [PartialOrder α] {k : ℕ}

theorem mirLen_bdd (h : ∀ c : List α, c.Chain' (fun a b => b < a) → c.length ≤ k) (x : α) :
    BddAbove {n | ∃ l : List α, l.length = n ∧ l.Chain' (fun a b => b < a) ∧ l.head? = some x} := by
  refine ⟨k, ?_⟩
  rintro n ⟨l, hl, hc, _⟩
  exact hl ▸ h l hc

theorem le_mirLen (h : ∀ c : List α, c.Chain' (fun a b => b < a) → c.length ≤ k) (x : α)
    (l : List α) (hc : l.Chain' (fun a b => b < a)) (hh : l.head? = some x) :
    l.length ≤ mirLen x :=
  le_csSup (mirLen_bdd h x) ⟨l, rfl, hc, hh⟩

theorem mirLen_le (h : ∀ c : List α, c.Chain' (fun a b => b < a) → c.length ≤ k) (x : α) :
    mirLen x ≤ k := by
  obtain ⟨l, hl, hc, _⟩ :=
    Nat.sSup_mem (s := {n | ∃ l : List α, l.length = n ∧ l.Chain' (fun a b => b < a) ∧
      l.head? = some x}) ⟨1, [x], rfl, List.chain'_singleton _, rfl⟩ (mirLen_bdd h x)
  unfold mirLen
  rw [← hl]
  exact h l hc

theorem one_le_mirLen (h : ∀ c : List α, c.Chain' (fun a b => b < a) → c.length ≤ k) (x : α) :
    1 ≤ mirLen x :=
  le_mirLen h x [x] (List.chain'_singleton _) rfl

theorem mirLen_succ (h : ∀ c : List α, c.Chain' (fun a b => b < a) → c.length ≤ k) {x y : α}
    (hxy : x < y) : mirLen x + 1 ≤ mirLen y := by
  obtain ⟨l, hl, hc, hh⟩ :=
    Nat.sSup_mem (s := {n | ∃ l : List α, l.length = n ∧ l.Chain' (fun a b => b < a) ∧
      l.head? = some x}) ⟨1, [x], rfl, List.chain'_singleton _, rfl⟩ (mirLen_bdd h x)
  cases l with
  | nil => simp at hh
  | cons z rest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    have hy : (y :: z :: rest).Chain' (fun a b => b < a) :=
      List.Chain'.cons (by rw [hh]; exact hxy) hc
    have hle := le_mirLen h y (y :: z :: rest) hy rfl
    simp only [List.length_cons] at hle hl
    unfold mirLen at hle ⊢
    omega

end

/-- Mirsky's theorem: chains of length at most `k` force a labelling into `k` antichains. -/
theorem mirsky {α : Type*} [PartialOrder α] (k : ℕ)
    (h : ∀ c : List α, c.Chain' (fun a b => b < a) → c.length ≤ k) :
    ∃ g : α → ℕ, (∀ x, g x < k) ∧ ∀ x y, x < y → g x < g y := by
  refine ⟨fun x => mirLen x - 1, ?_, ?_⟩
  · intro x
    dsimp only
    have h1 := one_le_mirLen h x
    have h2 := mirLen_le h x
    omega
  · intro x y hxy
    dsimp only
    have h1 := mirLen_succ h hxy
    have h2 := one_le_mirLen h x
    omega
