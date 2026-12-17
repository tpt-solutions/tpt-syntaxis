import Mathlib

-- C10: Rédei's theorem. Every finite tournament has a Hamiltonian path.
-- Stated for any relation R that is total on distinct vertices (for x ≠ y, R x y ∨ R y x).
-- A tournament is the case where exactly one arc joins each pair; the proof does not need the
-- exclusivity, so the statement is slightly more general.
-- Mathlib has no tournament theory (grep: no `tournament` or `Redei` declarations).

section
variable {α : Type*} [DecidableEq α] (R : α → α → Prop)

/-- Insert a new vertex `v` into a path that starts at `a`, given `R a v`. -/
theorem redei_insert_after (htot : ∀ x y, x ≠ y → R x y ∨ R y x) (v : α) :
    ∀ (a : α) (rest : List α), (a :: rest).Chain' R → v ∉ a :: rest → R a v →
      ∃ q : List α, q.Perm (v :: a :: rest) ∧ q.Chain' R ∧ q.head? = some a := by
  intro a rest
  induction rest generalizing a with
  | nil =>
    intro _ _ hav
    exact ⟨[a, v], (List.Perm.swap a v []).symm, List.chain'_cons.2 ⟨hav, List.chain'_singleton v⟩, rfl⟩
  | cons b rest ih =>
    intro hc hv hav
    obtain ⟨hab, hc'⟩ := List.chain'_cons.1 hc
    have hvb : v ≠ b := fun h => hv (by simp [h])
    have hvrest : v ∉ b :: rest := fun h => hv (by simp at h ⊢; tauto)
    by_cases hvb' : R v b
    · refine ⟨a :: v :: b :: rest, List.Perm.swap a v _ |>.symm, ?_, rfl⟩
      exact List.chain'_cons.2 ⟨hav, List.chain'_cons.2 ⟨hvb', hc'⟩⟩
    · have hbv : R b v := (htot v b hvb).resolve_left hvb'
      obtain ⟨q, hq, hqc, hqh⟩ := ih b hc' hvrest hbv
      cases q with
      | nil => simp at hqh
      | cons x t =>
        simp only [List.head?_cons, Option.some.injEq] at hqh
        subst hqh
        refine ⟨a :: x :: t, ?_, List.chain'_cons.2 ⟨hab, hqc⟩, rfl⟩
        exact (List.Perm.cons a hq).trans (List.Perm.swap v a _)

/-- A path on the vertices of `v :: p` extends a chain `p` by inserting `v`. -/
theorem redei_extend (htot : ∀ x y, x ≠ y → R x y ∨ R y x) (v : α) :
    ∀ p : List α, p.Chain' R → v ∉ p → ∃ q : List α, q.Perm (v :: p) ∧ q.Chain' R := by
  intro p hp hvp
  cases p with
  | nil => exact ⟨[v], List.Perm.refl _, List.chain'_singleton v⟩
  | cons a rest =>
    by_cases hva : R v a
    · exact ⟨v :: a :: rest, List.Perm.refl _, List.chain'_cons.2 ⟨hva, hp⟩⟩
    · have hav_ne : a ≠ v := fun h => hvp (by simp [h])
      have hav : R a v := (htot a v hav_ne).resolve_right hva
      obtain ⟨q, hq, hqc, _⟩ := redei_insert_after R htot v a rest hp hvp hav
      exact ⟨q, hq, hqc⟩

end

/-- Rédei's theorem: a finite tournament (more generally, a relation total on distinct vertices)
has a Hamiltonian path. -/
theorem redei {α : Type*} [Fintype α] [DecidableEq α] (R : α → α → Prop)
    (htot : ∀ x y, x ≠ y → R x y ∨ R y x) :
    ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l) ∧ l.Chain' R := by
  have H : ∀ s : Finset α, ∃ p : List α, p.Nodup ∧ (∀ x, x ∈ p ↔ x ∈ s) ∧ p.Chain' R := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact ⟨[], List.nodup_nil, by simp, List.chain'_nil⟩
    · intro v s hvs ih
      obtain ⟨p, hnd, hmem, hc⟩ := ih
      have hvp : v ∉ p := fun h => hvs ((hmem v).1 h)
      obtain ⟨q, hq, hqc⟩ := redei_extend R htot v p hc hvp
      refine ⟨q, hq.nodup_iff.2 (List.nodup_cons.2 ⟨hvp, hnd⟩), ?_, hqc⟩
      intro x
      simp only [hq.mem_iff, List.mem_cons, hmem, Finset.mem_insert]
  obtain ⟨p, hnd, hmem, hc⟩ := H Finset.univ
  exact ⟨p, hnd, fun x => (hmem x).2 (Finset.mem_univ x), hc⟩
