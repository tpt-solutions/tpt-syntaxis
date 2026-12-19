import Mathlib

namespace Mycielski

/-- A graph is triangle-free if no three vertices are pairwise adjacent. -/
def TriFree {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj a c → False

/-- Edges of the Mycielski graph: original vertices v, shadow vertices v', and the apex w.
Here `inl u` is u, `inr (inl u)` is u', and `inr (inr ())` is w. -/
def rel {V : Type} (G : SimpleGraph V) : V ⊕ V ⊕ Unit → V ⊕ V ⊕ Unit → Prop
  | .inl u, .inl v => G.Adj u v
  | .inl u, .inr (.inl v) => G.Adj u v
  | .inr (.inr _), .inr (.inl _) => True
  | _, _ => False

/-- The Mycielski construction M(G) on V ⊕ V ⊕ Unit. -/
def myc {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) where
  Adj a b := rel G a b ∨ rel G b a
  symm := fun _ _ h => h.symm
  loopless := by
    intro a h
    rcases a with a | a | a
    · rcases h with h | h
      · exact G.loopless _ h
      · exact G.loopless _ h
    · rcases h with h | h <;> exact h
    · rcases h with h | h <;> exact h

section adjacency

variable {V : Type} (G : SimpleGraph V)

theorem adj_ll (u v : V) : (myc G).Adj (.inl u) (.inl v) ↔ G.Adj u v := by
  constructor
  · rintro (h | h)
    · exact h
    · exact h.symm
  · intro h
    exact Or.inl h

theorem adj_ls (u v : V) : (myc G).Adj (.inl u) (.inr (.inl v)) ↔ G.Adj u v := by
  constructor
  · rintro (h | h)
    · exact h
    · exact False.elim h
  · intro h
    exact Or.inl h

theorem adj_sl (u v : V) : (myc G).Adj (.inr (.inl u)) (.inl v) ↔ G.Adj v u := by
  constructor
  · rintro (h | h)
    · exact False.elim h
    · exact h
  · intro h
    exact Or.inr h

theorem adj_ss (u v : V) : ¬ (myc G).Adj (.inr (.inl u)) (.inr (.inl v)) := by
  rintro (h | h) <;> exact h

theorem adj_sw (v : V) (w : Unit) : (myc G).Adj (.inr (.inl v)) (.inr (.inr w)) :=
  Or.inr trivial

theorem adj_ws (v : V) (w : Unit) : (myc G).Adj (.inr (.inr w)) (.inr (.inl v)) :=
  Or.inl trivial

theorem adj_lw (u : V) (w : Unit) : ¬ (myc G).Adj (.inl u) (.inr (.inr w)) := by
  rintro (h | h) <;> exact h

theorem adj_wl (u : V) (w : Unit) : ¬ (myc G).Adj (.inr (.inr w)) (.inl u) := by
  rintro (h | h) <;> exact h

theorem adj_ww (w w' : Unit) : ¬ (myc G).Adj (.inr (.inr w)) (.inr (.inr w')) := by
  rintro (h | h) <;> exact h

theorem tri_free_myc (hG : TriFree G) : TriFree (myc G) := by
  intro a b c hab hbc hac
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp only [adj_ll, adj_ls, adj_sl, adj_sw, adj_ws, adj_lw, adj_wl, adj_ww, adj_ss] at hab hbc hac <;>
    first
    | exact hG _ _ _ hab hbc hac
    | exact hG _ _ _ hab.symm hbc hac
    | exact hG _ _ _ hab hbc.symm hac
    | exact hG _ _ _ hab.symm hbc.symm hac
    | exact hG _ _ _ hab hbc hac.symm
    | exact hG _ _ _ hab.symm hbc hac.symm

end adjacency

/-- Core Mycielski step: a colouring of M(G) with k+1 colours yields a colouring of G with k
colours. The apex's colour a is freed by recolouring each v with its shadow colour where needed. -/
theorem myc_colorable {V : Type} (G : SimpleGraph V) (k : ℕ) (h : (myc G).Colorable (k + 1)) :
    G.Colorable k := by
  obtain ⟨C⟩ := h
  let a : Fin (k + 1) := C (.inr (.inr ()))
  let f : V → Fin (k + 1) := fun v => if C (.inl v) = a then C (.inr (.inl v)) else C (.inl v)
  have hfa : ∀ v, f v ≠ a := by
    intro v
    simp only [f]
    by_cases hv : C (.inl v) = a
    · rw [if_pos hv]
      have := C.valid (adj_sw G v ())
      exact this
    · rw [if_neg hv]
      exact hv
  have hadj : ∀ u v, G.Adj u v → f u ≠ f v := by
    intro u v huv heq
    have h1 : C (.inl u) ≠ C (.inl v) := C.valid ((adj_ll G u v).mpr huv)
    have h2 : C (.inl u) ≠ C (.inr (.inl v)) := C.valid ((adj_ls G u v).mpr huv)
    have h3 : C (.inr (.inl u)) ≠ C (.inl v) := C.valid ((adj_sl G u v).mpr huv.symm)
    simp only [f] at heq
    by_cases hu : C (.inl u) = a <;> by_cases hv : C (.inl v) = a <;>
      simp only [hu, hv, if_true, if_false] at heq
    · exact h1 (hu.trans hv.symm)
    · exact h3 heq
    · exact h2 heq
    · exact h1 heq
  let g : V → Fin k := fun v =>
    ⟨if (f v).val < a.val then (f v).val else (f v).val - 1, by
      have h1 := (f v).isLt
      have h2 := a.isLt
      have h3 : (f v).val ≠ a.val := fun e => hfa v (Fin.ext e)
      split_ifs <;> omega⟩
  refine ⟨SimpleGraph.Coloring.mk g (fun {u v} huv heq => ?_)⟩
  apply hadj u v huv
  apply Fin.ext
  have h3u : (f u).val ≠ a.val := fun e => hfa u (Fin.ext e)
  have h3v : (f v).val ≠ a.val := fun e => hfa v (Fin.ext e)
  have := congrArg Fin.val heq
  simp only [g] at this
  split_ifs at this <;> omega

/-- Mycielski's theorem: for every n there is a finite triangle-free graph that is not
n-colourable. -/
theorem mycielski (n : ℕ) : ∃ (V : Type), Finite V ∧ ∃ G : SimpleGraph V,
    TriFree G ∧ ¬ G.Colorable n := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, ⊥, ?_, ?_⟩
    · intro a b c hab; exact hab.elim
    · rintro ⟨C⟩
      exact Fin.elim0 (C ())
  | succ n ih =>
    obtain ⟨V, hV, G, hG, hcol⟩ := ih
    haveI := hV
    refine ⟨V ⊕ V ⊕ Unit, inferInstance, myc G, tri_free_myc G hG, ?_⟩
    intro h
    exact hcol (myc_colorable G n h)

end Mycielski
