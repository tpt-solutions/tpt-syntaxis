import Mathlib

open Finset

namespace VdW

lemma line_sum {j : ℕ} {ι : Type} [Fintype ι] (l : Combinatorics.Line (Fin (j+1)) ι)
    (x : Fin (j+1)) :
    ∑ i, ((l x i : Fin (j+1)) : ℕ)
      = (∑ i, (l.idxFun i).elim 0 (fun a => (a : ℕ)))
        + (univ.filter (fun i => l.idxFun i = none)).card * (x : ℕ) := by
  have key : ∀ i, ((l x i : Fin (j+1)) : ℕ)
      = (l.idxFun i).elim 0 (fun a => (a : ℕ)) + (if l.idxFun i = none then (x : ℕ) else 0) := by
    intro i
    cases h : l.idxFun i with
    | none => simp [Combinatorics.Line.coe_apply, h]
    | some a => simp [Combinatorics.Line.coe_apply, h]
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]

lemma sum_le_bound {j : ℕ} {ι : Type} [Fintype ι] (v : ι → Fin (j+1)) :
    ∑ i, ((v i : Fin (j+1)) : ℕ) ≤ j * Fintype.card ι := by
  calc ∑ i, ((v i : Fin (j+1)) : ℕ) ≤ ∑ _i : ι, j :=
        Finset.sum_le_sum (fun i _ => by have := (v i).isLt; omega)
    _ = j * Fintype.card ι := by simp [mul_comm]

/-- Finite van der Waerden theorem: for every `r` and `j`, any `r`-colouring of `ℕ` has a
monochromatic arithmetic progression with `j + 1` terms, all below a bound `N` depending only on
`j` and `r`. -/
theorem vdw (j r : ℕ) : ∃ N : ℕ, ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < d ∧ a + j * d < N ∧ ∀ i ≤ j, c (a + i * d) = c a := by
  obtain ⟨ι, hιf, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin (j+1)) (Fin r)
  refine ⟨j * Fintype.card ι + 1, fun c => ?_⟩
  obtain ⟨l, c0, hc0⟩ := hι (fun v => c (∑ i, ((v i : Fin (j+1)) : ℕ)))
  have hWpos : 0 < (univ.filter (fun i => l.idxFun i = none)).card := by
    obtain ⟨i, hi⟩ := l.proper
    exact Finset.card_pos.2 ⟨i, by simp [hi]⟩
  have hbound := sum_le_bound (fun i => l (Fin.last j) i)
  rw [line_sum] at hbound
  simp only [Fin.val_last] at hbound
  have hpt : ∀ x : Fin (j+1), c ((∑ i, (l.idxFun i).elim 0 (fun a => (a : ℕ)))
      + (univ.filter (fun i => l.idxFun i = none)).card * (x : ℕ)) = c0 := by
    intro x
    have h := hc0 x
    simp only at h
    rw [line_sum] at h
    exact h
  generalize hA : (∑ i, (l.idxFun i).elim 0 (fun a => (a : ℕ))) = A at hbound hpt
  generalize hW : (univ.filter (fun i => l.idxFun i = none)).card = W at hbound hpt hWpos
  refine ⟨A, W, hWpos, ?_, ?_⟩
  · linarith
  · intro i hi
    have h := hpt ⟨i, by omega⟩
    have h0 := hpt 0
    simp only [Fin.val_mk] at h
    simp only [Fin.val_zero, mul_zero, add_zero] at h0
    rw [mul_comm i W, h, h0]

end VdW
