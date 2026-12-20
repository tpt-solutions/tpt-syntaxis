import Mathlib

open Finset

namespace HoffmanBound

lemma row_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∑ v, (if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.sum_boole]

theorem hoffman_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hreg : ∀ v, G.degree v = k) (lam : ℝ)
    (hlam : ∀ x : V → ℝ,
      lam * ∑ v, x v * x v ≤ ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * x u * x v)
    (hk : lam < k) (S : Finset V) (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (hn : 0 < Fintype.card V) :
    (S.card : ℝ) ≤ Fintype.card V * (-lam) / (k - lam) := by
  have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hA_row : ∀ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) = k := fun u => by
    rw [row_sum, hreg]
  have hA_col : ∀ v, ∑ u, (if G.Adj u v then (1 : ℝ) else 0) = k := fun v => by
    rw [← hA_row v]
    exact sum_congr rfl (fun u _ => by simp [G.adj_comm])
  obtain ⟨f, hfdef⟩ : ∃ f : V → ℝ, f = fun v => if v ∈ S then 1 else 0 := ⟨_, rfl⟩
  have hf1 : ∑ v, f v = (S.card : ℝ) := by
    rw [hfdef]
    simp [sum_boole]
  have hff : ∀ v, f v * f v = f v := by
    intro v
    by_cases h : v ∈ S <;> simp [hfdef, h]
  have hQf : ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * f u * f v = 0 := by
    apply sum_eq_zero
    intro u _
    apply sum_eq_zero
    intro v _
    by_cases hu' : u ∈ S <;> by_cases hv' : v ∈ S
    · simp [hfdef, hu', hv', hS u hu' v hv']
    · simp [hfdef, hv']
    · simp [hfdef, hu']
    · simp [hfdef, hu']
  have hQ1 : ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * f u =
      (k : ℝ) * S.card := by
    simp only [← sum_mul, hA_row, ← mul_sum, hf1]
  have hQ2 : ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * f v =
      (k : ℝ) * S.card := by
    rw [sum_comm]
    simp only [← sum_mul, hA_col, ← mul_sum, hf1]
  have hQ0 : ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) =
      (Fintype.card V : ℝ) * k := by
    simp only [hA_row, sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (S.card : ℝ) / Fintype.card V := ⟨_, rfl⟩
  have hsn : s * Fintype.card V = S.card := by
    rw [hsdef]
    field_simp
  have hQx : ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * (f u - s) * (f v - s) =
      -2 * s * k * S.card + s ^ 2 * Fintype.card V * k := by
    have e : ∀ u v, (if G.Adj u v then (1 : ℝ) else 0) * (f u - s) * (f v - s) =
        (if G.Adj u v then (1 : ℝ) else 0) * f u * f v
          - s * ((if G.Adj u v then (1 : ℝ) else 0) * f u)
          - s * ((if G.Adj u v then (1 : ℝ) else 0) * f v)
          + s ^ 2 * (if G.Adj u v then (1 : ℝ) else 0) := by
      intro u v
      ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hQf, hQ1, hQ2, hQ0]
    ring
  have hSx : ∑ v, (f v - s) * (f v - s) = (S.card : ℝ) - 2 * s * S.card + s ^ 2 * Fintype.card V := by
    have h1 : ∑ v, (f v - s) * (f v - s) = ∑ v, (f v - 2 * s * f v + s ^ 2) :=
      sum_congr rfl (fun v _ => by linear_combination hff v)
    rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hf1, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hlam0 : lam ≤ 0 := by
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp hn
    have h := hlam (fun v => if v = v0 then 1 else 0)
    have hl : ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * (if u = v0 then (1 : ℝ) else 0) *
        (if v = v0 then (1 : ℝ) else 0) = 0 := by
      apply sum_eq_zero
      intro u _
      apply sum_eq_zero
      intro v _
      by_cases hu : u = v0 <;> by_cases hv : v = v0 <;> simp [hu, hv, SimpleGraph.irrefl]
    have hs : ∑ v, (if v = v0 then (1 : ℝ) else 0) * (if v = v0 then (1 : ℝ) else 0) = 1 := by
      simp
    rw [hl, hs] at h
    linarith
  have hkey := hlam (fun v => f v - s)
  rw [hSx, hQx] at hkey
  set C : ℝ := (S.card : ℝ)
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  have hs2 : s ^ 2 * N = s * C := by linear_combination s * hsn
  rw [hs2] at hkey
  have hA : C * (lam * (1 - s) + s * k) ≤ 0 := by nlinarith [hkey]
  have hB : C * (lam * (N - C) + C * k) ≤ 0 := by
    have e : C * (lam * (N - C) + C * k) = N * (C * (lam * (1 - s) + s * k)) := by
      linear_combination (C * (lam - k)) * hsn
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos hnpos.le hA
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ C from Nat.cast_nonneg _) with h0 | hpos
  · rw [← h0]
    exact div_nonneg (mul_nonneg hnpos.le (neg_nonneg.mpr hlam0)) (by linarith)
  · have h3 : lam * (N - C) + C * k ≤ 0 := by
      by_contra hc
      push_neg at hc
      linarith [mul_pos hpos hc]
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < k - lam)]
    nlinarith [h3]

end HoffmanBound
