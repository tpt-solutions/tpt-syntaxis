import Mathlib

open Finset Classical

namespace KST

/-- Kővári–Sós–Turán, double-counting form: if G has no complete bipartite K_{s,t}
(sets A of size s and B of size t, disjoint, with every A–B pair adjacent), then
Σ_v C(deg v, s) ≤ (t-1) · C(n, s). -/
theorem kst_count (n s t : ℕ) (G : SimpleGraph (Fin n))
    (hfree : ∀ A B : Finset (Fin n), A.card = s → B.card = t → Disjoint A B →
      ¬ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    ∑ v : Fin n, (univ.filter (G.Adj v)).card.choose s ≤ (t - 1) * n.choose s := by
  let Ss : Finset (Finset (Fin n)) := univ.powersetCard s
  have hv : ∀ v : Fin n, (univ.filter (G.Adj v)).card.choose s =
      (Ss.filter (fun S => S ⊆ univ.filter (G.Adj v))).card := by
    intro v
    rw [← card_powersetCard]
    congr 1
    ext S
    simp only [Ss, mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  have hdouble : ∑ v : Fin n, (Ss.filter (fun S => S ⊆ univ.filter (G.Adj v))).card =
      ∑ S ∈ Ss, (univ.filter (fun v : Fin n => S ⊆ univ.filter (G.Adj v))).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  have hbound : ∀ S ∈ Ss,
      (univ.filter (fun v : Fin n => S ⊆ univ.filter (G.Adj v))).card ≤ t - 1 := by
    intro S hS
    obtain ⟨-, hScard⟩ := mem_powersetCard.1 hS
    by_contra hc
    push_neg at hc
    obtain ⟨B, hBsub, hBc⟩ := exists_subset_card_eq
      (show t ≤ (univ.filter (fun v : Fin n => S ⊆ univ.filter (G.Adj v))).card by omega)
    have hB : ∀ b ∈ B, S ⊆ univ.filter (G.Adj b) := fun b hb =>
      (mem_filter.1 (hBsub hb)).2
    have hdisj : Disjoint S B := by
      refine Finset.disjoint_left.2 (fun a ha hb => ?_)
      have h1 := hB a hb ha
      simp only [mem_filter, mem_univ, true_and] at h1
      exact G.irrefl h1
    have hall : ∀ a ∈ S, ∀ b ∈ B, G.Adj a b := by
      intro a ha b hb
      have h1 := hB b hb ha
      simp only [mem_filter, mem_univ, true_and] at h1
      exact G.symm h1
    exact hfree S B hScard hBc hdisj hall
  calc ∑ v : Fin n, (univ.filter (G.Adj v)).card.choose s
      = ∑ v : Fin n, (Ss.filter (fun S => S ⊆ univ.filter (G.Adj v))).card :=
        sum_congr rfl (fun v _ => hv v)
    _ = ∑ S ∈ Ss, (univ.filter (fun v : Fin n => S ⊆ univ.filter (G.Adj v))).card := hdouble
    _ ≤ ∑ S ∈ Ss, (t - 1) := sum_le_sum hbound
    _ = Ss.card * (t - 1) := by rw [sum_const, smul_eq_mul]
    _ = (t - 1) * n.choose s := by
        simp only [Ss, card_powersetCard, card_univ, Fintype.card_fin]
        ring

end KST
