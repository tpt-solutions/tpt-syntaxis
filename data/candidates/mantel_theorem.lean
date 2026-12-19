import Mathlib

open Finset

namespace Mantel

/-- Mantel's theorem: a triangle-free graph on n vertices has at most n²/4 edges,
stated without division as 4·|E| ≤ n². Triangle-free means no three pairwise adjacent vertices. -/
theorem mantel (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hT : ∀ u v w, G.Adj u v → G.Adj v w → G.Adj u w → False) :
    4 * G.edgeFinset.card ≤ n * n := by
  have hrow : ∀ (u : Fin n) (f : Fin n → ℕ),
      ∑ v, (if G.Adj u v then f v else 0) = ∑ v ∈ G.neighborFinset u, f v := by
    intro u f
    rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  have hcol : ∀ (v : Fin n) (f : Fin n → ℕ),
      ∑ u, (if G.Adj u v then f v else 0) = ∑ _ ∈ G.neighborFinset v, f v := by
    intro v f
    have h := hrow v (fun _ => f v)
    simp only at h
    simp_rw [G.adj_comm _ v]
    exact h
  have hedge : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ n := by
    intro u v h
    have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [SimpleGraph.mem_neighborFinset] at hwu hwv
      exact hT u v w h hwv hwu
    have h1 := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, add_zero] at h1
    have h2 : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ n := by
      simpa using Finset.card_le_univ (G.neighborFinset u ∪ G.neighborFinset v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hA : ∑ u, ∑ v ∈ G.neighborFinset u, G.degree v = ∑ v, G.degree v * G.degree v := by
    calc ∑ u, ∑ v ∈ G.neighborFinset u, G.degree v
        = ∑ u, ∑ v, (if G.Adj u v then G.degree v else 0) :=
          Finset.sum_congr rfl (fun u _ => (hrow u (fun v => G.degree v)).symm)
      _ = ∑ v, ∑ u, (if G.Adj u v then G.degree v else 0) := Finset.sum_comm
      _ = ∑ v, ∑ _ ∈ G.neighborFinset v, G.degree v :=
          Finset.sum_congr rfl (fun v _ => hcol v (fun v => G.degree v))
      _ = ∑ v, G.degree v * G.degree v :=
          Finset.sum_congr rfl (fun v _ => by
            rw [sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul])
  have hB : ∑ u, ∑ _ ∈ G.neighborFinset u, G.degree u = ∑ v, G.degree v * G.degree v :=
    Finset.sum_congr rfl (fun u _ => by
      rw [sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul])
  have hsum2 : ∑ u, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v)
      = 2 * ∑ v, G.degree v * G.degree v := by
    simp only [Finset.sum_add_distrib]
    rw [hA, hB]
    ring
  have hle : ∑ u, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v)
      ≤ ∑ u, G.degree u * n := by
    apply Finset.sum_le_sum
    intro u _
    calc ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v)
        ≤ ∑ _ ∈ G.neighborFinset u, n := by
          apply Finset.sum_le_sum
          intro v hv
          rw [SimpleGraph.mem_neighborFinset] at hv
          exact hedge u v hv
      _ = G.degree u * n := by
          rw [sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul]
  have hdeg : ∑ v, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hQ : ∑ v, G.degree v * G.degree v ≤ n * G.edgeFinset.card := by
    have h3 : 2 * ∑ v, G.degree v * G.degree v ≤ ∑ u, G.degree u * n := by
      rw [← hsum2]; exact hle
    rw [← Finset.sum_mul, hdeg] at h3
    nlinarith
  have hcs : (∑ v, (G.degree v : ℤ)) ^ 2 ≤ (n : ℤ) * ∑ v, (G.degree v : ℤ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n)))
      (f := fun v => (G.degree v : ℤ))
    simpa using h
  have e1 : ∑ v, (G.degree v : ℤ) = 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast hdeg
  have e2 : ∑ v, (G.degree v : ℤ) ^ 2 ≤ (n : ℤ) * (G.edgeFinset.card : ℤ) := by
    have h : ∑ v, ((G.degree v * G.degree v : ℕ) : ℤ) ≤ ((n * G.edgeFinset.card : ℕ) : ℤ) := by
      exact_mod_cast hQ
    push_cast at h
    simpa [sq] using h
  have hn : (0 : ℤ) ≤ n := by positivity
  have hcs' : (2 * (G.edgeFinset.card : ℤ)) ^ 2 ≤ (n : ℤ) * ((n : ℤ) * G.edgeFinset.card) := by
    have h4 := mul_le_mul_of_nonneg_left e2 hn
    rw [e1] at hcs
    nlinarith [hcs, h4]
  rcases Nat.eq_zero_or_pos G.edgeFinset.card with h0 | hpos
  · rw [h0]; simp
  · have hp : (0 : ℤ) < G.edgeFinset.card := by exact_mod_cast hpos
    have : (4 * (G.edgeFinset.card : ℤ)) ≤ (n : ℤ) * n := by
      by_contra hc
      push_neg at hc
      nlinarith [mul_lt_mul_of_pos_right hc hp]
    exact_mod_cast this

end Mantel
