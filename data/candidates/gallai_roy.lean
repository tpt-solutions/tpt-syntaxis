import Mathlib

namespace GallaiRoy

/-- Gallai–Roy (longest-path form): let D be an orientation of the edges of G (every edge is
oriented in at least one direction; arcs need not be restricted to edges). If every directed path
(a list of vertices with each consecutive pair an arc) has at most L vertices, then G is
L-colourable. Contrapositively, every orientation of a graph with chromatic number > L has a
directed path on L+1 vertices. -/
theorem gallai_roy {V : Type*} (G : SimpleGraph V) (D : V → V → Prop)
    (hcov : ∀ u v, G.Adj u v → D u v ∨ D v u) (L : ℕ)
    (hL : ∀ p : List V, p.Chain' D → p.length ≤ L) : G.Colorable L := by
  classical
  -- S v : lengths of directed paths ending at v
  let S : V → Set ℕ := fun v => {m | ∃ p : List V, p.Chain' D ∧ p.getLast? = some v ∧ p.length = m}
  have hbdd : ∀ v, BddAbove (S v) := fun v =>
    ⟨L, by rintro m ⟨p, hp, _, rfl⟩; exact hL p hp⟩
  have hne : ∀ v, (S v).Nonempty := fun v => ⟨1, [v], by simp, by simp, rfl⟩
  let f : V → ℕ := fun v => sSup (S v)
  have hf_mem : ∀ v, f v ∈ S v := fun v => Nat.sSup_mem (hne v) (hbdd v)
  have hf_le : ∀ v m, m ∈ S v → m ≤ f v := fun v m hm => le_csSup (hbdd v) hm
  have hf_pos : ∀ v, 1 ≤ f v := by
    intro v
    obtain ⟨p, _, hlast, hlen⟩ := hf_mem v
    have hne' : p ≠ [] := by
      rintro rfl
      simp at hlast
    have := List.length_pos_of_ne_nil hne'
    omega
  have hf_le_L : ∀ v, f v ≤ L := by
    intro v
    obtain ⟨p, hp, _, hlen⟩ := hf_mem v
    have := hL p hp
    omega
  have hstep : ∀ u v, D u v → f u + 1 ≤ f v := by
    intro u v h
    obtain ⟨p, hp, hlast, hlen⟩ := hf_mem u
    apply hf_le v
    refine ⟨p ++ [v], hp.append (List.chain'_singleton v) ?_, ?_, ?_⟩
    · intro x hx y hy
      have hx' : u = x := by simpa [hlast] using hx
      have hy' : v = y := by simpa using hy
      subst hx' hy'
      exact h
    · simp [hlast]
    · simp [List.length_append, hlen]
  refine ⟨SimpleGraph.Coloring.mk (fun v => (⟨f v - 1, by
      have := hf_le_L v
      have := hf_pos v
      omega⟩ : Fin L)) ?_⟩
  intro v w hvw heq
  have hv := congrArg Fin.val heq
  simp only at hv
  have h1 := hf_pos v
  have h2 := hf_pos w
  rcases hcov v w hvw with h | h
  · have := hstep v w h
    omega
  · have := hstep w v h
    omega

end GallaiRoy
