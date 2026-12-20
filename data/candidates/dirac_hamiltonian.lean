import Mathlib

open Finset Classical

namespace OreThm

variable {k : ℕ}

/-- Hamiltonian: some cyclic ordering σ of the vertices has consecutive vertices adjacent. -/
def Ham (G : SimpleGraph (Fin (k+3))) : Prop :=
  ∃ σ : Equiv.Perm (Fin (k+3)), ∀ i, G.Adj (σ i) (σ (i+1))

noncomputable def deg (G : SimpleGraph (Fin (k+3))) (u : Fin (k+3)) : ℕ :=
  (univ.filter (G.Adj u)).card

/-- Ore's degree condition: non-adjacent distinct vertices have degree sum at least n. -/
def OreCond (G : SimpleGraph (Fin (k+3))) : Prop :=
  ∀ u v, u ≠ v → ¬ G.Adj u v → k + 3 ≤ deg G u + deg G v

def addEdge (G : SimpleGraph (Fin (k+3))) (u v : Fin (k+3)) (huv : u ≠ v) :
    SimpleGraph (Fin (k+3)) where
  Adj x y := G.Adj x y ∨ s(x, y) = s(u, v)
  symm := fun x y h => by
    rcases h with h | h
    · exact Or.inl (G.symm h)
    · exact Or.inr (Sym2.eq_swap.trans h)
  loopless := fun x h => by
    rcases h with h | h
    · exact G.irrefl h
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact huv (h1.symm.trans h2)
      · exact huv (h2.symm.trans h1)

theorem path_to_ham (G : SimpleGraph (Fin (k+3))) (hO : OreCond G) (a b : Fin (k+3))
    (hab : ¬ G.Adj a b) (hne : a ≠ b) (q : ℕ → Fin (k+3))
    (hqinj : ∀ i j, i < k+3 → j < k+3 → q i = q j → i = j)
    (hqsurj : ∀ x : Fin (k+3), ∃ j, j < k+3 ∧ q j = x)
    (hq0 : q 0 = a) (hqn : q (k+2) = b)
    (hqadj : ∀ j, j + 1 < k+3 → G.Adj (q j) (q (j+1))) : Ham G := by
  have hAn : deg G a ≤ ((range (k+3)).filter (fun j => 1 ≤ j ∧ G.Adj a (q j))).card := by
    have hsub : univ.filter (G.Adj a) ⊆
        ((range (k+3)).filter (fun j => 1 ≤ j ∧ G.Adj a (q j))).image q := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      obtain ⟨j, hj, rfl⟩ := hqsurj x
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · subst h
          rw [hq0] at hx
          exact absurd hx (G.irrefl)
        · exact h
      refine mem_image.2 ⟨j, ?_, rfl⟩
      simp only [mem_filter, mem_range]
      exact ⟨hj, hj1, hx⟩
    unfold deg
    exact le_trans (card_le_card hsub) card_image_le
  have hBn : deg G b ≤ ((range (k+3)).filter (fun j => 1 ≤ j ∧ G.Adj b (q (j-1)))).card := by
    have hsub : univ.filter (G.Adj b) ⊆
        ((range (k+3)).filter (fun j => 1 ≤ j ∧ G.Adj b (q (j-1)))).image (fun j => q (j-1)) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      obtain ⟨j, hj, rfl⟩ := hqsurj x
      have hj2 : j ≠ k+2 := by
        rintro rfl
        rw [hqn] at hx
        exact G.irrefl hx
      refine mem_image.2 ⟨j+1, ?_, by simp⟩
      simp only [mem_filter, mem_range]
      exact ⟨by omega, by omega, by simpa using hx⟩
    unfold deg
    exact le_trans (card_le_card hsub) card_image_le
  have hAsub : (range (k+3)).filter (fun j => 1 ≤ j ∧ G.Adj a (q j)) ⊆ Icc 1 (k+2) := by
    intro j hj
    simp only [mem_filter, mem_range] at hj
    simp only [mem_Icc]
    omega
  have hBsub : (range (k+3)).filter (fun j => 1 ≤ j ∧ G.Adj b (q (j-1))) ⊆ Icc 1 (k+2) := by
    intro j hj
    simp only [mem_filter, mem_range] at hj
    simp only [mem_Icc]
    omega
  have hsum := le_trans (hO a b hne hab) (add_le_add hAn hBn)
  have hint := inter_nonempty_of_card_lt_card_add_card hAsub hBsub
    (by simp only [Nat.card_Icc]; omega)
  obtain ⟨j, hj⟩ := hint
  rw [mem_inter] at hj
  obtain ⟨hjA, hjB⟩ := hj
  simp only [mem_filter, mem_range] at hjA hjB
  obtain ⟨hjlt, hj1, hjadj⟩ := hjA
  obtain ⟨_, _, hjB'⟩ := hjB
  set φ : ℕ → ℕ := fun i => if i < j then i else k+3+j-1-i with hφ
  have hφlt : ∀ i, i < k+3 → φ i < k+3 := by
    intro i hi
    simp only [hφ]
    split_ifs <;> omega
  have hτinj : Function.Injective (fun i : Fin (k+3) => q (φ i.val)) := by
    intro x y hxy
    have h1 := hqinj _ _ (hφlt x.val x.isLt) (hφlt y.val y.isLt) hxy
    apply Fin.ext
    simp only [hφ] at h1
    split_ifs at h1 <;> omega
  let σ : Equiv.Perm (Fin (k+3)) :=
    Equiv.ofBijective (fun i : Fin (k+3) => q (φ i.val)) (Finite.injective_iff_bijective.mp hτinj)
  refine ⟨σ, fun i => ?_⟩
  show G.Adj (q (φ i.val)) (q (φ (i+1 : Fin (k+3)).val))
  have hadj : G.Adj (q (φ i.val)) (q (φ (i+1 : Fin (k+3)).val)) := by
    by_cases hl : i.val + 1 < k+3
    · have hv : (i+1 : Fin (k+3)).val = i.val + 1 := by
        rw [Fin.val_add, Fin.val_one]
        exact Nat.mod_eq_of_lt hl
      rw [hv]
      by_cases h1 : i.val + 1 < j
      · have e1 : φ i.val = i.val := by
          simp only [hφ]
          rw [if_pos (by omega)]
        have e2 : φ (i.val + 1) = i.val + 1 := by
          simp only [hφ]
          rw [if_pos h1]
        rw [e1, e2]
        exact hqadj _ (by omega)
      · by_cases h2 : i.val + 1 = j
        · have e1 : φ i.val = i.val := by
            simp only [hφ]
            rw [if_pos (by omega)]
          have e2 : φ (i.val + 1) = k+2 := by
            simp only [hφ]
            rw [if_neg (by omega)]
            omega
          rw [e1, e2, hqn]
          have e3 : i.val = j - 1 := by omega
          rw [e3]
          exact G.symm hjB'
        · have e1 : φ i.val = k+3+j-1-i.val := by
            simp only [hφ]
            rw [if_neg (by omega)]
          have e2 : φ (i.val + 1) = k+3+j-1-(i.val+1) := by
            simp only [hφ]
            rw [if_neg (by omega)]
          rw [e1, e2]
          have hm := hqadj (k+3+j-1-(i.val+1)) (by omega)
          have e4 : k+3+j-1-(i.val+1) + 1 = k+3+j-1-i.val := by omega
          rw [e4] at hm
          exact G.symm hm
    · have hi : i.val = k+2 := by
        have := i.isLt
        omega
      have hv : (i+1 : Fin (k+3)).val = 0 := by
        rw [Fin.val_add, Fin.val_one, hi]
        exact Nat.mod_self _
      rw [hv]
      have e1 : φ i.val = j := by
        simp only [hφ]
        rw [if_neg (by omega)]
        omega
      have e2 : φ 0 = 0 := by
        simp only [hφ]
        rw [if_pos (by omega)]
      rw [e1, e2, hq0]
      exact G.symm hjadj
  exact hadj

theorem ham_edge (G : SimpleGraph (Fin (k+3))) (hO : OreCond G) (u v : Fin (k+3))
    (huv : u ≠ v) (hG : ¬ G.Adj u v) (hH : Ham (addEdge G u v huv)) : Ham G := by
  obtain ⟨σ, hσ⟩ := hH
  have hσ' : ∀ i, G.Adj (σ i) (σ (i+1)) ∨ s(σ i, σ (i+1)) = s(u, v) := hσ
  by_cases hex : ∃ i, s(σ i, σ (i+1)) = s(u, v)
  · obtain ⟨i0, hi0⟩ := hex
    rw [Sym2.eq_iff] at hi0
    have hab : ¬ G.Adj (σ (i0+1)) (σ i0) := by
      intro h
      rcases hi0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at h
        exact hG (G.symm h)
      · rw [h1, h2] at h
        exact hG h
    have hne : σ (i0+1) ≠ σ i0 := by
      intro h
      rcases hi0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact huv ((h2.symm.trans (h.trans h1)).symm)
      · exact huv (h2.symm.trans (h.trans h1))
    obtain ⟨q, hq⟩ : ∃ q : ℕ → Fin (k+3), ∀ j, q j = σ ((j : Fin (k+3)) + (i0 + 1)) :=
      ⟨fun j => σ ((j : Fin (k+3)) + (i0 + 1)), fun j => rfl⟩
    have hqinj : ∀ i j, i < k+3 → j < k+3 → q i = q j → i = j := by
      intro i j hi hj h
      rw [hq, hq] at h
      have h1 := σ.injective h
      have h2 := add_right_cancel h1
      have h3 := congrArg Fin.val h2
      rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h3
      exact h3
    have hneg : ((k+2 : ℕ) : Fin (k+3)) + 1 = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact Fin.natCast_self (k+3)
    have hq0 : q 0 = σ (i0 + 1) := by
      rw [hq]
      simp
    have hqn : q (k+2) = σ i0 := by
      rw [hq]
      congr 1
      linear_combination hneg
    have hqadj : ∀ j, j + 1 < k+3 → G.Adj (q j) (q (j+1)) := by
      intro j hj
      have hx : q (j+1) = σ ((j : Fin (k+3)) + (i0 + 1) + 1) := by
        rw [hq]
        congr 1
        push_cast
        ring
      rw [hx, hq]
      rcases hσ' ((j : Fin (k+3)) + (i0 + 1)) with h | h
      · exact h
      · exfalso
        rw [Sym2.eq_iff] at h
        have key : ((j : Fin (k+3)) + (i0 + 1) = i0 ∧ (j : Fin (k+3)) + (i0 + 1) + 1 = i0 + 1) ∨
            ((j : Fin (k+3)) + (i0 + 1) = i0 + 1 ∧ (j : Fin (k+3)) + (i0 + 1) + 1 = i0) := by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hi0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          first
          | exact Or.inl ⟨σ.injective (h1.trans h3.symm), σ.injective (h2.trans h4.symm)⟩
          | exact Or.inr ⟨σ.injective (h1.trans h4.symm), σ.injective (h2.trans h3.symm)⟩
        rcases key with ⟨e1, _⟩ | ⟨e1, e2⟩
        · have e3 : (j : Fin (k+3)) = ((k+2 : ℕ) : Fin (k+3)) := by
            linear_combination e1 - hneg
          have e4 := congrArg Fin.val e3
          rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : j < k+3),
            Nat.mod_eq_of_lt (by omega : k+2 < k+3)] at e4
          omega
        · have e3 : ((2 : ℕ) : Fin (k+3)) = 0 := by
            linear_combination e2 - e1
          have e4 := congrArg Fin.val e3
          rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < k+3), Fin.val_zero] at e4
          omega
    have hqsurj : ∀ x : Fin (k+3), ∃ j, j < k+3 ∧ q j = x := by
      intro x
      refine ⟨(σ.symm x - (i0 + 1)).val, (σ.symm x - (i0 + 1)).isLt, ?_⟩
      rw [hq, Fin.cast_val_eq_self, sub_add_cancel, Equiv.apply_symm_apply]
    exact path_to_ham G hO (σ (i0+1)) (σ i0) hab hne q hqinj hqsurj hq0 hqn hqadj
  · push_neg at hex
    exact ⟨σ, fun i => (hσ' i).resolve_right (hex i)⟩

theorem ore_ham (m : ℕ) : ∀ G : SimpleGraph (Fin (k+3)),
    (univ.filter (fun p : Fin (k+3) × Fin (k+3) => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card = m →
    OreCond G → Ham G := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G hm hO
  by_cases hc : ∀ u v, u ≠ v → G.Adj u v
  · refine ⟨1, fun i => ?_⟩
    simp only [Equiv.Perm.one_apply]
    exact hc i (i+1) (fun h => by
      have : (1 : Fin (k+3)) = 0 := by linear_combination (-1 : Fin (k+3)) * h
      exact one_ne_zero this)
  · push_neg at hc
    obtain ⟨u, v, huv, hG⟩ := hc
    have hsub : univ.filter (fun p : Fin (k+3) × Fin (k+3) =>
        p.1 ≠ p.2 ∧ ¬ (addEdge G u v huv).Adj p.1 p.2) ⊆
        univ.filter (fun p : Fin (k+3) × Fin (k+3) => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2) := by
      intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, fun h => hp.2 (Or.inl h)⟩
    have hmem : (u, v) ∈ univ.filter (fun p : Fin (k+3) × Fin (k+3) =>
        p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2) := by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨huv, hG⟩
    have hnmem : (u, v) ∉ univ.filter (fun p : Fin (k+3) × Fin (k+3) =>
        p.1 ≠ p.2 ∧ ¬ (addEdge G u v huv).Adj p.1 p.2) := by
      simp only [mem_filter, mem_univ, true_and, not_and, not_not]
      intro _
      exact Or.inr rfl
    have hlt : (univ.filter (fun p : Fin (k+3) × Fin (k+3) =>
        p.1 ≠ p.2 ∧ ¬ (addEdge G u v huv).Adj p.1 p.2)).card < m := by
      rw [← hm]
      exact card_lt_card ((ssubset_iff_of_subset hsub).2 ⟨(u, v), hmem, hnmem⟩)
    have hO' : OreCond (addEdge G u v huv) := by
      intro x y hxy hna
      have hG' : ¬ G.Adj x y := fun h => hna (Or.inl h)
      have hdeg : ∀ z, deg G z ≤ deg (addEdge G u v huv) z := fun z =>
        card_le_card (fun w hw => by
          simp only [deg, mem_filter, mem_univ, true_and] at hw ⊢
          exact Or.inl hw)
      exact le_trans (hO x y hxy hG') (add_le_add (hdeg x) (hdeg y))
    exact ham_edge G hO u v huv hG (ih _ hlt (addEdge G u v huv) rfl hO')

theorem ore_theorem (G : SimpleGraph (Fin (k+3))) (hO : OreCond G) : Ham G :=
  ore_ham _ G rfl hO

/-- Dirac's theorem: minimum degree at least n/2 (stated as `n ≤ 2 * deg v`) gives a Hamiltonian cycle. -/
theorem dirac (G : SimpleGraph (Fin (k+3))) (hD : ∀ v, k + 3 ≤ 2 * deg G v) : Ham G := by
  apply ore_theorem
  intro u v _ _
  have h1 := hD u
  have h2 := hD v
  omega

end OreThm
