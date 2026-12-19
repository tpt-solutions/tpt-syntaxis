import Mathlib

open Finset

namespace HammingBound

/-- Hamming (sphere-packing) bound for binary codes of length n with error-correction radius t:
if the codewords C ⊆ {0,1}ⁿ are pairwise at Hamming distance ≥ 2t+1, then
|C| · Σ_{i ≤ t} C(n, i) ≤ 2ⁿ. -/
theorem hamming_bound (n t : ℕ) (C : Finset (Fin n → Bool))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t + 1 ≤ hammingDist x y) :
    C.card * ∑ i ∈ range (t + 1), n.choose i ≤ 2 ^ n := by
  classical
  obtain ⟨T, hTdef⟩ : ∃ T : Finset (Finset (Fin n)),
      T = (range (t + 1)).biUnion (fun i => powersetCard i (univ : Finset (Fin n))) := ⟨_, rfl⟩
  -- subsets of size ≤ t, counted by size
  have hTcard : T.card = ∑ i ∈ range (t + 1), n.choose i := by
    rw [hTdef, card_biUnion]
    · refine sum_congr rfl (fun i _ => ?_)
      rw [card_powersetCard, card_univ, Fintype.card_fin]
    · intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro A hi hj
      rw [mem_powersetCard] at hi hj
      exact hij (hi.2.symm.trans hj.2)
  -- flipping the coordinates in D turns x into a word at distance |D|
  have hgD : ∀ (x : Fin n → Bool) (D : Finset (Fin n)),
      univ.filter (fun i => x i ≠ (fun j => if j ∈ D then !(x j) else x j) i) = D := by
    intro x D
    ext j
    by_cases hj : j ∈ D <;> cases hx : x j <;> simp [hj, hx]
  -- a word is recovered from its difference set
  have hinv : ∀ (x w : Fin n → Bool),
      (fun j => if j ∈ univ.filter (fun i => x i ≠ w i) then !(x j) else x j) = w := by
    intro x w
    funext j
    by_cases hj : x j = w j
    · simp [hj]
    · have hwj : w j = !(x j) := by
        cases hx : x j <;> cases hw : w j <;> simp_all
      simp [hj, hwj]
  have hBeq : ∀ x : Fin n → Bool,
      (univ.filter (fun w => hammingDist x w ≤ t)).card = T.card := by
    intro x
    apply le_antisymm
    · refine card_le_card_of_injOn (fun w => univ.filter (fun i => x i ≠ w i)) ?_ ?_
      · intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw
        rw [hTdef]
        simp only [mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
        refine ⟨_, ?_, rfl⟩
        unfold hammingDist at hw
        omega
      · intro w₁ _ w₂ _ h
        have h' : univ.filter (fun i => x i ≠ w₁ i) = univ.filter (fun i => x i ≠ w₂ i) := h
        calc w₁ = (fun j => if j ∈ univ.filter (fun i => x i ≠ w₁ i) then !(x j) else x j) :=
              (hinv x w₁).symm
          _ = (fun j => if j ∈ univ.filter (fun i => x i ≠ w₂ i) then !(x j) else x j) := by
              rw [h']
          _ = w₂ := hinv x w₂
    · refine card_le_card_of_injOn (fun D => fun j => if j ∈ D then !(x j) else x j) ?_ ?_
      · intro D hD
        rw [hTdef] at hD
        simp only [mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and] at hD
        obtain ⟨a, ha, hDa⟩ := hD
        simp only [mem_filter, mem_univ, true_and]
        unfold hammingDist
        rw [hgD x D, hDa]
        omega
      · intro D₁ _ D₂ _ h
        have h' : (fun j => if j ∈ D₁ then !(x j) else x j) =
            (fun j => if j ∈ D₂ then !(x j) else x j) := h
        ext j
        have := congrFun h' j
        simp only at this
        constructor <;> intro hj <;> by_contra hn <;> simp only [hj, hn, if_true, if_false] at this <;>
          cases x j <;> simp at this
  have hdisj : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      Disjoint (univ.filter (fun w => hammingDist x w ≤ t))
        (univ.filter (fun w => hammingDist y w ≤ t)) := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro w hwx hwy
    simp only [mem_filter, mem_univ, true_and] at hwx hwy
    have h1 := hC x hx y hy hxy
    have h2 := hammingDist_triangle x w y
    rw [hammingDist_comm w y] at h2
    omega
  have hcover : (C.biUnion (fun x => univ.filter (fun w => hammingDist x w ≤ t))).card ≤ 2 ^ n := by
    have := card_le_univ (C.biUnion (fun x => univ.filter (fun w => hammingDist x w ≤ t)))
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
  rw [card_biUnion hdisj] at hcover
  have hsum : ∑ x ∈ C, (univ.filter (fun w => hammingDist x w ≤ t)).card
      = C.card * T.card := by
    rw [sum_congr rfl (fun x _ => hBeq x), sum_const, smul_eq_mul]
  rw [← hTcard, ← hsum]
  exact hcover

end HammingBound
