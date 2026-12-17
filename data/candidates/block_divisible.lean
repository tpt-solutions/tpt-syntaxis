import Mathlib

-- C12: Among any n integers a_0, …, a_{n-1}, some nonempty consecutive block sums to a multiple
-- of n. Proof: the n+1 prefix sums take at most n residues mod n, so two agree; their difference
-- is the block sum. exact? finds no Mathlib proof of the statement below.

theorem consecutive_block_divisible (n : ℕ) (hn : 0 < n) (a : ℕ → ℤ) :
    ∃ i j, i < j ∧ j ≤ n ∧ (n : ℤ) ∣ ∑ k ∈ Finset.Ico i j, a k := by
  classical
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnpos : (0 : ℤ) < n := by exact_mod_cast hn
  let S : ℕ → ℤ := fun k => ∑ t ∈ Finset.range k, a t
  let g : ℕ → ℕ := fun k => (S k % (n : ℤ)).toNat
  have hmaps : ∀ k ∈ Finset.range (n + 1), g k ∈ Finset.range n := by
    intro k _
    have h0 : 0 ≤ S k % (n : ℤ) := Int.emod_nonneg _ hnz
    have hlt : S k % (n : ℤ) < n := Int.emod_lt_of_pos _ hnpos
    rw [Finset.mem_range]
    show (S k % (n : ℤ)).toNat < n
    have ht := Int.toNat_of_nonneg h0
    omega
  have hcard : (Finset.range n).card < (Finset.range (n + 1)).card := by
    simp
  obtain ⟨x, hx, y, hy, hxy, hgxy⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hx' : x < n + 1 := Finset.mem_range.1 hx
  have hy' : y < n + 1 := Finset.mem_range.1 hy
  have key : ∀ i j, i < j → j < n + 1 → g i = g j →
      ∃ i j, i < j ∧ j ≤ n ∧ (n : ℤ) ∣ ∑ k ∈ Finset.Ico i j, a k := by
    intro i j hij hj hg
    refine ⟨i, j, hij, by omega, ?_⟩
    have hi0 : 0 ≤ S i % (n : ℤ) := Int.emod_nonneg _ hnz
    have hj0 : 0 ≤ S j % (n : ℤ) := Int.emod_nonneg _ hnz
    have hmod : S i % (n : ℤ) = S j % (n : ℤ) := by
      have h := congrArg (fun z : ℕ => (z : ℤ)) hg
      simp only [g] at h
      rwa [Int.toNat_of_nonneg hi0, Int.toNat_of_nonneg hj0] at h
    have hdiv : (n : ℤ) ∣ S j - S i := Int.ModEq.dvd hmod
    have hsum : ∑ k ∈ Finset.Ico i j, a k = S j - S i := by
      simp only [S]
      rw [Finset.sum_Ico_eq_sub _ hij.le]
    rw [hsum]
    exact hdiv
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y h hy' hgxy
  · exact key y x h hx' hgxy.symm
