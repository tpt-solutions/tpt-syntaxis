import Mathlib

open Finset

namespace GaleRyser

theorem exists_top {κ : Type*} [Fintype κ] [DecidableEq κ] (c : κ → ℕ) (p : ℕ)
    (hp : p ≤ (univ.filter (fun j => 1 ≤ c j)).card) :
    ∃ T : Finset κ, T.card = p ∧ (∀ j ∈ T, 1 ≤ c j) ∧ ∀ j ∈ T, ∀ l ∉ T, c l ≤ c j := by
  obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hp
  have hne : (powersetCard p (univ.filter (fun j => 1 ≤ c j))).Nonempty :=
    ⟨U, mem_powersetCard.mpr ⟨hU, hUc⟩⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image _ (fun T => ∑ j ∈ T, c j) hne
  rw [mem_powersetCard] at hT
  obtain ⟨hTsub, hTcard⟩ := hT
  have hpos : ∀ j ∈ T, 1 ≤ c j := fun j hj => by
    have := hTsub hj
    simpa using this
  refine ⟨T, hTcard, hpos, ?_⟩
  intro j hj l hl
  by_contra hlt
  push_neg at hlt
  have hl1 : 1 ≤ c l := le_trans (hpos j hj) hlt.le
  have hsub : insert l (T.erase j) ⊆ univ.filter (fun j => 1 ≤ c j) := by
    intro x hx
    rw [mem_insert] at hx
    simp only [mem_filter, mem_univ, true_and]
    rcases hx with rfl | hx
    · exact hl1
    · exact hpos x (mem_of_mem_erase hx)
  have hcard : (insert l (T.erase j)).card = p := by
    rw [card_insert_of_not_mem (fun h => hl (mem_of_mem_erase h)), card_erase_of_mem hj, hTcard]
    have := Finset.card_pos.mpr ⟨j, hj⟩
    omega
  have hmem : insert l (T.erase j) ∈ powersetCard p (univ.filter (fun j => 1 ≤ c j)) :=
    mem_powersetCard.mpr ⟨hsub, hcard⟩
  have hle := hmax _ hmem
  have hsum1 := sum_erase_add T c hj
  have hsum2 := sum_insert (s := T.erase j) (f := c) (a := l) (fun h => hl (mem_of_mem_erase h))
  omega

theorem aux {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (r : ι → ℕ) :
    ∀ (n : ℕ) (R : Finset ι) (c : κ → ℕ), R.card = n →
    (∀ S ⊆ R, ∑ i ∈ S, r i ≤ ∑ j, min (c j) S.card) → ∑ i ∈ R, r i = ∑ j, c j →
    ∃ A : ι → κ → Bool, (∀ i ∈ R, (univ.filter (fun j => A i j)).card = r i) ∧
      ∀ j, (R.filter (fun i => A i j)).card = c j := by
  intro n
  induction n with
  | zero =>
    intro R c hR _ hsum
    rw [card_eq_zero] at hR
    subst hR
    have hc : ∀ j, c j = 0 := by
      intro j
      have h0 : ∑ j, c j = 0 := by simp at hsum; omega
      exact (Finset.sum_eq_zero_iff.mp h0) j (mem_univ j)
    refine ⟨fun _ _ => false, by simp, fun j => ?_⟩
    simp [hc j]
  | succ n ih =>
    intro R c hR hcond hsum
    have hRne : R.Nonempty := by rw [← card_pos]; omega
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image R r hRne
    have hsing : r i0 ≤ (univ.filter (fun j => 1 ≤ c j)).card := by
      have h1 := hcond {i0} (singleton_subset_iff.mpr hi0)
      rw [sum_singleton, card_singleton] at h1
      have h2 : ∑ j, min (c j) 1 = (univ.filter (fun j => 1 ≤ c j)).card := by
        rw [card_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases h : 1 ≤ c j
        · simp [h]
        · simp only [h, if_false]; omega
      omega
    obtain ⟨T, hTcard, hTpos, hTex⟩ := exists_top c (r i0) hsing
    set c' : κ → ℕ := fun j => c j - (if j ∈ T then 1 else 0) with hc'
    have hc'sub : ∀ j, c' j + (if j ∈ T then 1 else 0) = c j := by
      intro j
      by_cases h : j ∈ T
      · have := hTpos j h
        simp only [hc', if_pos h]
        omega
      · simp only [hc', if_neg h]
        omega
    have hR'card : (R.erase i0).card = n := by rw [card_erase_of_mem hi0]; omega
    have hsumT : ∑ j, (if j ∈ T then 1 else 0) = r i0 := by
      have hf : (univ.filter (fun j => j ∈ T)) = T := by
        ext j
        simp
      rw [sum_boole, hf, hTcard]
      simp
    have hcond' : ∀ S ⊆ R.erase i0, ∑ i ∈ S, r i ≤ ∑ j, min (c' j) S.card := by
      intro S hS
      have hi0S : i0 ∉ S := fun h => by
        have := hS h
        rw [mem_erase] at this
        exact this.1 rfl
      have hS' : insert i0 S ⊆ R := by
        intro x hx
        rw [mem_insert] at hx
        rcases hx with rfl | hx
        · exact hi0
        · exact mem_of_mem_erase (hS hx)
      have h1 := hcond (insert i0 S) hS'
      rw [sum_insert hi0S, card_insert_of_not_mem hi0S] at h1
      have hSr : ∑ i ∈ S, r i ≤ S.card * r i0 := by
        have := sum_le_card_nsmul S r (r i0)
          (fun i hi => hmax i (mem_of_mem_erase (hS hi)))
        simpa [smul_eq_mul] using this
      by_cases hB : ∃ l, l ∉ T ∧ S.card + 1 ≤ c l
      · obtain ⟨l, hlT, hl⟩ := hB
        have hTs : ∑ j ∈ T, min (c' j) S.card = T.card * S.card := by
          rw [sum_congr rfl (g := fun _ => S.card)]
          · simp
          · intro j hj
            have h2 := hTex j hj l hlT
            have h3 := hTpos j hj
            simp only [hc', if_pos hj]
            rw [min_eq_right]
            omega
        have hle : ∑ j ∈ T, min (c' j) S.card ≤ ∑ j, min (c' j) S.card :=
          sum_le_sum_of_subset (subset_univ T)
        rw [hTcard] at hTs
        nlinarith
      · push_neg at hB
        have hpt : ∀ j, min (c j) (S.card + 1) = min (c' j) S.card + (if j ∈ T then 1 else 0) := by
          intro j
          by_cases hj : j ∈ T
          · have h3 := hTpos j hj
            simp only [hc', if_pos hj]
            simp only [min_def]
            split_ifs <;> omega
          · have h3 := hB j hj
            simp only [hc', if_neg hj]
            simp only [min_def]
            split_ifs <;> omega
        have hsplit : ∑ j, min (c j) (S.card + 1) = ∑ j, min (c' j) S.card + r i0 := by
          rw [sum_congr rfl (fun j _ => hpt j), sum_add_distrib, hsumT]
        omega
    have hsum' : ∑ i ∈ R.erase i0, r i = ∑ j, c' j := by
      have e1 := add_sum_erase R r hi0
      have e2 : ∑ j, c j = ∑ j, c' j + ∑ j, (if j ∈ T then 1 else 0) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => (hc'sub j).symm
      rw [hsumT] at e2
      omega
    obtain ⟨A', hA'row, hA'col⟩ := ih (R.erase i0) c' hR'card hcond' hsum'
    refine ⟨fun i j => if i = i0 then decide (j ∈ T) else A' i j, ?_, ?_⟩
    · intro i hi
      by_cases h : i = i0
      · subst h
        simp only [if_true]
        rw [← hTcard]
        congr 1
        ext j
        simp
      · simp only [h, if_false]
        exact hA'row i (mem_erase.mpr ⟨h, hi⟩)
    · intro j
      rw [card_filter, ← add_sum_erase R _ hi0]
      simp only [if_true]
      have hrest : ∑ i ∈ R.erase i0, (if (if i = i0 then decide (j ∈ T) else A' i j) = true then 1 else 0)
          = (((R.erase i0).filter (fun i => A' i j))).card := by
        rw [card_filter]
        refine sum_congr rfl fun i hi => ?_
        have hne : i ≠ i0 := (mem_erase.mp hi).1
        simp [hne]
      rw [hrest, hA'col j]
      have := hc'sub j
      by_cases hj : j ∈ T
      · simp [hj] at this ⊢
        omega
      · simp [hj] at this ⊢
        omega

theorem gale_ryser {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (r : ι → ℕ) (c : κ → ℕ) :
    (∃ A : ι → κ → Bool, (∀ i, (univ.filter (fun j => A i j)).card = r i) ∧
      ∀ j, (univ.filter (fun i => A i j)).card = c j) ↔
    (∑ i, r i = ∑ j, c j ∧ ∀ S : Finset ι, ∑ i ∈ S, r i ≤ ∑ j, min (c j) S.card) := by
  constructor
  · rintro ⟨A, hrow, hcol⟩
    have hcount : ∀ S : Finset ι, ∑ i ∈ S, r i = ∑ j, (S.filter (fun i => A i j)).card := by
      intro S
      simp only [← hrow, card_filter]
      exact sum_comm
    refine ⟨?_, ?_⟩
    · have h := hcount univ
      rw [sum_congr rfl (fun j _ => hcol j)] at h
      exact h
    · intro S
      rw [hcount S]
      refine sum_le_sum fun j _ => le_min ?_ (card_filter_le _ _)
      rw [← hcol j]
      exact card_le_card (fun i hi => by
        simp only [mem_filter] at hi ⊢
        exact ⟨mem_univ _, hi.2⟩)
  · rintro ⟨hsum, hcond⟩
    obtain ⟨A, hA, hcolA⟩ := aux r univ.card univ c rfl (fun S _ => hcond S) hsum
    exact ⟨A, fun i => hA i (mem_univ i), hcolA⟩

end GaleRyser
