import Mathlib

open Finset Nat

namespace Sunflower

/-- Erdős–Rado sunflower lemma. If F is a family of k-element sets with more than
k!·(p−1)^k members, then F contains a sunflower with p petals: p members whose pairwise
intersections are all equal to one common core C. -/
theorem sunflower_lemma {α : Type*} [DecidableEq α] (p k : ℕ) :
    ∀ F : Finset (Finset α), (∀ s ∈ F, s.card = k) → k ! * (p - 1) ^ k < F.card →
      ∃ S ⊆ F, S.card = p ∧ ∃ C : Finset α, ∀ s ∈ S, ∀ t ∈ S, s ≠ t → s ∩ t = C := by
  induction k with
  | zero =>
    intro F hF hcard
    exfalso
    have hle : F.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.card_eq_zero.mp (hF a ha), Finset.card_eq_zero.mp (hF b hb)]
    simp at hcard
    omega
  | succ k ih =>
    intro F hF hcard
    -- a maximal pairwise-disjoint subfamily M of F
    let PD : Finset (Finset α) → Prop := fun M => ∀ s ∈ M, ∀ t ∈ M, s ≠ t → Disjoint s t
    obtain ⟨M, hM, hmax⟩ := Finset.exists_maximal (F.powerset.filter PD) ⟨∅, by simp [PD]⟩
    have hMF : M ⊆ F := mem_powerset.mp (mem_filter.mp hM).1
    have hMdisj : PD M := (mem_filter.mp hM).2
    have hcovM : ∀ s ∈ F, ∃ t ∈ M, ¬ Disjoint s t := by
      intro s hs
      by_contra hcon
      push_neg at hcon
      by_cases hsM : s ∈ M
      · have h0 := hcon s hsM
        rw [Finset.disjoint_self_iff_empty] at h0
        have := hF s hs
        rw [h0, Finset.card_empty] at this
        omega
      · have hins : insert s M ∈ F.powerset.filter PD := by
          rw [mem_filter, mem_powerset]
          refine ⟨insert_subset hs hMF, ?_⟩
          intro a ha b hb hab
          rcases mem_insert.mp ha with h1 | h1 <;> rcases mem_insert.mp hb with h2 | h2
          · exact absurd (h1.trans h2.symm) hab
          · rw [h1]; exact hcon b h2
          · rw [h2]; exact (hcon a h1).symm
          · exact hMdisj a h1 b h2 hab
        exact hmax _ hins (ssubset_insert hsM)
    by_cases hMp : p ≤ M.card
    · -- p pairwise disjoint members: a sunflower with empty core
      obtain ⟨S, hSM, hScard⟩ := Finset.exists_subset_card_eq hMp
      refine ⟨S, hSM.trans hMF, hScard, ∅, fun s hs t ht hst => ?_⟩
      exact Finset.disjoint_iff_inter_eq_empty.mp (hMdisj s (hSM hs) t (hSM ht) hst)
    push_neg at hMp
    -- the union U of M has at most (k+1)(p−1) elements, and meets every member of F
    let U : Finset α := M.biUnion id
    have hU : U.card ≤ (k + 1) * (p - 1) := by
      have h1 : U.card ≤ ∑ s ∈ M, s.card := card_biUnion_le
      have h2 : ∑ s ∈ M, s.card = ∑ s ∈ M, (k + 1) :=
        sum_congr rfl (fun s hs => hF s (hMF hs))
      rw [h2, sum_const, smul_eq_mul] at h1
      have hM' : M.card ≤ p - 1 := by omega
      calc U.card ≤ M.card * (k + 1) := h1
        _ ≤ (p - 1) * (k + 1) := Nat.mul_le_mul_right _ hM'
        _ = (k + 1) * (p - 1) := mul_comm _ _
    have hcov : F ⊆ U.biUnion (fun x => F.filter (fun s => x ∈ s)) := by
      intro s hs
      obtain ⟨t, htM, hnd⟩ := hcovM s hs
      obtain ⟨x, hxs, hxt⟩ := Finset.not_disjoint_iff.mp hnd
      rw [mem_biUnion]
      exact ⟨x, mem_biUnion.mpr ⟨t, htM, hxt⟩, mem_filter.mpr ⟨hs, hxs⟩⟩
    have hcard_le : F.card ≤ ∑ x ∈ U, (F.filter (fun s => x ∈ s)).card :=
      (card_le_card hcov).trans card_biUnion_le
    -- pigeonhole: some kernel element lies in many members
    obtain ⟨x, hxU, hxcard⟩ :
        ∃ x ∈ U, k ! * (p - 1) ^ k < (F.filter (fun s => x ∈ s)).card := by
      by_contra hcon
      push_neg at hcon
      have hbound : ∑ x ∈ U, (F.filter (fun s => x ∈ s)).card ≤ ∑ x ∈ U, k ! * (p - 1) ^ k :=
        sum_le_sum hcon
      rw [sum_const, smul_eq_mul] at hbound
      have hfact : (k + 1)! * (p - 1) ^ (k + 1) = ((k + 1) * (p - 1)) * (k ! * (p - 1) ^ k) := by
        rw [Nat.factorial_succ, pow_succ]
        ring
      have hmul : U.card * (k ! * (p - 1) ^ k) ≤ ((k + 1) * (p - 1)) * (k ! * (p - 1) ^ k) :=
        Nat.mul_le_mul_right _ hU
      rw [hfact] at hcard
      linarith
    obtain ⟨Fx, hFxdef⟩ : ∃ Fx : Finset (Finset α), Fx = F.filter (fun s => x ∈ s) := ⟨_, rfl⟩
    rw [← hFxdef] at hxcard
    have hxFx : ∀ s ∈ Fx, s ∈ F ∧ x ∈ s := by
      intro s hs
      rw [hFxdef, mem_filter] at hs
      exact hs
    -- remove the kernel element x: a family of k-sets
    let G : Finset (Finset α) := Fx.image (fun s => s.erase x)
    have hinj : Set.InjOn (fun s => s.erase x) (Fx : Set (Finset α)) := by
      intro s hs t ht hst
      simp only [Finset.mem_coe] at hs ht
      simp only at hst
      calc s = insert x (s.erase x) := (insert_erase (hxFx s hs).2).symm
        _ = insert x (t.erase x) := by rw [hst]
        _ = t := insert_erase (hxFx t ht).2
    have hGcard : G.card = Fx.card := Finset.card_image_of_injOn hinj
    have hGsize : ∀ g ∈ G, g.card = k := by
      intro g hg
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hg
      rw [card_erase_of_mem (hxFx s hs).2, hF s (hxFx s hs).1]
      simp
    obtain ⟨S', hS'G, hS'card, C', hC'⟩ := ih G hGsize (by rw [hGcard]; exact hxcard)
    have hxg : ∀ g ∈ G, x ∉ g := by
      intro g hg
      obtain ⟨s, _, rfl⟩ := mem_image.mp hg
      exact not_mem_erase x s
    -- put x back into the petals
    have hTF : S'.image (fun g => insert x g) ⊆ F := by
      intro t ht
      obtain ⟨g, hg, rfl⟩ := mem_image.mp ht
      obtain ⟨s, hs, hsg⟩ := mem_image.mp (hS'G hg)
      rw [← hsg, insert_erase (hxFx s hs).2]
      exact (hxFx s hs).1
    have hTinj : Set.InjOn (fun g => insert x g) (S' : Set (Finset α)) := by
      intro g hg h hh hgh
      simp only at hgh
      calc g = (insert x g).erase x := (erase_insert (hxg g (hS'G hg))).symm
        _ = (insert x h).erase x := by rw [hgh]
        _ = h := erase_insert (hxg h (hS'G hh))
    have hTcard : (S'.image (fun g => insert x g)).card = p := by
      rw [Finset.card_image_of_injOn hTinj, hS'card]
    refine ⟨S'.image (fun g => insert x g), hTF, hTcard, insert x C', ?_⟩
    intro s hs t ht hst
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hs
    obtain ⟨h, hh, rfl⟩ := mem_image.mp ht
    have hgh : g ≠ h := fun e => hst (by rw [e])
    have hint : ∀ g h : Finset α, x ∉ g → x ∉ h →
        insert x g ∩ insert x h = insert x (g ∩ h) := by
      intro g h hg hh
      ext y
      by_cases hy : y = x
      · subst hy
        simp
      · simp [hy]
    rw [hint g h (hxg g (hS'G hg)) (hxg h (hS'G hh)), hC' g hg h hh hgh]

end Sunflower
