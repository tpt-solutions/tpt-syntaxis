import Mathlib

open Finset Finset.Colex
open scoped symmDiff

namespace EKR

def Eset (m s : ℕ) : Finset (Fin (m+1)) :=
  insert (Fin.last m) (univ.filter (fun i : Fin (m+1) => (i : ℕ) < s - 1))

lemma mem_Eset {m s : ℕ} {x : Fin (m+1)} :
    x ∈ Eset m s ↔ x = Fin.last m ∨ (x : ℕ) < s - 1 := by
  simp [Eset]

lemma card_val_lt (m j : ℕ) (hj : j ≤ m+1) :
    (univ.filter (fun i : Fin (m+1) => (i : ℕ) < j)).card = j := by
  have h : (univ.filter (fun i : Fin (m+1) => (i : ℕ) < j)).map Fin.valEmbedding
      = range j := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      exact ⟨⟨x, by omega⟩, hx, rfl⟩
  have h2 := congrArg card h
  rw [card_map, card_range] at h2
  exact h2

lemma card_Eset (m s : ℕ) (hs : 1 ≤ s) (hsm : s ≤ m) : (Eset m s).card = s := by
  unfold Eset
  rw [card_insert_of_not_mem]
  · rw [card_val_lt m (s-1) (by omega)]
    omega
  · intro h
    simp only [mem_filter, mem_univ, true_and, Fin.val_last] at h
    omega

lemma le_Eset (m s : ℕ) (t : Finset (Fin (m+1))) (ht : t ⊆ univ.erase (Fin.last m)) :
    toColex t ≤ toColex (Eset m s) := by
  rw [toColex_le_toColex]
  intro a _ _
  exact ⟨Fin.last m, mem_insert_self _ _, fun h => (mem_erase.1 (ht h)).1 rfl,
    Fin.le_last a⟩

lemma eq_Eset_of (m s : ℕ) (hs : 1 ≤ s) (hsm : s ≤ m) (t : Finset (Fin (m+1)))
    (hcard : t.card = s) (hlt : toColex t ≤ toColex (Eset m s))
    (hlast : Fin.last m ∈ t) : t = Eset m s := by
  have hEc := card_Eset m s hs hsm
  by_contra hne
  have hsub : ¬ t ⊆ Eset m s := fun h => hne (eq_of_subset_of_card_le h (by omega))
  obtain ⟨x, hxt, hxE⟩ := not_subset.1 hsub
  have hd := toColex_le_toColex_iff_max'_mem.1 hlt hne
  obtain ⟨d, hd_def⟩ : ∃ d, d = (t ∆ Eset m s).max' (symmDiff_nonempty.2 hne) := ⟨_, rfl⟩
  have hdsd : d ∈ t ∆ Eset m s := by rw [hd_def]; exact max'_mem _ _
  have hdE : d ∈ Eset m s := by rw [hd_def]; convert hd
  have hdlast : d ≠ Fin.last m := by
    intro h
    rw [mem_symmDiff] at hdsd
    rcases hdsd with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2 hdE
    · exact h2 (by rw [h]; exact hlast)
  have hxd : x ≤ d := by
    rw [hd_def]
    exact le_max' _ _ (mem_symmDiff.2 (Or.inl ⟨hxt, hxE⟩))
  have hdlt : (d : ℕ) < s - 1 := by
    rcases mem_Eset.1 hdE with h | h
    · exact absurd h hdlast
    · exact h
  have hxlt : x < d := lt_of_le_of_ne hxd (fun h => hxE (h ▸ hdE))
  have hxv : (x : ℕ) < (d : ℕ) := Fin.lt_def.1 hxlt
  exact hxE (mem_Eset.2 (Or.inr (by omega)))

lemma shadow_lower (m k s : ℕ) (hk : 1 ≤ k) (hs : s + k = m + 1) (hks : k ≤ s)
    (G : Finset (Finset (Fin (m+1))))
    (hG : (G : Set (Finset (Fin (m+1)))).Sized s)
    (hGc : m.choose s + 1 ≤ G.card) :
    m.choose k + 1 ≤ (shadow^[s - k] G).card := by
  have hs1 : 1 ≤ s := by omega
  have hsm : s ≤ m := by omega
  have hEc := card_Eset m s hs1 hsm
  have hCsz : IsInitSeg (initSeg (Eset m s)) s := by
    have h := isInitSeg_initSeg (s := Eset m s)
    rwa [hEc] at h
  have hCc : (initSeg (Eset m s)).card ≤ m.choose s + 1 := by
    have hsub : initSeg (Eset m s) ⊆ insert (Eset m s) (powersetCard s (univ.erase (Fin.last m))) := by
      intro t ht
      rw [mem_initSeg] at ht
      obtain ⟨hc, hlt⟩ := ht
      by_cases hl : Fin.last m ∈ t
      · rw [eq_Eset_of m s hs1 hsm t (by rw [← hc]; exact hEc) hlt hl]
        exact mem_insert_self _ _
      · apply mem_insert_of_mem
        rw [mem_powersetCard]
        exact ⟨fun x hx => mem_erase.2 ⟨fun h => hl (h ▸ hx), mem_univ _⟩, by rw [← hc]; exact hEc⟩
    calc (initSeg (Eset m s)).card
        ≤ (insert (Eset m s) (powersetCard s (univ.erase (Fin.last m)))).card := card_le_card hsub
      _ ≤ (powersetCard s (univ.erase (Fin.last m))).card + 1 := card_insert_le _ _
      _ = m.choose s + 1 := by
        rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        simp
  have hmemC : ∀ t : Finset (Fin (m+1)), t ⊆ univ.erase (Fin.last m) → t.card = s →
      t ∈ initSeg (Eset m s) := by
    intro t ht hc
    rw [mem_initSeg]
    exact ⟨by rw [hEc, hc], le_Eset m s t ht⟩
  have hS1 : powersetCard k (univ.erase (Fin.last m)) ⊆ shadow^[s - k] (initSeg (Eset m s)) := by
    intro T hT
    rw [mem_powersetCard] at hT
    obtain ⟨hTsub, hTc⟩ := hT
    have hav : s - k ≤ ((univ.erase (Fin.last m)) \ T).card := by
      rw [card_sdiff hTsub, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨U, hUsub, hUc⟩ := exists_subset_card_eq hav
    have hdisj : Disjoint T U := disjoint_of_subset_right hUsub disjoint_sdiff
    have hUT : U ⊆ univ.erase (Fin.last m) := hUsub.trans sdiff_subset
    have hSsub : T ∪ U ⊆ univ.erase (Fin.last m) := union_subset hTsub hUT
    have hSc : (T ∪ U).card = s := by
      rw [card_union_of_disjoint hdisj]
      omega
    rw [mem_shadow_iterate_iff_exists_sdiff]
    refine ⟨T ∪ U, hmemC _ hSsub hSc, subset_union_left, ?_⟩
    rw [union_sdiff_cancel_left hdisj]
    exact hUc
  have hlastE : Fin.last m ∈ Eset m s := mem_insert_self _ _
  have hWbound : k - 1 ≤ ((Eset m s).erase (Fin.last m)).card := by
    rw [card_erase_of_mem hlastE, hEc]; omega
  obtain ⟨W, hWsub, hWc⟩ := exists_subset_card_eq hWbound
  have hlastW : Fin.last m ∉ W := fun h => (mem_erase.1 (hWsub h)).1 rfl
  have hT0c : (insert (Fin.last m) W).card = k := by
    rw [card_insert_of_not_mem hlastW]
    omega
  have hT0sub : insert (Fin.last m) W ⊆ Eset m s :=
    insert_subset hlastE (hWsub.trans (erase_subset _ _))
  have hT0mem : insert (Fin.last m) W ∈ shadow^[s - k] (initSeg (Eset m s)) := by
    rw [mem_shadow_iterate_iff_exists_sdiff]
    refine ⟨Eset m s, mem_initSeg_self, hT0sub, ?_⟩
    rw [card_sdiff hT0sub, hEc, hT0c]
  have hnot : insert (Fin.last m) W ∉ powersetCard k (univ.erase (Fin.last m)) := by
    intro h
    rw [mem_powersetCard] at h
    exact (mem_erase.1 (h.1 (mem_insert_self _ _))).1 rfl
  have hsub2 : insert (insert (Fin.last m) W) (powersetCard k (univ.erase (Fin.last m)))
      ⊆ shadow^[s - k] (initSeg (Eset m s)) :=
    insert_subset hT0mem hS1
  have hcardS : (powersetCard k (univ.erase (Fin.last m))).card = m.choose k := by
    rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    simp
  have hlow : m.choose k + 1 ≤ (shadow^[s - k] (initSeg (Eset m s))).card := by
    calc m.choose k + 1 = (powersetCard k (univ.erase (Fin.last m))).card + 1 := by rw [hcardS]
      _ = (insert (insert (Fin.last m) W) (powersetCard k (univ.erase (Fin.last m)))).card :=
          (card_insert_of_not_mem hnot).symm
      _ ≤ _ := card_le_card hsub2
  have hKK := Finset.iterated_kk (k := s - k) hG (le_trans hCc hGc) hCsz
  refine le_trans hlow ?_
  convert hKK

theorem ekr (m k : ℕ) (hk : 1 ≤ k) (hkn : 2 * k ≤ m + 1)
    (F : Finset (Finset (Fin (m+1))))
    (hF : ∀ A ∈ F, A.card = k) (hint : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) :
    F.card ≤ m.choose (k - 1) := by
  by_contra hcon
  push_neg at hcon
  have hs : (m + 1 - k) + k = m + 1 := by omega
  have hks : k ≤ m + 1 - k := by omega
  have hGinj : Set.InjOn (fun A : Finset (Fin (m+1)) => Aᶜ) F :=
    fun A _ B _ h => compl_injective h
  have hGc : (F.image (fun A : Finset (Fin (m+1)) => Aᶜ)).card = F.card :=
    card_image_of_injOn hGinj
  have hGsz : ((F.image (fun A : Finset (Fin (m+1)) => Aᶜ) : Finset (Finset (Fin (m+1))))
      : Set (Finset (Fin (m+1)))).Sized (m + 1 - k) := by
    intro X hX
    obtain ⟨A, hA, rfl⟩ := mem_image.1 (mem_coe.1 hX)
    rw [card_compl, Fintype.card_fin, hF A hA]
  have hch : m.choose (m + 1 - k) = m.choose (k - 1) := by
    rw [show m + 1 - k = m - (k - 1) by omega]
    exact Nat.choose_symm (by omega)
  have hGc' : m.choose (m + 1 - k) + 1 ≤ (F.image (fun A : Finset (Fin (m+1)) => Aᶜ)).card := by
    rw [hGc, hch]
    omega
  have hlow := shadow_lower m k (m + 1 - k) hk hs hks _ hGsz hGc'
  set G := F.image (fun A : Finset (Fin (m+1)) => Aᶜ)
  set D := shadow^[m + 1 - k - k] G with hDdef
  have hDdisj : ∀ B ∈ F, B ∉ D := by
    intro B hB hBD
    rw [hDdef, mem_shadow_iterate_iff_exists_sdiff] at hBD
    obtain ⟨S, hS, hBS, _⟩ := hBD
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hS
    obtain ⟨x, hx⟩ := hint A hA B hB
    rw [mem_inter] at hx
    exact (mem_compl.1 (hBS hx.2)) hx.1
  have hDsz : (D : Set (Finset (Fin (m+1)))).Sized k := by
    have h : (D : Set (Finset (Fin (m+1)))).Sized (m + 1 - k - (m + 1 - k - k)) :=
      hGsz.shadow_iterate
    rwa [show m + 1 - k - (m + 1 - k - k) = k by omega] at h
  have hsub : F ∪ D ⊆ powersetCard k univ := by
    intro X hX
    rw [mem_union] at hX
    rw [mem_powersetCard]
    rcases hX with h | h
    · exact ⟨subset_univ _, hF X h⟩
    · exact ⟨subset_univ _, hDsz (mem_coe.2 h)⟩
  have hdisj : Disjoint F D := disjoint_left.2 (fun X hXF hXD => hDdisj X hXF hXD)
  have hcardle : F.card + D.card ≤ (m + 1).choose k := by
    have h := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_powersetCard, card_univ, Fintype.card_fin] at h
    exact h
  have hpascal : (m + 1).choose k = m.choose (k - 1) + m.choose k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.choose_succ_succ]
  omega

end EKR
