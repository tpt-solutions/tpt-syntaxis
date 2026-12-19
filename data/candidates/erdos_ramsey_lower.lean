import Mathlib

open Finset Classical

namespace ErdosLower

variable {N : ℕ}

abbrev PN (N : ℕ) : Finset (Finset (Fin N)) := powersetCard 2 univ

abbrev PS (S : Finset (Fin N)) : Finset (Finset (Fin N)) := powersetCard 2 S

/-- A 2-colouring of the pairs of `Fin N`. -/
abbrev Col (N : ℕ) := {e // e ∈ PN N} → Bool

/-- The colouring is constant on the pairs inside `S`. -/
def IsMonoOn (S : Finset (Fin N)) (f : Col N) : Prop :=
  ∀ e e' : {x // x ∈ PN N}, e.1 ∈ PS S → e'.1 ∈ PS S → f e = f e'

lemma PS_sub (S : Finset (Fin N)) : PS S ⊆ PN N :=
  powersetCard_mono (subset_univ S)

noncomputable def badS (S : Finset (Fin N)) : Finset (Col N) :=
  univ.filter (IsMonoOn S)

lemma card_badS (k : ℕ) (S : Finset (Fin N)) (hk : 2 ≤ k) (hS : S.card = k) :
    (badS S).card ≤ 2 * 2 ^ ((PN N).card - (PS S).card) := by
  let g : Bool × ((PN N \ PS S : Finset (Finset (Fin N))) → Bool) → Col N :=
    fun x e => if hm : e.1 ∈ PS S then x.1 else x.2 ⟨e.1, mem_sdiff.2 ⟨e.2, hm⟩⟩
  have hsub : badS S ⊆ univ.image g := by
    intro f hf
    simp only [badS, mem_filter, mem_univ, true_and] at hf
    obtain ⟨T, hTS, hTc⟩ := exists_subset_card_eq (show 2 ≤ S.card by omega)
    have hT : T ∈ PS S := mem_powersetCard.2 ⟨hTS, hTc⟩
    have hTN : T ∈ PN N := PS_sub S hT
    refine mem_image.2 ⟨(f ⟨T, hTN⟩, fun x => f ⟨x.1, (mem_sdiff.1 x.2).1⟩), mem_univ _, ?_⟩
    funext e
    by_cases hm : e.1 ∈ PS S
    · simp only [g, dif_pos hm]
      exact (hf e ⟨T, hTN⟩ hm hT).symm
    · simp only [g, dif_neg hm]
  calc (badS S).card ≤ (univ.image g).card := card_le_card hsub
    _ ≤ (univ : Finset (Bool × ((PN N \ PS S : Finset (Finset (Fin N))) → Bool))).card :=
        card_image_le
    _ = 2 * 2 ^ ((PN N \ PS S).card) := by
        rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    _ = 2 * 2 ^ ((PN N).card - (PS S).card) := by
        rw [card_sdiff (PS_sub S)]

theorem erdos_lower (k N : ℕ) (hk : 2 ≤ k) (hkN : k ≤ N)
    (h : N.choose k * 2 < 2 ^ (k.choose 2)) :
    ∃ f : Col N, ∀ S : Finset (Fin N), S.card = k → ¬ IsMonoOn S f := by
  let K : Finset (Finset (Fin N)) := (univ : Finset (Fin N)).powersetCard k
  have hK : K.card = N.choose k := by
    simp [K, card_powersetCard]
  have hPN : (PN N).card = N.choose 2 := by
    simp [card_powersetCard]
  have hbu : (K.biUnion badS).card ≤ ∑ S ∈ K, (badS S).card := card_biUnion_le
  have hsum : ∑ S ∈ K, (badS S).card ≤ K.card * (2 * 2 ^ ((PN N).card - k.choose 2)) := by
    have := sum_le_card_nsmul K (fun S => (badS S).card) (2 * 2 ^ ((PN N).card - k.choose 2))
      (fun S hS => by
        rw [mem_powersetCard] at hS
        have hc := card_badS k S hk hS.2
        have hps : (PS S).card = k.choose 2 := by
          simp [card_powersetCard, hS.2]
        rw [hps] at hc
        exact hc)
    simpa [smul_eq_mul] using this
  have hcol : Fintype.card (Col N) = 2 ^ N.choose 2 := by
    simp [Fintype.card_fun, Fintype.card_bool, hPN]
  have hlt : K.card * (2 * 2 ^ ((PN N).card - k.choose 2)) < 2 ^ (PN N).card := by
    rw [hK, hPN]
    have hc : k.choose 2 ≤ N.choose 2 := Nat.choose_le_choose 2 hkN
    calc N.choose k * (2 * 2 ^ (N.choose 2 - k.choose 2))
        = (N.choose k * 2) * 2 ^ (N.choose 2 - k.choose 2) := by ring
      _ < 2 ^ (k.choose 2) * 2 ^ (N.choose 2 - k.choose 2) :=
          (Nat.mul_lt_mul_right (by positivity)).2 h
      _ = 2 ^ N.choose 2 := by
          rw [← pow_add]
          congr 1
          omega
  have hnot : ∃ f : Col N, f ∉ K.biUnion badS := by
    by_contra hall
    push_neg at hall
    have huniv : (univ : Finset (Col N)) ⊆ K.biUnion badS := fun f _ => hall f
    have h1 := card_le_card huniv
    rw [card_univ, hcol] at h1
    have h3 := lt_of_le_of_lt (le_trans hbu hsum) hlt
    rw [hPN] at h3
    exact absurd h1 (not_le.2 h3)
  obtain ⟨f, hf⟩ := hnot
  refine ⟨f, fun S hS hmono => ?_⟩
  apply hf
  rw [mem_biUnion]
  refine ⟨S, ?_, ?_⟩
  · simp only [K, mem_powersetCard, subset_univ, true_and]
    exact hS
  · simp only [badS, mem_filter, mem_univ, true_and]
    exact hmono

end ErdosLower
