import Mathlib

open Finset Pointwise

namespace KneserWeak

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def dA (A B : Finset G) (e : G) : Finset G := A ∪ B.image (fun x => x + e)

def dB (A B : Finset G) (e : G) : Finset G := B.filter (fun y => y + e ∈ A)

theorem dA_add_dB_subset (A B : Finset G) (e : G) :
    dA A B e + dB A B e ⊆ A + B := by
  intro z hz
  rw [Finset.mem_add] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  unfold dB at hy
  rw [Finset.mem_filter] at hy
  unfold dA at hx
  rw [Finset.mem_union] at hx
  rcases hx with hx | hx
  · exact Finset.add_mem_add hx hy.1
  · obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_add]
    refine ⟨y + e, hy.2, b, hb, ?_⟩
    rw [← hbe]
    abel

theorem card_dA_dB (A B : Finset G) (e : G) :
    (dA A B e).card + (dB A B e).card = A.card + B.card := by
  unfold dA dB
  have h1 := Finset.card_union_add_card_inter A (B.image (fun x => x + e))
  have h2 : (B.image (fun x => x + e)).card = B.card :=
    Finset.card_image_of_injective _ (add_left_injective e)
  have h3 : (B.filter (fun y => y + e ∈ A)).image (fun x => x + e)
      = A ∩ B.image (fun x => x + e) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨y, ⟨hyB, hyA⟩, rfl⟩
      exact ⟨hyA, y, hyB, rfl⟩
    · rintro ⟨hzA, y, hyB, rfl⟩
      exact ⟨y, ⟨hyB, hzA⟩, rfl⟩
  have h4 : (B.filter (fun y => y + e ∈ A)).card
      = (A ∩ B.image (fun x => x + e)).card := by
    rw [← h3, Finset.card_image_of_injective _ (add_left_injective e)]
  omega

theorem neg_mem_of (A : Finset G) (g : G) (hg : ∀ a ∈ A, a + g ∈ A) :
    ∀ a ∈ A, a + -g ∈ A := by
  have himg : A.image (fun x => x + g) = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact hg a ha
    · exact (Finset.card_image_of_injective _ (add_left_injective g)).ge
  intro a ha
  rw [← himg] at ha
  obtain ⟨a', ha', hea⟩ := Finset.mem_image.mp ha
  have h : a + -g = a' := by
    rw [← hea]
    abel
  rw [h]
  exact ha'

def Stab (A : Finset G) : AddSubgroup G where
  carrier := {g | ∀ a ∈ A, a + g ∈ A}
  zero_mem' := fun a ha => by simpa using ha
  add_mem' := by
    intro g h hg hh
    have hg' : ∀ a ∈ A, a + g ∈ A := hg
    have hh' : ∀ a ∈ A, a + h ∈ A := hh
    intro a ha
    show a + (g + h) ∈ A
    have e : a + (g + h) = (a + h) + g := by abel
    rw [e]
    exact hg' _ (hh' a ha)
  neg_mem' := by
    intro g hg
    have hg' : ∀ a ∈ A, a + g ∈ A := hg
    exact neg_mem_of A g hg'

open Classical in
theorem kneser_weak [Fintype G] (k : ℕ) : ∀ (A B : Finset G), B.card = k →
    A.Nonempty → B.Nonempty → A.card + B.card ≤ Fintype.card G →
    ∃ H : AddSubgroup G, H ≠ ⊤ ∧
      A.card + B.card ≤ (A + B).card + (Finset.univ.filter (fun g => g ∈ H)).card := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A B hk hA hB hcard
  have hBpos : 0 < B.card := Finset.card_pos.mpr hB
  by_cases hC : ∀ b ∈ B, ∀ b' ∈ B, ∀ a ∈ A, a + (b - b') ∈ A
  · obtain ⟨b0, hb0⟩ := hB
    refine ⟨Stab A, ?_, ?_⟩
    · intro htop
      have hmem : ∀ g, g ∈ Stab A := fun g => by
        rw [htop]
        exact AddSubgroup.mem_top g
      obtain ⟨a0, ha0⟩ := hA
      have hAll : A = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro x
        have h1 : a0 + (x - a0) ∈ A := (hmem (x - a0)) a0 ha0
        rwa [show a0 + (x - a0) = x by abel] at h1
      rw [hAll, Finset.card_univ] at hcard
      omega
    · have h1 : (A.image (fun x => x + b0)).card ≤ (A + B).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.add_mem_add ha hb0
      rw [Finset.card_image_of_injective _ (add_left_injective b0)] at h1
      have h2 : (B.image (fun x => x - b0)).card ≤
          (Finset.univ.filter (fun g => g ∈ Stab A)).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show ∀ a ∈ A, a + (x - b0) ∈ A
        intro a ha
        exact hC x hx b0 hb0 a ha
      rw [Finset.card_image_of_injective _ (sub_left_injective)] at h2
      omega
  · push_neg at hC
    obtain ⟨b, hb, b', hb', a, ha, hnot⟩ := hC
    set e := a - b' with he
    have hsub : dB A B e ⊆ B := Finset.filter_subset _ _
    have hbnot : b ∉ dB A B e := by
      intro hmem
      unfold dB at hmem
      rw [Finset.mem_filter] at hmem
      apply hnot
      have h : a + (b - b') = b + e := by
        rw [he]
        abel
      rw [h]
      exact hmem.2
    have hlt : (dB A B e).card < B.card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨b, hb, hbnot⟩)
    have hB'ne : (dB A B e).Nonempty := by
      refine ⟨b', ?_⟩
      unfold dB
      rw [Finset.mem_filter]
      refine ⟨hb', ?_⟩
      have h : b' + e = a := by
        rw [he]
        abel
      rw [h]
      exact ha
    have hA'ne : (dA A B e).Nonempty := hA.mono Finset.subset_union_left
    have hcard' : (dA A B e).card + (dB A B e).card ≤ Fintype.card G := by
      rw [card_dA_dB]
      exact hcard
    obtain ⟨H, hH, hineq⟩ :=
      ih _ (hk ▸ hlt) (dA A B e) (dB A B e) rfl hA'ne hB'ne hcard'
    refine ⟨H, hH, ?_⟩
    have hsum : (dA A B e + dB A B e).card ≤ (A + B).card :=
      Finset.card_le_card (dA_add_dB_subset A B e)
    rw [card_dA_dB] at hineq
    omega


end KneserWeak
