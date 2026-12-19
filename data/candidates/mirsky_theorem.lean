import Mathlib

open Finset Classical

namespace Mirsky

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def hgt (r : α → α → Prop) (x : α) : ℕ :=
  ((univ : Finset α).powerset.filter (fun S =>
    (∀ y ∈ S, ∀ z ∈ S, y ≠ z → r y z ∨ r z y) ∧ x ∈ S ∧ ∀ y ∈ S, y = x ∨ r y x)).sup Finset.card

lemma exists_chain_eq (r : α → α → Prop) (x : α) :
    ∃ S : Finset α, (∀ y ∈ S, ∀ z ∈ S, y ≠ z → r y z ∨ r z y) ∧ x ∈ S ∧
      (∀ y ∈ S, y = x ∨ r y x) ∧ S.card = hgt r x := by
  have hne : ((univ : Finset α).powerset.filter (fun S =>
      (∀ y ∈ S, ∀ z ∈ S, y ≠ z → r y z ∨ r z y) ∧ x ∈ S ∧ ∀ y ∈ S, y = x ∨ r y x)).Nonempty := by
    refine ⟨{x}, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.subset_univ _, fun y hy z hz hyz => ?_, Finset.mem_singleton_self x,
      fun y hy => Or.inl (Finset.mem_singleton.1 hy)⟩
    rw [Finset.mem_singleton] at hy hz
    exact absurd (hy.trans hz.symm) hyz
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  have hc : S.card = hgt r x := by
    unfold hgt
    exact hEq.symm
  exact ⟨S, hS.2.1, hS.2.2.1, hS.2.2.2, hc⟩

lemma le_hgt (r : α → α → Prop) (x : α) (S : Finset α)
    (hS : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → r y z ∨ r z y) (hx : x ∈ S) (htop : ∀ y ∈ S, y = x ∨ r y x) :
    S.card ≤ hgt r x := by
  unfold hgt
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.subset_univ _, hS, hx, htop⟩

lemma hgt_pos (r : α → α → Prop) (x : α) : 1 ≤ hgt r x := by
  have h := le_hgt r x {x}
    (fun y hy z hz hyz => by
      rw [Finset.mem_singleton] at hy hz
      exact absurd (hy.trans hz.symm) hyz)
    (Finset.mem_singleton_self x) (fun y hy => Or.inl (Finset.mem_singleton.1 hy))
  simpa using h

lemma hgt_succ (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    (htr : ∀ x y z, r x y → r y z → r x z) (x y : α) (hxy : r x y) :
    hgt r x < hgt r y := by
  obtain ⟨S, hS, hxS, htopS, hcard⟩ := exists_chain_eq r x
  have hyS : y ∉ S := fun h => by
    rcases htopS y h with h1 | h1
    · rw [h1] at hxy
      exact hirr _ hxy
    · exact hirr x (htr x y x hxy h1)
  have hle := le_hgt r y (insert y S)
    (fun a ha b hb hab => by
      rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · right
        rw [ha']
        rcases htopS b hb' with h | h
        · rw [h]; exact hxy
        · exact htr _ _ _ h hxy
      · left
        rw [hb']
        rcases htopS a ha' with h | h
        · rw [h]; exact hxy
        · exact htr _ _ _ h hxy
      · exact hS a ha' b hb' hab)
    (Finset.mem_insert_self y S)
    (fun z hz => by
      rcases Finset.mem_insert.1 hz with h | h
      · exact Or.inl h
      · rcases htopS z h with h1 | h1
        · exact Or.inr (by rw [h1]; exact hxy)
        · exact Or.inr (htr _ _ _ h1 hxy))
  rw [Finset.card_insert_of_not_mem hyS, hcard] at hle
  omega

theorem mirsky (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    (htr : ∀ x y z, r x y → r y z → r x z) (k : ℕ)
    (hk : ∀ S : Finset α, (∀ y ∈ S, ∀ z ∈ S, y ≠ z → r y z ∨ r z y) → S.card ≤ k) :
    ∃ f : α → ℕ, (∀ x, f x < k) ∧ ∀ x y, r x y → f x < f y := by
  refine ⟨fun x => hgt r x - 1, fun x => ?_, fun x y hxy => ?_⟩
  · show hgt r x - 1 < k
    have h1 := hgt_pos r x
    have h2 : hgt r x ≤ k := by
      obtain ⟨S, hc, _, _, hcard⟩ := exists_chain_eq r x
      rw [← hcard]
      exact hk S hc
    omega
  · have h1 := hgt_succ r hirr htr x y hxy
    have h2 := hgt_pos r x
    show hgt r x - 1 < hgt r y - 1
    omega

end Mirsky
