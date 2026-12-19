import Mathlib

open Function

namespace SurjRec

noncomputable def surjN (n m : ℕ) : ℕ := Nat.card {f : Fin n → Fin m // Surjective f}

theorem init_hit {n m : ℕ} {f : Fin (n + 1) → Fin (m + 1)} (hf : Surjective f) (v : Fin (m + 1))
    (hv : v ≠ f (Fin.last n)) : ∃ i, Fin.init f i = v := by
  obtain ⟨i, hi⟩ := hf v
  by_cases hi' : i = Fin.last n
  · subst hi'
    exact absurd hi.symm hv
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq_of_ne_last hi'
    exact ⟨j, hi⟩

noncomputable def lastEquiv (n m : ℕ) : {f : Fin (n + 1) → Fin (m + 1) // Surjective f} ≃
    Σ a : Fin (m + 1), {g : Fin n → Fin (m + 1) // ∀ v, v ≠ a → ∃ i, g i = v} where
  toFun f := ⟨f.1 (Fin.last n), ⟨Fin.init f.1, fun v hv => init_hit f.2 v hv⟩⟩
  invFun p := ⟨Fin.snoc (α := fun _ => Fin (m + 1)) p.2.1 p.1, fun v => by
    by_cases hv : v = p.1
    · exact ⟨Fin.last n, by simp [hv]⟩
    · obtain ⟨i, hi⟩ := p.2.2 v hv
      exact ⟨Fin.castSucc i, by simp [hi]⟩⟩
  left_inv f := Subtype.ext (Fin.snoc_init_self f.1)
  right_inv p := by
    obtain ⟨a, g, hg⟩ := p
    have h1 : Fin.snoc (α := fun _ => Fin (m + 1)) g a (Fin.last n) = a := by simp
    have h2 : Fin.init (Fin.snoc (α := fun _ => Fin (m + 1)) g a) = g := Fin.init_snoc _ _
    have key : ∀ (a' b : Fin (m + 1)) (_ : a' = b) (g1 g2 : Fin n → Fin (m + 1)) (_ : g1 = g2)
        (hA : ∀ v, v ≠ a' → ∃ i, g1 i = v) (hB : ∀ v, v ≠ b → ∃ i, g2 i = v),
        (⟨a', ⟨g1, hA⟩⟩ : Σ a : Fin (m + 1), {g : Fin n → Fin (m + 1) // ∀ v, v ≠ a → ∃ i, g i = v}) =
          ⟨b, ⟨g2, hB⟩⟩ := by
      intro a' b h g1 g2 hg12 hA hB
      subst h
      subst hg12
      rfl
    exact key _ _ h1 _ _ h2 _ _

theorem card_sigma_fin {m : ℕ} {β : Fin (m + 1) → Type} [∀ a, Finite (β a)] :
    Nat.card (Σ a, β a) = ∑ a, Nat.card (β a) := by
  haveI : ∀ a, Fintype (β a) := fun a => Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]

theorem hit_surj {n m : ℕ} {a : Fin (m + 1)} {g : Fin n → Fin (m + 1)}
    (hg : ∀ v, v ≠ a → ∃ i, g i = v) (h : ∃ i, g i = a) : Surjective g := by
  intro v
  by_cases hv : v = a
  · subst hv
    exact h
  · exact hg v hv

noncomputable def pickIdx {n m : ℕ} (a : Fin (m + 1)) (g : Fin n → Fin (m + 1))
    (hg : ∀ i, g i ≠ a) (i : Fin n) : Fin m :=
  Classical.choose (Fin.exists_succAbove_eq (hg i))

theorem pickIdx_spec {n m : ℕ} (a : Fin (m + 1)) (g : Fin n → Fin (m + 1))
    (hg : ∀ i, g i ≠ a) (i : Fin n) : a.succAbove (pickIdx a g hg i) = g i :=
  Classical.choose_spec (Fin.exists_succAbove_eq (hg i))

noncomputable def fiberEquiv (n m : ℕ) (a : Fin (m + 1)) :
    {g : Fin n → Fin (m + 1) // ∀ v, v ≠ a → ∃ i, g i = v} ≃
      {g : Fin n → Fin (m + 1) // Surjective g} ⊕
        {g : Fin n → Fin (m + 1) // (∀ v, v ≠ a → ∃ i, g i = v) ∧ ¬ ∃ i, g i = a} where
  toFun g := if h : ∃ i, g.1 i = a then Sum.inl ⟨g.1, hit_surj g.2 h⟩
    else Sum.inr ⟨g.1, g.2, h⟩
  invFun s := Sum.elim (fun x => ⟨x.1, fun v _ => x.2 v⟩) (fun x => ⟨x.1, x.2.1⟩) s
  left_inv g := by
    dsimp only
    split_ifs with h <;> rfl
  right_inv s := by
    rcases s with x | x
    · simp only [Sum.elim_inl]
      rw [dif_pos (x.2 a)]
    · simp only [Sum.elim_inr]
      rw [dif_neg x.2.2]

noncomputable def fiberSurjEquiv (n m : ℕ) (a : Fin (m + 1)) :
    {g : Fin n → Fin (m + 1) // (∀ v, v ≠ a → ∃ i, g i = v) ∧ ¬ ∃ i, g i = a} ≃
      {h : Fin n → Fin m // Surjective h} where
  toFun g := ⟨pickIdx a g.1 (fun i e => g.2.2 ⟨i, e⟩), by
    intro z
    have hz : a.succAbove z ≠ a := Fin.succAbove_ne a z
    obtain ⟨i, hi⟩ := g.2.1 _ hz
    exact ⟨i, Fin.succAbove_right_injective (by
      rw [pickIdx_spec, hi])⟩⟩
  invFun h := ⟨fun i => a.succAbove (h.1 i), fun v hv => by
    obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hv
    obtain ⟨i, hi⟩ := h.2 z
    exact ⟨i, by show a.succAbove (h.1 i) = v; rw [hi]; exact hz⟩, fun ⟨i, hi⟩ => Fin.succAbove_ne a (h.1 i) hi⟩
  left_inv g := by
    apply Subtype.ext
    funext i
    dsimp only
    exact pickIdx_spec a _ _ i
  right_inv h := by
    apply Subtype.ext
    funext i
    dsimp only
    apply Fin.succAbove_right_injective (p := a)
    exact pickIdx_spec a _ _ i

theorem fiber_card (n m : ℕ) (a : Fin (m + 1)) :
    Nat.card {g : Fin n → Fin (m + 1) // ∀ v, v ≠ a → ∃ i, g i = v} =
      surjN n (m + 1) + surjN n m := by
  rw [Nat.card_congr (fiberEquiv n m a), Nat.card_sum, Nat.card_congr (fiberSurjEquiv n m a)]
  rfl

theorem surj_rec (n m : ℕ) : surjN (n + 1) (m + 1) = (m + 1) * (surjN n (m + 1) + surjN n m) := by
  show Nat.card {f : Fin (n + 1) → Fin (m + 1) // Surjective f} = _
  rw [Nat.card_congr (lastEquiv n m), card_sigma_fin]
  rw [Finset.sum_congr rfl (fun a _ => fiber_card n m a)]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end SurjRec
