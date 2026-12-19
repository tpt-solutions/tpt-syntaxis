import Mathlib

open Finset

namespace StableMarriage

-- Men and women are `Fin n`. `rm m w` is the rank man m gives woman w (lower is better),
-- `rw w m` the rank woman w gives man m. A matching is a bijection μ : men ≃ women.
-- Stability: no man m and woman w with m strictly preferring w to μ m and w strictly
-- preferring m to μ⁻¹ w. Ties are allowed; the theorem still holds.

variable {n : ℕ}

/-- Man m is not engaged in the state hw. -/
def Free (hw : Fin n → Option (Fin n)) (m : Fin n) : Prop := ∀ w, hw w ≠ some m

/-- Invariant of deferred acceptance. P m = women m has proposed to; hw w = the man w holds. -/
def Inv (rm rw : Fin n → Fin n → Fin n) (P : Fin n → Finset (Fin n))
    (hw : Fin n → Option (Fin n)) : Prop :=
  (∀ w w' m, hw w = some m → hw w' = some m → w = w') ∧
  (∀ m w, w ∈ P m → ∃ m', hw w = some m' ∧ rw w m' ≤ rw w m) ∧
  (∀ m w w0, hw w0 = some m → rm m w < rm m w0 → w ∈ P m)

def Terminal (P : Fin n → Finset (Fin n)) (hw : Fin n → Option (Fin n)) : Prop :=
  ∀ m, Free hw m → P m = univ

/-- Total number of proposals made so far. -/
def pot (P : Fin n → Finset (Fin n)) : ℕ := ∑ m, (P m).card

theorem pot_le (P : Fin n → Finset (Fin n)) : pot P ≤ n * n := by
  unfold pot
  have : ∑ m : Fin n, (P m).card ≤ ∑ _m : Fin n, n :=
    Finset.sum_le_sum (fun m _ => by simpa using Finset.card_le_univ (P m))
  simpa using this

theorem full_of_pot (P : Fin n → Finset (Fin n)) (h : pot P = n * n) (m : Fin n) :
    P m = univ := by
  by_contra hne
  have hlt : (P m).card < n := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
    simpa using this
  have hsum : pot P < ∑ _x : Fin n, n :=
    Finset.sum_lt_sum (fun x _ => by simpa using Finset.card_le_univ (P x))
      ⟨m, mem_univ _, hlt⟩
  simp [pot] at hsum h
  omega

theorem pot_lt (P : Fin n → Finset (Fin n)) (m : Fin n) (w : Fin n) (hwP : w ∉ P m) :
    pot P < pot (Function.update P m (insert w (P m))) := by
  unfold pot
  apply Finset.sum_lt_sum
  · intro x _
    by_cases hx : x = m
    · subst hx
      rw [Function.update_same]
      exact Finset.card_le_card (Finset.subset_insert _ _)
    · rw [Function.update_noteq hx]
  · refine ⟨m, mem_univ _, ?_⟩
    rw [Function.update_same]
    exact Finset.card_lt_card (Finset.ssubset_insert hwP)

theorem inv_accept (rm rw : Fin n → Fin n → Fin n) {P : Fin n → Finset (Fin n)}
    {hw : Fin n → Option (Fin n)} (hI : Inv rm rw P hw) (m w : Fin n)
    (hfree : Free hw m) (hwP : w ∉ P m)
    (hmin : ∀ w' ∉ P m, rm m w ≤ rm m w')
    (hacc : hw w = none ∨ ∃ m1, hw w = some m1 ∧ rw w m < rw w m1) :
    Inv rm rw (Function.update P m (insert w (P m))) (Function.update hw w (some m)) := by
  obtain ⟨F, B, D⟩ := hI
  refine ⟨?_, ?_, ?_⟩
  · intro w1 w2 m1 h1 h2
    rw [Function.update_apply] at h1 h2
    by_cases e1 : w1 = w <;> by_cases e2 : w2 = w
    · rw [e1, e2]
    · rw [if_pos e1] at h1
      rw [if_neg e2] at h2
      have hm1 : m1 = m := (Option.some.inj h1).symm
      exact absurd (h2.trans (congrArg some hm1)) (hfree w2)
    · rw [if_neg e1] at h1
      rw [if_pos e2] at h2
      have hm1 : m1 = m := (Option.some.inj h2).symm
      exact absurd (h1.trans (congrArg some hm1)) (hfree w1)
    · rw [if_neg e1] at h1
      rw [if_neg e2] at h2
      exact F w1 w2 m1 h1 h2
  · intro m' w' hmem
    rw [Function.update_apply] at hmem
    split_ifs at hmem with hm
    · rw [Finset.mem_insert] at hmem
      rcases hmem with hw' | hmem'
      · refine ⟨m, ?_, ?_⟩
        · rw [Function.update_apply, if_pos hw']
        · rw [hm, hw']
      · have hne : w' ≠ w := fun e => hwP (e ▸ hmem')
        have hmem'' : w' ∈ P m' := by rw [hm]; exact hmem'
        obtain ⟨m'', h1, h2⟩ := B m' w' hmem''
        refine ⟨m'', ?_, h2⟩
        rw [Function.update_noteq hne]
        exact h1
    · obtain ⟨m'', h1, h2⟩ := B m' w' hmem
      by_cases hw' : w' = w
      · rw [hw'] at h1 h2
        rw [hw']
        rcases hacc with h0 | ⟨m1, h0, hlt⟩
        · rw [h0] at h1
          exact absurd h1 (by simp)
        · rw [h0] at h1
          have hm1 : m1 = m'' := Option.some.inj h1
          rw [hm1] at hlt
          exact ⟨m, Function.update_same _ _ _, le_trans hlt.le h2⟩
      · refine ⟨m'', ?_, h2⟩
        rw [Function.update_noteq hw']
        exact h1
  · intro m' w'' w0 hw0 hlt
    rw [Function.update_apply] at hw0
    by_cases e : w0 = w
    · rw [if_pos e] at hw0
      have hm' : m = m' := Option.some.inj hw0
      rw [← hm', e] at hlt
      rw [← hm', Function.update_same, Finset.mem_insert]
      by_cases hin : w'' ∈ P m
      · exact Or.inr hin
      · exact absurd (hmin w'' hin) (not_le.mpr hlt)
    · rw [if_neg e] at hw0
      by_cases hm : m' = m
      · rw [hm, Function.update_same, Finset.mem_insert]
        right
        rw [hm] at hlt
        exact D m w'' w0 (hw0.trans (congrArg some hm)) hlt
      · rw [Function.update_noteq hm]
        exact D m' w'' w0 hw0 hlt

theorem inv_reject (rm rw : Fin n → Fin n → Fin n) {P : Fin n → Finset (Fin n)}
    {hw : Fin n → Option (Fin n)} (hI : Inv rm rw P hw) (m w m1 : Fin n)
    (h1 : hw w = some m1) (hrej : ¬ rw w m < rw w m1) :
    Inv rm rw (Function.update P m (insert w (P m))) hw := by
  obtain ⟨F, B, D⟩ := hI
  refine ⟨F, ?_, ?_⟩
  · intro m' w' hmem
    rw [Function.update_apply] at hmem
    split_ifs at hmem with hm
    · rw [Finset.mem_insert] at hmem
      rcases hmem with hw' | hmem'
      · refine ⟨m1, ?_, ?_⟩
        · rw [hw']; exact h1
        · rw [hw', hm]; exact not_lt.mp hrej
      · have hmem'' : w' ∈ P m' := by rw [hm]; exact hmem'
        exact B m' w' hmem''
    · exact B m' w' hmem
  · intro m' w'' w0 hw0 hlt
    by_cases hm : m' = m
    · rw [hm, Function.update_same, Finset.mem_insert]
      right
      rw [hm] at hlt
      exact D m w'' w0 (hw0.trans (congrArg some hm)) hlt
    · rw [Function.update_noteq hm]
      exact D m' w'' w0 hw0 hlt

theorem exists_terminal (rm rw : Fin n → Fin n → Fin n) :
    ∀ k : ℕ, ∀ (P : Fin n → Finset (Fin n)) (hw : Fin n → Option (Fin n)),
      Inv rm rw P hw → n * n - pot P ≤ k → ∃ P' hw', Inv rm rw P' hw' ∧ Terminal P' hw' := by
  intro k
  induction k with
  | zero =>
    intro P hw hI hk
    have hpot : pot P = n * n := by
      have := pot_le P
      omega
    exact ⟨P, hw, hI, fun m _ => full_of_pot P hpot m⟩
  | succ k ih =>
    intro P hw hI hk
    by_cases ht : Terminal P hw
    · exact ⟨P, hw, hI, ht⟩
    · unfold Terminal at ht
      push_neg at ht
      obtain ⟨m, hfree, hne⟩ := ht
      have hex : ∃ w0, w0 ∉ P m := by
        by_contra h
        push_neg at h
        exact hne (Finset.eq_univ_iff_forall.mpr h)
      obtain ⟨w0, hw0⟩ := hex
      obtain ⟨w, hwmem, hmin⟩ :=
        Finset.exists_min_image (univ \ P m) (rm m) ⟨w0, by simpa using hw0⟩
      have hwP : w ∉ P m := by simpa using hwmem
      have hmin' : ∀ w' ∉ P m, rm m w ≤ rm m w' := fun w' h =>
        hmin w' (by simpa using h)
      have hpl := pot_lt P m w hwP
      cases h : hw w with
      | none =>
        have hI' := inv_accept rm rw hI m w hfree hwP hmin' (Or.inl h)
        exact ih _ _ hI' (by omega)
      | some m1 =>
        by_cases hlt : rw w m < rw w m1
        · have hI' := inv_accept rm rw hI m w hfree hwP hmin' (Or.inr ⟨m1, h, hlt⟩)
          exact ih _ _ hI' (by omega)
        · have hI' := inv_reject rm rw hI m w m1 h hlt
          exact ih _ _ hI' (by omega)

/-- Gale–Shapley: a stable matching exists. -/
theorem stable_marriage (rm rw : Fin n → Fin n → Fin n) :
    ∃ μ : Fin n ≃ Fin n, ∀ m w, ¬ (rm m w < rm m (μ m) ∧ rw w m < rw w (μ.symm w)) := by
  obtain ⟨P, hw, ⟨F, B, D⟩, hT⟩ :=
    exists_terminal rm rw (n * n) (fun _ => ∅) (fun _ => none)
      ⟨fun _ _ _ h => by simp at h, fun _ _ h => by simp at h,
        fun _ _ _ h _ => by simp at h⟩
      (by simp [pot])
  -- every man is engaged, otherwise every woman is held by a distinct man
  have hheld : ∀ m, ∃ w, hw w = some m := by
    intro m
    by_contra hno
    push_neg at hno
    have hfree : Free hw m := fun w h => hno w h
    have hfull : ∀ w, w ∈ P m := fun w => by rw [hT m hfree]; exact mem_univ w
    have hchoose : ∀ w, ∃ m', hw w = some m' := fun w => by
      obtain ⟨m', h1, _⟩ := B m w (hfull w)
      exact ⟨m', h1⟩
    choose h hspec using hchoose
    have hinj : Function.Injective h := by
      intro w1 w2 e
      exact F w1 w2 (h w1) (hspec w1) (by rw [e]; exact hspec w2)
    have hsurj : Function.Surjective h := Finite.surjective_of_injective hinj
    obtain ⟨w, hwm⟩ := hsurj m
    exact hno w (by rw [hspec w, hwm])
  choose g hg using hheld
  have hginj : Function.Injective g := by
    intro m1 m2 e
    have h1 := hg m1
    have h2 := hg m2
    rw [e, h2] at h1
    exact (Option.some.inj h1).symm
  have hgbij : Function.Bijective g := Finite.injective_iff_bijective.mp hginj
  let μ : Fin n ≃ Fin n := Equiv.ofBijective g hgbij
  refine ⟨μ, fun m w ⟨hlt1, hlt2⟩ => ?_⟩
  have hμm : hw (μ m) = some m := hg m
  have hμs : hw w = some (μ.symm w) := by
    have h := hg (μ.symm w)
    have e : g (μ.symm w) = w := μ.apply_symm_apply w
    rw [e] at h
    exact h
  have hwP : w ∈ P m := D m w (μ m) hμm hlt1
  obtain ⟨m', h1, h2⟩ := B m w hwP
  rw [hμs] at h1
  cases h1
  exact absurd h2 (not_le.mpr hlt2)

end StableMarriage
