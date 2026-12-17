import Mathlib

-- C6: Principle of Inclusion/Exclusion for a finite family of finite sets.
theorem pie_mem_inf {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (A : ι → Finset α) (T : Finset ι) (x : α) :
    x ∈ T.inf A ↔ ∀ i ∈ T, x ∈ A i := by
  refine Finset.induction_on T (by simp) (fun a s ha ih => ?_)
  simp [Finset.inf_insert, Finset.mem_inter, ih, forall_eq_or_imp]

theorem pie {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (s : Finset ι) (A : ι → Finset α) :
    ((s.sup A).card : ℤ) =
      ∑ T ∈ s.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (T.card + 1) * ((T.inf A).card : ℤ) := by
  have hcard : ∀ B : Finset α, (B.card : ℤ) = ∑ x : α, if x ∈ B then (1 : ℤ) else 0 := by
    intro B
    simp [Finset.sum_boole]
  rw [hcard (s.sup A)]
  simp only [hcard]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  set I := s.filter (fun i => x ∈ A i) with hI
  have hset : (s.powerset.filter Finset.Nonempty).filter (fun T : Finset ι => x ∈ T.inf A)
      = I.powerset.filter Finset.Nonempty := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, pie_mem_inf]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun i hi => Finset.mem_filter.2 ⟨h1 hi, h3 i hi⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun i hi => (Finset.mem_filter.1 (h1 hi)).1, h2⟩,
        fun i hi => (Finset.mem_filter.1 (h1 hi)).2⟩
  have hnonempty : (∑ T ∈ I.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (T.card + 1))
      = if I = ∅ then 0 else 1 := by
    have hfilt : I.powerset.filter Finset.Nonempty = I.powerset.erase ∅ := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
        Finset.nonempty_iff_ne_empty]
      tauto
    have hall := Finset.sum_powerset_neg_one_pow_card (x := I)
    have hsplit := Finset.add_sum_erase I.powerset (fun T => (-1 : ℤ) ^ T.card)
      (Finset.empty_mem_powerset I)
    simp only [Finset.card_empty, pow_zero] at hsplit
    have e : ∑ T ∈ I.powerset.erase ∅, (-1 : ℤ) ^ (T.card + 1)
        = -∑ T ∈ I.powerset.erase ∅, (-1 : ℤ) ^ T.card := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro T _
      rw [pow_succ]
      ring
    rw [hfilt, e]
    by_cases hI0 : I = ∅
    · rw [if_pos hI0] at hall ⊢
      linarith
    · rw [if_neg hI0] at hall ⊢
      linarith
  have hxmem : x ∈ s.sup A ↔ I.Nonempty := by
    rw [Finset.mem_sup]
    constructor
    · rintro ⟨v, hv, hx⟩
      exact ⟨v, Finset.mem_filter.2 ⟨hv, hx⟩⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, hset, hnonempty]
  by_cases hI0 : I = ∅
  · rw [if_pos hI0, if_neg]
    rw [hxmem, Finset.not_nonempty_iff_eq_empty]
    exact hI0
  · rw [if_neg hI0, if_pos]
    exact hxmem.2 (Finset.nonempty_iff_ne_empty.2 hI0)
