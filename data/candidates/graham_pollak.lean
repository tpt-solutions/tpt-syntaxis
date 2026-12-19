import Mathlib

open Finset Classical

namespace GrahamPollak

lemma coeff {n t : ℕ} (A B : Fin t → Finset (Fin n)) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcov : ∀ u v, u ≠ v →
      (univ.filter fun i => (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)).card = 1)
    (u v : Fin n) :
    ∑ i, ((if u ∈ A i ∧ v ∈ B i then (1 : ℚ) else 0) + (if v ∈ A i ∧ u ∈ B i then 1 else 0)) =
      if u = v then 0 else 1 := by
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl]
    apply sum_eq_zero
    intro i _
    have hd := disjoint_left.mp (hdisj i)
    by_cases h : u ∈ A i
    · simp [hd h]
    · simp [h]
  · have hpt : ∀ i, ((if u ∈ A i ∧ v ∈ B i then (1 : ℚ) else 0) +
        (if v ∈ A i ∧ u ∈ B i then 1 else 0)) =
        if (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i) then 1 else 0 := by
      intro i
      have hd := disjoint_left.mp (hdisj i)
      by_cases h1 : u ∈ A i ∧ v ∈ B i
      · by_cases h2 : v ∈ A i ∧ u ∈ B i
        · exact absurd h2.2 (hd h1.1)
        · rw [if_pos h1, if_neg h2, if_pos (Or.inl h1)]; norm_num
      · by_cases h2 : v ∈ A i ∧ u ∈ B i
        · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2)]; norm_num
        · rw [if_neg h1, if_neg h2, if_neg (not_or.mpr ⟨h1, h2⟩)]; norm_num
    rw [if_neg huv, sum_congr rfl (fun i _ => hpt i), sum_boole, hcov u v huv]
    norm_num

lemma key {n t : ℕ} (A B : Fin t → Finset (Fin n)) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcov : ∀ u v, u ≠ v →
      (univ.filter fun i => (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)).card = 1)
    (x : Fin n → ℚ) :
    (∑ u, x u) * (∑ u, x u) - ∑ u, x u * x u =
      2 * ∑ i, (∑ u, if u ∈ A i then x u else 0) * (∑ v, if v ∈ B i then x v else 0) := by
  have h1 : ∀ u v, x u * x v * (if u = v then 0 else 1) =
      ∑ i, x u * x v * ((if u ∈ A i ∧ v ∈ B i then (1 : ℚ) else 0) +
        (if v ∈ A i ∧ u ∈ B i then 1 else 0)) := by
    intro u v
    rw [← mul_sum, coeff A B hdisj hcov u v]
  have h2 : ∑ u, ∑ v, x u * x v * (if u = v then 0 else 1) =
      (∑ u, x u) * (∑ u, x u) - ∑ u, x u * x u := by
    have hrow : ∀ u, ∑ v, x u * x v * (if u = v then 0 else 1) =
        x u * ∑ v, x v - x u * x u := by
      intro u
      have e : ∀ v, x u * x v * (if u = v then 0 else 1) =
          x u * x v - if u = v then x u * x u else 0 := by
        intro v
        split_ifs with h
        · subst h; ring
        · ring
      simp only [e, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, mul_sum]
    simp only [hrow, sum_sub_distrib, ← sum_mul]
  have hs : ∀ i, ∑ u, ∑ v, x u * x v * ((if u ∈ A i ∧ v ∈ B i then (1 : ℚ) else 0) +
      (if v ∈ A i ∧ u ∈ B i then 1 else 0)) =
      2 * ((∑ u, if u ∈ A i then x u else 0) * (∑ v, if v ∈ B i then x v else 0)) := by
    intro i
    have hd : ∀ w, w ∈ A i → w ∉ B i := fun w hw => disjoint_left.mp (hdisj i) hw
    have e1 : ∀ u v, x u * x v * ((if u ∈ A i ∧ v ∈ B i then (1 : ℚ) else 0) +
        (if v ∈ A i ∧ u ∈ B i then 1 else 0)) =
        (if u ∈ A i then x u else 0) * (if v ∈ B i then x v else 0) +
        (if v ∈ A i then x v else 0) * (if u ∈ B i then x u else 0) := by
      intro u v
      by_cases h1 : u ∈ A i <;> by_cases h2 : v ∈ B i <;>
        by_cases h3 : v ∈ A i <;> by_cases h4 : u ∈ B i <;>
        simp_all [hd]
      all_goals (try ring)
    simp only [e1, sum_add_distrib, ← sum_mul_sum]
    rw [sum_comm]
    simp only [← sum_mul_sum]
    ring
  rw [← h2]
  calc ∑ u, ∑ v, x u * x v * (if u = v then 0 else 1)
      = ∑ u, ∑ v, ∑ i, x u * x v * ((if u ∈ A i ∧ v ∈ B i then (1 : ℚ) else 0) +
          (if v ∈ A i ∧ u ∈ B i then 1 else 0)) :=
        sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => h1 u v))
    _ = ∑ u, ∑ i, ∑ v, x u * x v * ((if u ∈ A i ∧ v ∈ B i then (1 : ℚ) else 0) +
          (if v ∈ A i ∧ u ∈ B i then 1 else 0)) :=
        sum_congr rfl (fun u _ => sum_comm)
    _ = ∑ i, ∑ u, ∑ v, x u * x v * ((if u ∈ A i ∧ v ∈ B i then (1 : ℚ) else 0) +
          (if v ∈ A i ∧ u ∈ B i then 1 else 0)) := sum_comm
    _ = ∑ i, 2 * ((∑ u, if u ∈ A i then x u else 0) * (∑ v, if v ∈ B i then x v else 0)) :=
        sum_congr rfl (fun i _ => hs i)
    _ = 2 * ∑ i, (∑ u, if u ∈ A i then x u else 0) * (∑ v, if v ∈ B i then x v else 0) := by
        rw [mul_sum]

theorem graham_pollak (n t : ℕ) (A B : Fin t → Finset (Fin n))
    (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcov : ∀ u v, u ≠ v →
      (univ.filter fun i => (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)).card = 1) :
    n ≤ t + 1 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Option (Fin t)) (Fin n) ℚ,
      ∀ j u, M j u = Option.elim j 1 (fun i => if u ∈ A i then 1 else 0) := ⟨_, fun _ _ => rfl⟩
  have hker : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [FiniteDimensional.finrank_fintype_fun_eq_card, FiniteDimensional.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_option, Fintype.card_fin]
    omega
  obtain ⟨x, hxk, hx0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hMx : Matrix.mulVec M x = 0 := LinearMap.mem_ker.mp hxk
  have hnone : ∑ u, x u = 0 := by
    calc ∑ u, x u = ∑ u, M none u * x u := sum_congr rfl (fun u _ => by rw [hM]; simp)
      _ = 0 := congrFun hMx none
  have hsome : ∀ i, ∑ u, (if u ∈ A i then x u else 0) = 0 := by
    intro i
    calc ∑ u, (if u ∈ A i then x u else 0) = ∑ u, M (some i) u * x u :=
          sum_congr rfl (fun u _ => by rw [hM]; by_cases h : u ∈ A i <;> simp [h])
      _ = 0 := congrFun hMx (some i)
  have hk := key A B hdisj hcov x
  simp only [hnone, hsome, mul_zero, sum_const_zero, zero_mul, sub_zero, zero_sub] at hk
  have hsq : ∑ u, x u * x u = 0 := by linarith
  have hx : x = 0 := by
    funext u
    have := (sum_eq_zero_iff_of_nonneg (fun v _ => mul_self_nonneg (x v))).mp hsq u (mem_univ u)
    exact mul_self_eq_zero.mp this
  exact hx0 hx

end GrahamPollak
