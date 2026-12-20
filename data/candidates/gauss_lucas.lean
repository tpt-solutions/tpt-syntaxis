import Mathlib

open Polynomial Finset

namespace GaussLucas

lemma eval_derivative_prod {ι : Type*} [DecidableEq ι] (r : ι → ℂ) (z : ℂ) (s : Finset ι) :
    eval z (derivative (∏ i ∈ s, (X - C (r i)))) = ∑ i ∈ s, ∏ j ∈ s.erase i, (z - r j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h2 : ∑ i ∈ s, ∏ j ∈ (insert a s).erase i, (z - r j) =
        ∑ i ∈ s, (z - r a) * ∏ j ∈ s.erase i, (z - r j) := by
      refine sum_congr rfl (fun i hi => ?_)
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, prod_insert (fun h => ha (mem_of_mem_erase h))]
    rw [prod_insert ha, derivative_mul, eval_add, eval_mul, eval_mul, ih, sum_insert ha,
      Finset.erase_insert ha, derivative_sub, derivative_X, derivative_C, sub_zero, eval_one,
      eval_sub, eval_X, eval_C, h2, eval_prod, mul_sum]
    simp only [eval_sub, eval_X, eval_C]
    ring
theorem gauss_lucas {m : ℕ} (hm : 0 < m) (r : Fin m → ℂ) (z : ℂ)
    (hz : eval z (derivative (∏ i, (X - C (r i)))) = 0) :
    z ∈ convexHull ℝ (Set.range r) := by
  by_cases hzr : ∃ i, r i = z
  · obtain ⟨i, rfl⟩ := hzr
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  push_neg at hzr
  have hd : ∀ i, z - r i ≠ 0 := fun i h => hzr i (sub_eq_zero.mp h).symm
  have hP : (∏ j, (z - r j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hd j)
  have hinv : ∑ i, (z - r i)⁻¹ = 0 := by
    have hq : ∀ i, ∏ j ∈ univ.erase i, (z - r j) = (∏ j, (z - r j)) * (z - r i)⁻¹ := by
      intro i
      rw [← Finset.mul_prod_erase univ (fun j => z - r j) (mem_univ i), mul_right_comm,
        mul_inv_cancel₀ (hd i), one_mul]
    have h0 := hz
    rw [eval_derivative_prod r z univ, sum_congr rfl (fun i _ => hq i), ← mul_sum] at h0
    exact (mul_eq_zero.mp h0).resolve_left hP
  set w : Fin m → ℝ := fun i => (Complex.normSq (z - r i))⁻¹
  have hwpos : ∀ i, 0 < w i := fun i => inv_pos.mpr (Complex.normSq_pos.mpr (hd i))
  set C : ℝ := ∑ i, w i with hC
  have hCpos : 0 < C := sum_pos (fun i _ => hwpos i) ⟨⟨0, hm⟩, mem_univ _⟩
  have h1 : ∀ i, (z - r i)⁻¹ = (starRingEnd ℂ) (z - r i) * (w i : ℂ) := by
    intro i
    rw [Complex.inv_def]
  have h2 : ∑ i, (starRingEnd ℂ) (z - r i) * (w i : ℂ) = 0 := by
    rw [← hinv]
    exact sum_congr rfl (fun i _ => (h1 i).symm)
  have h3 : (starRingEnd ℂ) z * (C : ℂ) = ∑ i, (w i : ℂ) * (starRingEnd ℂ) (r i) := by
    have e : ∑ i, (starRingEnd ℂ) (z - r i) * (w i : ℂ) =
        (starRingEnd ℂ) z * (C : ℂ) - ∑ i, (w i : ℂ) * (starRingEnd ℂ) (r i) := by
      rw [hC, Complex.ofReal_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      rw [map_sub]
      ring
    rw [e] at h2
    exact sub_eq_zero.mp h2
  have hz' : z = ∑ i, ((w i / C : ℝ) : ℂ) * r i := by
    have h4 : (starRingEnd ℂ) z = ∑ i, ((w i / C : ℝ) : ℂ) * (starRingEnd ℂ) (r i) := by
      have hCc : (C : ℂ) ≠ 0 := by exact_mod_cast hCpos.ne'
      rw [Finset.sum_congr rfl (fun i _ => by rw [Complex.ofReal_div, div_mul_eq_mul_div]),
        ← sum_div, ← h3, mul_div_assoc, div_self hCc, mul_one]
    have h5 := congrArg (starRingEnd ℂ) h4
    simpa using h5
  have hmem := (convex_convexHull ℝ (Set.range r)).sum_mem (t := univ)
    (w := fun i => w i / C) (z := r)
    (fun i _ => (div_pos (hwpos i) hCpos).le)
    (by rw [← sum_div]; exact div_self hCpos.ne')
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  rw [hz']
  simp only [Complex.real_smul] at hmem
  exact hmem

end GaussLucas
