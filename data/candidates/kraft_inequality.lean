import Mathlib

namespace Kraft

theorem kraft_nat (L : ℕ) (C : Finset (List Bool))
    (hpf : ∀ u ∈ C, ∀ v ∈ C, u <+: v → u = v) (hL : ∀ w ∈ C, w.length ≤ L) :
    ∑ w ∈ C, 2 ^ (L - w.length) ≤ 2 ^ L := by
  classical
  let φ : (Σ w : C, (Fin (L - w.1.length) → Bool)) → (Fin L → Bool) :=
    fun x i => (x.1.1 ++ List.ofFn x.2).getD i false
  have hinj : Function.Injective φ := by
    rintro ⟨⟨w, hw⟩, t⟩ ⟨⟨w', hw'⟩, t'⟩ h
    have hl : (w ++ List.ofFn t).length = L := by
      simp only [List.length_append, List.length_ofFn]
      have := hL w hw
      omega
    have hl' : (w' ++ List.ofFn t').length = L := by
      simp only [List.length_append, List.length_ofFn]
      have := hL w' hw'
      omega
    have hp : w ++ List.ofFn t = w' ++ List.ofFn t' := by
      apply List.ext_getElem (by rw [hl, hl'])
      intro i h1 h2
      have hi : i < L := by rw [← hl]; exact h1
      have := congrFun h ⟨i, hi⟩
      simp only [φ] at this
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
      exact this
    have pw : w <+: w ++ List.ofFn t := List.prefix_append _ _
    have pw' : w' <+: w' ++ List.ofFn t' := List.prefix_append _ _
    rw [hp] at pw
    have hww : w = w' := by
      rcases List.prefix_or_prefix_of_prefix pw pw' with h1 | h1
      · exact hpf w hw w' hw' h1
      · exact (hpf w' hw' w hw h1).symm
    subst hww
    have ht : List.ofFn t = List.ofFn t' := List.append_cancel_left hp
    have htt : t = t' := List.ofFn_injective ht
    subst htt
    rfl
  have hcard := Fintype.card_le_of_injective φ hinj
  have h1 : Fintype.card (Σ w : C, (Fin (L - w.1.length) → Bool)) = ∑ w ∈ C, 2 ^ (L - w.length) := by
    rw [Fintype.card_sigma, ← Finset.sum_coe_sort C (fun w => 2 ^ (L - w.length))]
    apply Finset.sum_congr rfl
    intro w _
    simp [Fintype.card_fun]
  have h2 : Fintype.card (Fin L → Bool) = 2 ^ L := by simp [Fintype.card_fun]
  rw [h1, h2] at hcard
  exact hcard

theorem kraft (C : Finset (List Bool))
    (hpf : ∀ u ∈ C, ∀ v ∈ C, u <+: v → u = v) :
    ∑ w ∈ C, (1 / 2 : ℝ) ^ w.length ≤ 1 := by
  set L := C.sup List.length
  have hL : ∀ w ∈ C, w.length ≤ L := fun w hw => Finset.le_sup (f := List.length) hw
  have hnat := kraft_nat L C hpf hL
  have hcast : ∑ w ∈ C, (2 : ℝ) ^ (L - w.length) ≤ 2 ^ L := by
    have := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at this
    exact this
  have hterm : ∀ w ∈ C, (1 / 2 : ℝ) ^ w.length = (2 : ℝ) ^ (L - w.length) / 2 ^ L := by
    intro w hw
    rw [pow_sub₀ (2 : ℝ) (by norm_num) (hL w hw)]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  rw [div_le_one (by positivity)]
  exact hcast

end Kraft
