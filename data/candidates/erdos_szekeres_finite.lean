import Mathlib

open Finset Classical

namespace ErdosSzekeres

noncomputable def incLen {n : ℕ} (b : Fin n → ℝ) (i : Fin n) : ℕ :=
  ((univ : Finset (Fin n)).powerset.filter
    (fun S => (∀ x ∈ S, ∀ y ∈ S, x < y → b x < b y) ∧ i ∈ S ∧ ∀ j ∈ S, j ≤ i)).sup Finset.card

lemma exists_chain_eq {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    ∃ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, x < y → b x < b y) ∧ i ∈ S ∧
      (∀ j ∈ S, j ≤ i) ∧ S.card = incLen b i := by
  have hne : ((univ : Finset (Fin n)).powerset.filter
      (fun S => (∀ x ∈ S, ∀ y ∈ S, x < y → b x < b y) ∧ i ∈ S ∧ ∀ j ∈ S, j ≤ i)).Nonempty := by
    refine ⟨{i}, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.subset_univ _, fun x hx y hy hxy => ?_, Finset.mem_singleton_self i,
      fun j hj => (Finset.mem_singleton.1 hj).le⟩
    rw [Finset.mem_singleton] at hx hy
    rw [hx, hy] at hxy
    exact absurd hxy (lt_irrefl _)
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  have hc : S.card = incLen b i := by
    unfold incLen
    exact hEq.symm
  exact ⟨S, hS.2.1, hS.2.2.1, hS.2.2.2, hc⟩

lemma le_incLen {n : ℕ} (b : Fin n → ℝ) (i : Fin n) (S : Finset (Fin n))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x < y → b x < b y) (hi : i ∈ S) (htop : ∀ j ∈ S, j ≤ i) :
    S.card ≤ incLen b i := by
  unfold incLen
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.subset_univ _, hS, hi, htop⟩

lemma incLen_pos {n : ℕ} (b : Fin n → ℝ) (i : Fin n) : 1 ≤ incLen b i := by
  have h := le_incLen b i {i} (fun x hx y hy hxy => by
      rw [Finset.mem_singleton] at hx hy
      rw [hx, hy] at hxy
      exact absurd hxy (lt_irrefl _))
    (Finset.mem_singleton_self i) (fun j hj => (Finset.mem_singleton.1 hj).le)
  simpa using h

lemma incLen_succ {n : ℕ} (b : Fin n → ℝ) (i j : Fin n) (hij : i < j) (hlt : b i < b j) :
    incLen b i < incLen b j := by
  obtain ⟨S, hch, hiS, htop, hcard⟩ := exists_chain_eq b i
  have hjS : j ∉ S := fun h => absurd (htop j h) (not_le.2 hij)
  have hle := le_incLen b j (insert j S) (fun x hx y hy hxy => by
      rcases Finset.mem_insert.1 hx with hx' | hx' <;> rcases Finset.mem_insert.1 hy with hy' | hy'
      · rw [hx', hy'] at hxy
        exact absurd hxy (lt_irrefl _)
      · rw [hx'] at hxy
        exact absurd (lt_of_lt_of_le hxy (le_trans (htop y hy') hij.le)) (lt_irrefl _)
      · rw [hy']
        rcases (htop x hx').eq_or_lt with h | h
        · rw [h]; exact hlt
        · exact (hch x hx' i hiS h).trans hlt
      · exact hch x hx' y hy' hxy)
    (Finset.mem_insert_self j S)
    (fun x hx => by
      rcases Finset.mem_insert.1 hx with hx' | hx'
      · rw [hx']
      · exact (htop x hx').trans hij.le)
  rw [Finset.card_insert_of_not_mem hjS, hcard] at hle
  omega

theorem erdos_szekeres {n r s : ℕ} (a : Fin n → ℝ) (ha : Function.Injective a)
    (hn : (r - 1) * (s - 1) < n) :
    (∃ S : Finset (Fin n), S.card = r ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → a x < a y) ∨
    (∃ S : Finset (Fin n), S.card = s ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → a y < a x) := by
  by_contra hcon
  have hI : ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, x < y → a x < a y) → S.card < r := by
    intro S hS
    by_contra hle
    push_neg at hle
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hle
    exact hcon (Or.inl ⟨T, hTc, fun x hx y hy hxy => hS x (hTS hx) y (hTS hy) hxy⟩)
  have hD : ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, x < y → -a x < -a y) → S.card < s := by
    intro S hS
    by_contra hle
    push_neg at hle
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hle
    exact hcon (Or.inr ⟨T, hTc, fun x hx y hy hxy => by
      have := hS x (hTS hx) y (hTS hy) hxy
      linarith⟩)
  have hL : ∀ i, incLen a i < r := fun i => by
    obtain ⟨S, hch, _, _, hc⟩ := exists_chain_eq a i
    rw [← hc]
    exact hI S hch
  have hM : ∀ i, incLen (fun k => -a k) i < s := fun i => by
    obtain ⟨S, hch, _, _, hc⟩ := exists_chain_eq (fun k => -a k) i
    rw [← hc]
    exact hD S hch
  have hpair : ∀ i j : Fin n, i < j →
      incLen a i ≠ incLen a j ∨ incLen (fun k => -a k) i ≠ incLen (fun k => -a k) j := by
    intro i j hij
    rcases lt_or_gt_of_ne (fun h => (ne_of_lt hij) (ha h)) with h | h
    · left
      exact ne_of_lt (incLen_succ a i j hij h)
    · right
      exact ne_of_lt (incLen_succ (fun k => -a k) i j hij (by show -a i < -a j; linarith))
  have hmaps : ∀ i ∈ (univ : Finset (Fin n)),
      (fun i => (incLen a i, incLen (fun k => -a k) i)) i ∈
        (Finset.Icc 1 (r - 1)) ×ˢ (Finset.Icc 1 (s - 1)) := by
    intro i _
    simp only [Finset.mem_product, Finset.mem_Icc]
    have h1 := incLen_pos a i
    have h2 := incLen_pos (fun k => -a k) i
    have h3 := hL i
    have h4 := hM i
    exact ⟨⟨h1, by omega⟩, ⟨h2, by omega⟩⟩
  have hinj : Set.InjOn (fun i => (incLen a i, incLen (fun k => -a k) i))
      (univ : Finset (Fin n)) := by
    intro i _ j _ hg
    simp only [Prod.mk.injEq] at hg
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hij
    · exact (hpair i j hij).elim (fun h => h hg.1) (fun h => h hg.2)
    · exact (hpair j i hij).elim (fun h => h hg.1.symm) (fun h => h hg.2.symm)
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_product, Nat.card_Icc] at hcard
  exact absurd hcard (not_le.2 hn)

end ErdosSzekeres
