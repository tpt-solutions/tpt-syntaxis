import Mathlib

open Finset

namespace EGIdent

/-- The set `T(a,b) = {1..a} ∪ {m+1..m+b}`. -/
def Tset (m a b : ℕ) : Finset ℕ := Icc 1 a ∪ Ioc m (m + b)

/-- Reduced degree of vertex `j` after one Havel–Hakimi step: `d_j - 1` on `N = {1..m}`. -/
def eRed (D : ℕ → ℕ) (m j : ℕ) : ℤ := if j ≤ m then (D j : ℤ) - 1 else (D j : ℤ)

/-- Erdős–Gallai slack of a set `S` of vertices, in the graph on `range n`. -/
def slack (D : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) : ℤ :=
  (S.card : ℤ) * ((S.card : ℤ) - 1) + ∑ j ∈ range n \ S, min (D j : ℤ) (S.card : ℤ)
    - ∑ j ∈ S, (D j : ℤ)

/-- `Φ(T)` for the reduced sequence, with `T = T(a,b)`, `k = a + b`. -/
def Phi (D : ℕ → ℕ) (n m a b : ℕ) : ℤ :=
  ((a + b : ℕ) : ℤ) * (((a + b : ℕ) : ℤ) - 1)
    + ∑ j ∈ Icc 1 (n - 1) \ Tset m a b, min (eRed D m j) ((a + b : ℕ) : ℤ)
    - ∑ j ∈ Tset m a b, eRed D m j

/-- The correction term `A = a - min(m,k) - #{j ∈ (a,m] : d_j ≤ k}`. -/
def Acnt (D : ℕ → ℕ) (m a k : ℕ) : ℤ :=
  (a : ℤ) - min (m : ℤ) (k : ℤ) - (((Ioc a m).filter fun j => D j ≤ k).card : ℤ)

/-- The count `c = #{j ∈ (m+b, n-1] : d_j ≥ k+1}`. -/
def ccnt (D : ℕ → ℕ) (n m b k : ℕ) : ℤ :=
  (((Ioc (m + b) (n - 1)).filter fun j => k + 1 ≤ D j).card : ℤ)

section

variable {D : ℕ → ℕ} {n m a b : ℕ}

lemma disjPR1 (ha : a ≤ m) : Disjoint (Icc 1 a) (Ioc m (m + b)) := by
  rw [disjoint_left]
  intro x hx hy
  simp only [mem_Icc, mem_Ioc] at hx hy
  omega

lemma disjQR2 (_hb : m + b ≤ n - 1) : Disjoint (Ioc a m) (Ioc (m + b) (n - 1)) := by
  rw [disjoint_left]
  intro x hx hy
  simp only [mem_Ioc] at hx hy
  omega

lemma zero_not_T : 0 ∉ Tset m a b := by
  simp [Tset]

lemma zero_not_QR2 : 0 ∉ Ioc a m ∪ Ioc (m + b) (n - 1) := by
  simp

lemma card_T (ha : a ≤ m) : (Tset m a b).card = a + b := by
  unfold Tset
  rw [card_union_of_disjoint (disjPR1 ha)]
  simp

lemma compl1 (hn : 1 ≤ n) (ha : a ≤ m) (hb : m + b ≤ n - 1) :
    range n \ Tset m a b = insert 0 (Ioc a m ∪ Ioc (m + b) (n - 1)) := by
  ext x
  simp only [Tset, mem_sdiff, mem_range, mem_union, mem_Icc, mem_Ioc, mem_insert]
  omega

lemma compl2 (ha : a ≤ m) (hb : m + b ≤ n - 1) :
    Icc 1 (n - 1) \ Tset m a b = Ioc a m ∪ Ioc (m + b) (n - 1) := by
  ext x
  simp only [Tset, mem_sdiff, mem_Icc, mem_union, mem_Ioc]
  omega

lemma compl3 (hn : 1 ≤ n) (ha : a ≤ m) (hb : m + b ≤ n - 1) :
    range n \ insert 0 (Tset m a b) = Ioc a m ∪ Ioc (m + b) (n - 1) := by
  ext x
  simp only [Tset, mem_sdiff, mem_range, mem_insert, mem_union, mem_Icc, mem_Ioc]
  omega

/-- Sum over `P = {1..a}` of the reduced degrees. -/
lemma sum_P_e (ha : a ≤ m) :
    ∑ j ∈ Icc 1 a, eRed D m j = ∑ j ∈ Icc 1 a, (D j : ℤ) - (a : ℤ) := by
  have h : ∀ j ∈ Icc 1 a, eRed D m j = (D j : ℤ) - 1 := by
    intro j hj
    simp only [mem_Icc] at hj
    unfold eRed
    rw [if_pos (by omega)]
  rw [sum_congr rfl h, sum_sub_distrib]
  simp

/-- On a set of indices all larger than `m`, reduced degrees equal the original ones. -/
lemma sum_eRed_gt {s : Finset ℕ} (h : ∀ j ∈ s, m < j) :
    ∑ j ∈ s, eRed D m j = ∑ j ∈ s, (D j : ℤ) := by
  apply sum_congr rfl
  intro j hj
  unfold eRed
  rw [if_neg (by have := h j hj; omega)]

lemma sum_min_eRed_gt {s : Finset ℕ} (h : ∀ j ∈ s, m < j) (k : ℕ) :
    ∑ j ∈ s, min (eRed D m j) (k : ℤ) = ∑ j ∈ s, min (D j : ℤ) (k : ℤ) := by
  apply sum_congr rfl
  intro j hj
  unfold eRed
  rw [if_neg (by have := h j hj; omega)]

/-- Identity I, `Q`-part: `min(d_j - 1, k) = min(d_j, k) - [d_j ≤ k]` for `d_j ≥ 1`. -/
lemma sum_Q_I (hpos : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ D j) (k : ℕ) :
    ∑ j ∈ Ioc a m, min (eRed D m j) (k : ℤ)
      = ∑ j ∈ Ioc a m, min (D j : ℤ) (k : ℤ) - ∑ j ∈ Ioc a m, (if D j ≤ k then (1 : ℤ) else 0) := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  simp only [mem_Ioc] at hj
  have _h1 := hpos j (by omega) (by omega)
  have h2 : eRed D m j = (D j : ℤ) - 1 := by
    unfold eRed
    rw [if_pos (by omega)]
  rw [h2]
  split_ifs <;> omega

/-- Identity II, `Q`-part: `min(d_j - 1, k) = min(d_j, k+1) - 1` for `d_j ≥ 1`. -/
lemma sum_Q_II (hpos : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ D j) (k : ℕ) :
    ∑ j ∈ Ioc a m, min (eRed D m j) (k : ℤ)
      = ∑ j ∈ Ioc a m, min (D j : ℤ) ((k + 1 : ℕ) : ℤ) - ((Ioc a m).card : ℤ) := by
  have h : ∀ j ∈ Ioc a m, min (eRed D m j) (k : ℤ) = min (D j : ℤ) ((k + 1 : ℕ) : ℤ) - 1 := by
    intro j hj
    simp only [mem_Ioc] at hj
    have _h1 := hpos j (by omega) (by omega)
    have h2 : eRed D m j = (D j : ℤ) - 1 := by
      unfold eRed
      rw [if_pos (by omega)]
    rw [h2]
    push_cast
    omega
  rw [sum_congr rfl h, sum_sub_distrib]
  simp

/-- Identity II, `R2`-part: `min(d_j, k) = min(d_j, k+1) - [k+1 ≤ d_j]`. -/
lemma sum_R2_II (k : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, min (D j : ℤ) (k : ℤ)
      = ∑ j ∈ s, min (D j : ℤ) ((k + 1 : ℕ) : ℤ) - ∑ j ∈ s, (if k + 1 ≤ D j then (1 : ℤ) else 0) := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  push_cast
  split_ifs <;> omega

/-- Identity I. -/
theorem identI (hD0 : D 0 = m) (hpos : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ D j) (hn : 1 ≤ n)
    (ha : a ≤ m) (hb : m + b ≤ n - 1) :
    Phi D n m a b = slack D n (Tset m a b) + Acnt D m a (a + b) := by
  unfold Phi slack Acnt
  rw [compl2 ha hb, compl1 hn ha hb, card_T ha]
  unfold Tset
  simp only [sum_union (disjQR2 hb), sum_insert zero_not_QR2, sum_union (disjPR1 ha)]
  rw [hD0, sum_Q_I hpos (a + b), sum_min_eRed_gt (s := Ioc (m + b) (n - 1)) (fun j hj => by
      simp only [mem_Ioc] at hj; omega), sum_P_e ha,
    sum_eRed_gt (s := Ioc m (m + b)) (fun j hj => by simp only [mem_Ioc] at hj; omega),
    sum_boole]
  push_cast
  linarith

/-- Identity II. -/
theorem identII (hD0 : D 0 = m) (hpos : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ D j) (hn : 1 ≤ n)
    (ha : a ≤ m) (hb : m + b ≤ n - 1) :
    Phi D n m a b = slack D n (insert 0 (Tset m a b)) - 2 * (b : ℤ) - ccnt D n m b (a + b) := by
  unfold Phi slack ccnt
  rw [compl2 ha hb, compl3 hn ha hb, card_insert_of_not_mem zero_not_T, card_T ha]
  simp only [sum_union (disjQR2 hb), sum_insert zero_not_T]
  unfold Tset
  simp only [sum_union (disjPR1 ha)]
  rw [hD0, sum_Q_II hpos (a + b), sum_min_eRed_gt (s := Ioc (m + b) (n - 1)) (fun j hj => by
      simp only [mem_Ioc] at hj; omega), sum_R2_II (a + b) (Ioc (m + b) (n - 1)), sum_boole,
    sum_P_e ha, sum_eRed_gt (s := Ioc m (m + b)) (fun j hj => by simp only [mem_Ioc] at hj; omega)]
  have hcard : (((Ioc a m).card : ℕ) : ℤ) = (m : ℤ) - (a : ℤ) := by
    rw [Nat.card_Ioc, Nat.cast_sub ha]
  rw [hcard]
  push_cast
  linarith

end

section Partial

variable {D : ℕ → ℕ} {n m a b : ℕ}

lemma Tset_sub (hn : 1 ≤ n) (ha : a ≤ m) (hb : m + b ≤ n - 1) :
    Tset m a b ⊆ range n := by
  intro x hx
  simp only [Tset, mem_union, mem_Icc, mem_Ioc, mem_range] at hx ⊢
  omega

lemma insert_zero_sub (hn : 1 ≤ n) (ha : a ≤ m) (hb : m + b ≤ n - 1) :
    insert 0 (Tset m a b) ⊆ range n := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · simp only [mem_range]; omega
  · exact Tset_sub hn ha hb hx

/-- Partial lemma, case `A ≥ 0`. Uses Erdős–Gallai for `T(a,b)` (slack ≥ 0). -/
theorem partial_of_A (hEG : ∀ S ⊆ range n, 0 ≤ slack D n S)
    (hD0 : D 0 = m) (hpos : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ D j) (hn : 1 ≤ n)
    (ha : a ≤ m) (hb : m + b ≤ n - 1) (hA : 0 ≤ Acnt D m a (a + b)) :
    0 ≤ Phi D n m a b := by
  rw [identI hD0 hpos hn ha hb]
  have h1 := hEG (Tset m a b) (Tset_sub hn ha hb)
  linarith

/-- Partial lemma, case `b = 0` and `c = 0`. Uses Erdős–Gallai for `{0} ∪ T(a,b)`. -/
theorem partial_of_bc (hEG : ∀ S ⊆ range n, 0 ≤ slack D n S)
    (hD0 : D 0 = m) (hpos : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ D j) (hn : 1 ≤ n)
    (ha : a ≤ m) (hb : m + b ≤ n - 1) (hb0 : b = 0) (hc : ccnt D n m b (a + b) = 0) :
    0 ≤ Phi D n m a b := by
  subst hb0
  rw [identII hD0 hpos hn ha hb]
  have h1 := hEG (insert 0 (Tset m a 0)) (insert_zero_sub hn ha hb)
  rw [hc]
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  linarith

/-- The partial lemma: `Φ(T(a,b)) ≥ 0` whenever `A ≥ 0`, or `b = 0` and `c = 0`. -/
theorem partial_lemma (hEG : ∀ S ⊆ range n, 0 ≤ slack D n S)
    (hD0 : D 0 = m) (hpos : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ D j) (hn : 1 ≤ n)
    (ha : a ≤ m) (hb : m + b ≤ n - 1)
    (hcase : 0 ≤ Acnt D m a (a + b) ∨ (b = 0 ∧ ccnt D n m b (a + b) = 0)) :
    0 ≤ Phi D n m a b := by
  rcases hcase with hA | ⟨hb0, hc⟩
  · exact partial_of_A hEG hD0 hpos hn ha hb hA
  · exact partial_of_bc hEG hD0 hpos hn ha hb hb0 hc

end Partial

end EGIdent
