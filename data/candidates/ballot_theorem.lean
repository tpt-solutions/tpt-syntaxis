import Mathlib

open Finset
open scoped Classical

namespace BallotTheorem

/-- Number of trues in a word. -/
def ones {m : ℕ} (w : Fin m → Bool) : ℕ := (univ.filter fun i => w i = true).card

/-- Balance after the first k letters: (#true − #false) among positions < k. -/
def bal {m : ℕ} (w : Fin m → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin m, if (i : ℕ) < k then (if w i then 1 else -1) else 0

/-- Ballot condition: every nonempty prefix has strictly more trues than falses. -/
def Ballot {m : ℕ} (w : Fin m → Bool) : Prop :=
  ∀ k, 1 ≤ k → k ≤ m → 0 < bal w k

/-- Number of words of length m with k trues that satisfy the ballot condition. -/
noncomputable def G (m k : ℕ) : ℕ :=
  (univ.filter fun w : Fin m → Bool => ones w = k ∧ Ballot w).card

theorem ones_le {m : ℕ} (w : Fin m → Bool) : ones w ≤ m := by
  unfold ones
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem bal_full {m : ℕ} (w : Fin m → Bool) : bal w m = 2 * (ones w : ℤ) - m := by
  unfold bal ones
  have h : ∀ i : Fin m, (if (i : ℕ) < m then (if w i then (1 : ℤ) else -1) else 0)
      = 2 * (if w i = true then 1 else 0) - 1 := by
    intro i
    have := i.isLt
    by_cases hw : w i = true <;> simp [hw, this]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp

theorem bal_snoc_of_le {m : ℕ} (u : Fin m → Bool) (x : Bool) (k : ℕ) (hk : k ≤ m) :
    bal (Fin.snoc (α := fun _ => Bool) u x : Fin (m + 1) → Bool) k = bal u k := by
  unfold bal
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, show ¬ (m < k) by omega]

theorem ones_snoc {m : ℕ} (u : Fin m → Bool) (x : Bool) :
    ones (Fin.snoc (α := fun _ => Bool) u x : Fin (m + 1) → Bool)
      = ones u + (if x then 1 else 0) := by
  unfold ones
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, add_comm]

theorem ballot_snoc {m : ℕ} (u : Fin m → Bool) (x : Bool) :
    Ballot (Fin.snoc (α := fun _ => Bool) u x : Fin (m + 1) → Bool) ↔
      Ballot u ∧ 0 < bal (Fin.snoc (α := fun _ => Bool) u x : Fin (m + 1) → Bool) (m + 1) := by
  constructor
  · intro h
    refine ⟨fun k h1 h2 => ?_, h (m + 1) (by omega) le_rfl⟩
    rw [← bal_snoc_of_le u x k h2]
    exact h k h1 (by omega)
  · rintro ⟨hu, hl⟩ k h1 h2
    rcases Nat.lt_or_ge m k with hk | hk
    · obtain rfl : k = m + 1 := by omega
      exact hl
    · rw [bal_snoc_of_le u x k hk]
      exact hu k h1 hk

theorem cond_snoc (m k : ℕ) (u : Fin m → Bool) (x : Bool) :
    (ones (Fin.snoc (α := fun _ => Bool) u x : Fin (m + 1) → Bool) = k ∧
        Ballot (Fin.snoc (α := fun _ => Bool) u x : Fin (m + 1) → Bool)) ↔
      (ones u + (if x then 1 else 0) = k ∧ Ballot u ∧ m + 1 < 2 * k) := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [ballot_snoc] at h2
    obtain ⟨hu, hl⟩ := h2
    rw [bal_full, h1] at hl
    rw [ones_snoc] at h1
    refine ⟨h1, hu, ?_⟩
    push_cast at hl
    omega
  · rintro ⟨h1, hu, hk⟩
    refine ⟨by rw [ones_snoc]; exact h1, ?_⟩
    rw [ballot_snoc]
    refine ⟨hu, ?_⟩
    rw [bal_full, ones_snoc, h1]
    push_cast
    omega

theorem G_eq_sum (m j : ℕ) :
    G m j = ∑ u : Fin m → Bool, if ones u = j ∧ Ballot u then 1 else 0 := by
  unfold G
  rw [Finset.card_filter]

theorem G_gt (m k : ℕ) (h : m < k) : G m k = 0 := by
  unfold G
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hw
  have := ones_le w
  have := hw.1
  omega

theorem G_zero : G 0 0 = 1 := by
  unfold G
  have : univ.filter (fun w : Fin 0 → Bool => ones w = 0 ∧ Ballot w) = univ :=
    Finset.filter_true_of_mem (fun w _ => ⟨by simp [ones], fun k h1 h2 => by omega⟩)
  rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp

theorem G_succ (m k : ℕ) :
    G (m + 1) k = if m + 1 < 2 * k then G m (k - 1) + G m k else 0 := by
  have hE : ∀ (x : Bool) (u : Fin m → Bool),
      (Fin.snocEquiv (fun _ : Fin (m + 1) => Bool)) (x, u)
        = Fin.snoc (α := fun _ => Bool) u x := fun _ _ => rfl
  rw [G_eq_sum (m + 1) k, ← (Fin.snocEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [hE, cond_snoc]
  rw [G_eq_sum m (k - 1), G_eq_sum m k]
  by_cases hk : m + 1 < 2 * k
  · have hk1 : ∀ u : Fin m → Bool, (ones u + 1 = k ↔ ones u = k - 1) := fun u => by omega
    simp [hk, hk1]
  · simp [hk]

theorem G_diag (a : ℕ) : G a a = 1 := by
  induction a with
  | zero => exact G_zero
  | succ a ih =>
    rw [G_succ, if_pos (by omega), Nat.add_sub_cancel, G_gt a (a + 1) (by omega), ih]

theorem alg (A B N1 N2 C1 C2 : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : (A + B + 1) * N1 = (A - B - 1) * C1)
    (h2 : (A + B + 1) * N2 = (A - B + 1) * C2)
    (h3 : (A + 1) * C2 = (B + 1) * C1) :
    (A + B + 2) * (N1 + N2) = (A - B) * (C1 + C2) := by
  have ht : A + B + 1 ≠ 0 := ne_of_gt (by linarith)
  have key : (A + B + 1) * ((A + B + 2) * (N1 + N2) - (A - B) * (C1 + C2)) = 0 := by
    linear_combination (A + B + 2) * h1 + (A + B + 2) * h2 + 2 * h3
  have := (mul_eq_zero.mp key).resolve_left ht
  linarith

theorem ballot_aux (n : ℕ) : ∀ a b : ℕ, a + b ≤ n → b ≤ a →
    ((a : ℤ) + b) * (G (a + b) a : ℤ) = ((a : ℤ) - b) * ((a + b).choose a : ℤ) := by
  induction n with
  | zero =>
    intro a b h _
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    simp [G_zero]
  | succ n ih =>
    intro a b hn hba
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [G_diag]
    rcases Nat.lt_or_ge b a with hlt | heq
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hrec : G (a' + 1 + (b' + 1)) (a' + 1) = G (a' + b' + 1) a' + G (a' + b' + 1) (a' + 1) := by
        have := G_succ (a' + b' + 1) (a' + 1)
        rw [if_pos (by omega), Nat.add_sub_cancel] at this
        have e : a' + 1 + (b' + 1) = a' + b' + 1 + 1 := by omega
        rw [e]
        exact this
      have ih1 := ih a' (b' + 1) (by omega) (by omega)
      have ih2 := ih (a' + 1) b' (by omega) (by omega)
      push_cast at ih1 ih2
      have e1 : a' + (b' + 1) = a' + b' + 1 := by omega
      have e2 : a' + 1 + b' = a' + b' + 1 := by omega
      rw [e1] at ih1
      rw [e2] at ih2
      have hP : ((a' + 1 + (b' + 1)).choose (a' + 1) : ℤ)
          = ((a' + b' + 1).choose a' : ℤ) + ((a' + b' + 1).choose (a' + 1) : ℤ) := by
        have e3 : a' + 1 + (b' + 1) = (a' + b' + 1) + 1 := by omega
        rw [e3, Nat.choose_succ_succ]
        push_cast
        ring
      have hb : (a' + b' + 1).choose (a' + 1) * (a' + 1) = (a' + b' + 1).choose a' * (b' + 1) := by
        rw [Nat.choose_succ_right_eq]
        congr 1
        omega
      have hb' : ((a' + b' + 1).choose (a' + 1) : ℤ) * ((a' : ℤ) + 1)
          = ((a' + b' + 1).choose a' : ℤ) * ((b' : ℤ) + 1) := by
        exact_mod_cast hb
      have key := alg (a' : ℤ) (b' : ℤ) (G (a' + b' + 1) a') (G (a' + b' + 1) (a' + 1))
        ((a' + b' + 1).choose a' : ℤ) ((a' + b' + 1).choose (a' + 1) : ℤ)
        (by positivity) (by positivity)
        (by linear_combination ih1) (by linear_combination ih2) (by linear_combination hb')
      rw [hrec]
      push_cast
      rw [hP]
      linear_combination key
    · obtain rfl : b = a := by omega
      have h0 : G (b + b) b = 0 := by
        obtain ⟨m, hm⟩ : ∃ m, b + b = m + 1 := ⟨b + b - 1, by omega⟩
        rw [hm, G_succ, if_neg (by omega)]
      rw [h0]
      simp

theorem ballot_count (a b : ℕ) (hab : b ≤ a) :
    ((a : ℤ) + b) * (G (a + b) a : ℤ) = ((a : ℤ) - b) * ((a + b).choose a : ℤ) :=
  ballot_aux (a + b) a b le_rfl hab

end BallotTheorem
