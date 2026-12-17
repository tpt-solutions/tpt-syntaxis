import Mathlib

-- C16: Infinite Ramsey theorem for pairs. Every 2-colouring of the pairs of natural numbers has an
-- infinite homogeneous set. Mathlib has the finite Ramsey material only as a Hales–Jewett/Hindman
-- development, with no infinite pair-colouring statement (grep: no matches).

theorem infinite_refine (c : ℕ → ℕ → Bool) (T : Set ℕ) (hT : T.Infinite) :
    ∃ T' : {S : Set ℕ // S.Infinite}, T'.1 ⊆ T ∧ ∃ b : Bool,
      ∀ x ∈ T'.1, sInf T < x ∧ c (sInf T) x = b := by
  have hU : (T \ Set.Iic (sInf T)).Infinite := hT.diff (Set.finite_Iic _)
  by_cases h1 : {x | x ∈ T \ Set.Iic (sInf T) ∧ c (sInf T) x = true}.Infinite
  · refine ⟨⟨_, h1⟩, fun x hx => hx.1.1, true, ?_⟩
    intro x hx
    exact ⟨not_le.mp (fun h => hx.1.2 (Set.mem_Iic.2 h)), hx.2⟩
  · by_cases h2 : {x | x ∈ T \ Set.Iic (sInf T) ∧ c (sInf T) x = false}.Infinite
    · refine ⟨⟨_, h2⟩, fun x hx => hx.1.1, false, ?_⟩
      intro x hx
      exact ⟨not_le.mp (fun h => hx.1.2 (Set.mem_Iic.2 h)), hx.2⟩
    · exfalso
      apply hU
      refine Set.Finite.subset ((Set.not_infinite.mp h1).union (Set.not_infinite.mp h2)) ?_
      intro x hx
      cases hc : c (sInf T) x
      · exact Or.inr ⟨hx, hc⟩
      · exact Or.inl ⟨hx, hc⟩

theorem infinite_ramsey_pairs (c : ℕ → ℕ → Bool) :
    ∃ (S : Set ℕ) (β : Bool), S.Infinite ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → c i j = β := by
  choose F hsub B hB using fun T : {T : Set ℕ // T.Infinite} => infinite_refine c T.1 T.2
  obtain ⟨s, hs⟩ : ∃ s : ℕ → {T : Set ℕ // T.Infinite}, ∀ n, s (n + 1) = F (s n) :=
    ⟨fun n => F^[n] ⟨Set.univ, Set.infinite_univ⟩, fun n => Function.iterate_succ_apply' F n _⟩
  have hanti : Antitone (fun n => (s n).1) := by
    apply antitone_nat_of_succ_le
    intro n
    show (s (n + 1)).1 ≤ (s n).1
    rw [hs n]
    exact hsub (s n)
  have hmem : ∀ n, sInf (s n).1 ∈ (s n).1 := fun n => Nat.sInf_mem (s n).2.nonempty
  have hlt : ∀ n x, x ∈ (s (n + 1)).1 → sInf (s n).1 < x := by
    intro n x hx
    rw [hs n] at hx
    exact (hB (s n) x hx).1
  have hcol : ∀ n x, x ∈ (s (n + 1)).1 → c (sInf (s n).1) x = B (s n) := by
    intro n x hx
    rw [hs n] at hx
    exact (hB (s n) x hx).2
  have hmono : StrictMono (fun n => sInf (s n).1) :=
    strictMono_nat_of_lt_succ (fun n => hlt n _ (hmem (n + 1)))
  have col : ∀ n m, n < m → c (sInf (s n).1) (sInf (s m).1) = B (s n) := by
    intro n m h
    exact hcol n _ (hanti (Nat.succ_le_of_lt h) (hmem m))
  obtain ⟨β, hβ⟩ := Finite.exists_infinite_fiber (fun n => B (s n))
  have hfib : ((fun n => B (s n)) ⁻¹' {β}).Infinite := Set.infinite_coe_iff.mp hβ
  refine ⟨(fun n => sInf (s n).1) '' ((fun n => B (s n)) ⁻¹' {β}), β,
    Set.Infinite.image hmono.injective.injOn hfib, ?_⟩
  rintro i ⟨n, hn, rfl⟩ j ⟨m, _, rfl⟩ hij
  have hnm : n < m := hmono.lt_iff_lt.mp hij
  rw [col n m hnm]
  simpa using hn
