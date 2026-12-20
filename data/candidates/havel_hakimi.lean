import Mathlib

open Classical

namespace HavelHakimi

noncomputable def dg {α : Type} [Fintype α] (G : SimpleGraph α) (v : α) : ℤ :=
  ∑ w, if G.Adj v w then 1 else 0

def Realizes {α : Type} [Fintype α] (d : α → ℤ) : Prop :=
  ∃ G : SimpleGraph α, ∀ v, dg G v = d v

noncomputable def switchG {α : Type} [Fintype α] (G : SimpleGraph α) (h0 j k w : α)
    (hj_ne : j ≠ h0) (hkw_ne : k ≠ w) : SimpleGraph α where
  Adj x y := (G.Adj x y ∧ ¬((x = j ∧ y = w) ∨ (x = w ∧ y = j)) ∧
      ¬((x = h0 ∧ y = k) ∨ (x = k ∧ y = h0))) ∨
    ((x = h0 ∧ y = j) ∨ (x = j ∧ y = h0)) ∨ ((x = k ∧ y = w) ∨ (x = w ∧ y = k))
  symm := by
    intro x y h
    rcases h with ⟨h1, h2, h3⟩ | h | h
    · left
      exact ⟨G.symm h1, by tauto, by tauto⟩
    · right; left; tauto
    · right; right; tauto
  loopless := by
    intro x h
    rcases h with ⟨h1, _, _⟩ | h | h
    · exact G.loopless x h1
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hj_ne (h2.symm.trans h1)
      · exact hj_ne (h1.symm.trans h2)
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hkw_ne (h1.symm.trans h2)
      · exact hkw_ne (h2.symm.trans h1)

theorem switch_adj {α : Type} [Fintype α] (G : SimpleGraph α) (h0 j k w : α)
    (hj_ne : j ≠ h0) (hkw_ne : k ≠ w) (x y : α) :
    (switchG G h0 j k w hj_ne hkw_ne).Adj x y ↔
      ((G.Adj x y ∧ ¬((x = j ∧ y = w) ∨ (x = w ∧ y = j)) ∧
        ¬((x = h0 ∧ y = k) ∨ (x = k ∧ y = h0))) ∨
      ((x = h0 ∧ y = j) ∨ (x = j ∧ y = h0)) ∨ ((x = k ∧ y = w) ∨ (x = w ∧ y = k))) :=
  Iff.rfl

theorem dg_congr {α : Type} [Fintype α] (G G' : SimpleGraph α) (v a b : α)
    (h : ∀ u, (if G'.Adj v u then (1:ℤ) else 0) =
      (if G.Adj v u then 1 else 0) + (if u = a then 1 else 0) - (if u = b then 1 else 0)) :
    dg G' v = dg G v := by
  unfold dg
  rw [Finset.sum_congr rfl (fun u _ => h u)]
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem dg_eq_card {α : Type} [Fintype α] (G : SimpleGraph α) (v : α) :
    dg G v = ((Finset.univ.filter (fun w => G.Adj v w)).card : ℤ) := by
  simp [dg, Finset.sum_boole]

theorem switch_deg {α : Type} [Fintype α] (G : SimpleGraph α) (h0 j k w : α)
    (hj0 : ¬G.Adj h0 j) (hk0 : G.Adj h0 k) (hjw : G.Adj j w) (hkw : ¬G.Adj k w)
    (hj_ne : j ≠ h0) (hkw_ne : k ≠ w) (v : α) :
    dg (switchG G h0 j k w hj_ne hkw_ne) v = dg G v := by
  have hjk : j ≠ k := by rintro rfl; exact hj0 hk0
  have hkh : k ≠ h0 := (G.ne_of_adj hk0).symm
  have hwh : w ≠ h0 := by rintro rfl; exact hj0 (G.symm hjw)
  have hjw' : j ≠ w := G.ne_of_adj hjw
  have hj0' : ¬G.Adj j h0 := fun h => hj0 (G.symm h)
  have hkw' : ¬G.Adj w k := fun h => hkw (G.symm h)
  have hk0' : G.Adj k h0 := G.symm hk0
  have hjw'' : G.Adj w j := G.symm hjw
  have hh1 : h0 ≠ j := fun h => hj_ne h.symm
  have hh2 : h0 ≠ k := fun h => hkh h.symm
  have hh3 : h0 ≠ w := fun h => hwh h.symm
  have hjk' : k ≠ j := fun h => hjk h.symm
  have hwj : w ≠ j := fun h => hjw' h.symm
  have hwk : w ≠ k := fun h => hkw_ne h.symm
  by_cases hv0 : v = h0
  · apply dg_congr G _ v j k
    intro u
    simp only [switch_adj]
    split_ifs <;> simp_all
  by_cases hvj : v = j
  · apply dg_congr G _ v h0 w
    intro u
    simp only [switch_adj]
    split_ifs <;> simp_all
  by_cases hvk : v = k
  · apply dg_congr G _ v w h0
    intro u
    simp only [switch_adj]
    split_ifs <;> simp_all
  by_cases hvw : v = w
  · apply dg_congr G _ v k j
    intro u
    simp only [switch_adj]
    split_ifs <;> simp_all
  apply dg_congr G _ v h0 h0
  intro u
  simp only [switch_adj]
  split_ifs <;> simp_all

theorem exists_w {α : Type} [Fintype α] (G : SimpleGraph α) (h0 j k : α) (hjh : j ≠ h0)
    (hj0 : ¬G.Adj h0 j) (hk0 : G.Adj h0 k) (hdeg : dg G k ≤ dg G j) :
    ∃ w, G.Adj j w ∧ w ≠ k ∧ ¬G.Adj k w := by
  by_contra hcon
  have hsub : ∀ x ∈ (Finset.univ.filter (fun x => G.Adj j x)).erase k,
      x ∈ Finset.univ.filter (fun x => G.Adj k x) := by
    intro x hx
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_contra hnk
    exact hcon ⟨x, hx.2, hx.1, hnk⟩
  rw [dg_eq_card, dg_eq_card] at hdeg
  have hdeg' : (Finset.univ.filter (fun x => G.Adj k x)).card ≤
      (Finset.univ.filter (fun x => G.Adj j x)).card := by
    exact_mod_cast hdeg
  have hh : h0 ∈ Finset.univ.filter (fun x => G.Adj k x) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact G.symm hk0
  have hh_notN : h0 ∉ Finset.univ.filter (fun x => G.Adj j x) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => hj0 (G.symm h)
  have hh_notE : h0 ∉ (Finset.univ.filter (fun x => G.Adj j x)).erase k :=
    fun h => hh_notN (Finset.mem_of_mem_erase h)
  by_cases hjk : G.Adj j k
  · have hkmem : k ∈ Finset.univ.filter (fun x => G.Adj j x) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hjk
    have hjmem : j ∈ Finset.univ.filter (fun x => G.Adj k x) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact G.symm hjk
    have hjE : j ∉ (Finset.univ.filter (fun x => G.Adj j x)).erase k := by
      intro h
      exact G.irrefl (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
    have hsub2 : insert j (insert h0 ((Finset.univ.filter (fun x => G.Adj j x)).erase k)) ⊆
        Finset.univ.filter (fun x => G.Adj k x) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hjmem
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hh
      · exact hsub x hx
    have hjE2 : j ∉ insert h0 ((Finset.univ.filter (fun x => G.Adj j x)).erase k) := by
      rw [Finset.mem_insert]; push_neg; exact ⟨hjh, hjE⟩
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_insert_of_not_mem hjE2, Finset.card_insert_of_not_mem hh_notE,
      Finset.card_erase_of_mem hkmem] at hc
    have hpos : 0 < (Finset.univ.filter (fun x => G.Adj j x)).card :=
      Finset.card_pos.mpr ⟨k, hkmem⟩
    omega
  · have hE : (Finset.univ.filter (fun x => G.Adj j x)).erase k =
        Finset.univ.filter (fun x => G.Adj j x) := by
      apply Finset.erase_eq_of_not_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hjk
    have hsub2 : insert h0 (Finset.univ.filter (fun x => G.Adj j x)) ⊆
        Finset.univ.filter (fun x => G.Adj k x) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hh
      · exact hsub x (by rw [hE]; exact hx)
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_insert_of_not_mem hh_notN] at hc
    omega

theorem sum_lt (n m : ℕ) (hm : m ≤ n) :
    ∑ i : Fin n, (if (i:ℕ) < m then (1:ℤ) else 0) = m := by
  have h := Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < m then (1:ℤ) else 0) n
  rw [h, Finset.sum_boole]
  have hf : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf]; simp

def hubDeg {n : ℕ} (m : ℕ) (e : Fin n → ℤ) : Option (Fin n) → ℤ
  | none => (m : ℤ)
  | some i => e i

theorem dg_none {n : ℕ} (G : SimpleGraph (Option (Fin n))) :
    dg G none = ∑ i : Fin n, (if G.Adj none (some i) then (1:ℤ) else 0) := by
  unfold dg
  rw [Fintype.sum_option]
  simp [G.irrefl]

theorem dg_some {n : ℕ} (G : SimpleGraph (Option (Fin n))) (v : Fin n) :
    dg G (some v) = (if G.Adj (some v) none then (1:ℤ) else 0) +
      dg (G.comap (fun i : Fin n => some i)) v := by
  unfold dg
  rw [Fintype.sum_option]
  rfl

theorem full_hub {n : ℕ} (m : ℕ) (hm : m ≤ n) (e : Fin n → ℤ) (he : Antitone e) :
    ∀ c : ℕ, ∀ G : SimpleGraph (Option (Fin n)), (∀ v, dg G v = hubDeg m e v) →
      (Finset.univ.filter (fun i : Fin n => (i:ℕ) < m ∧ ¬ G.Adj none (some i))).card = c →
      ∃ G' : SimpleGraph (Option (Fin n)), (∀ v, dg G' v = hubDeg m e v) ∧
        ∀ i : Fin n, (i:ℕ) < m → G'.Adj none (some i) := by
  intro c
  refine Nat.strong_induction_on c ?_
  intro c ih G hG hc
  by_cases hall : ∀ i : Fin n, (i:ℕ) < m → G.Adj none (some i)
  · exact ⟨G, hG, hall⟩
  push_neg at hall
  obtain ⟨j, hjm, hjn⟩ := hall
  have hk : ∃ k : Fin n, ¬ (k:ℕ) < m ∧ G.Adj none (some k) := by
    by_contra hno
    have hno' : ∀ k : Fin n, ¬ (k:ℕ) < m → ¬ G.Adj none (some k) :=
      fun k hk1 hk2 => hno ⟨k, hk1, hk2⟩
    have h1 := dg_none G
    rw [hG none] at h1
    simp only [hubDeg] at h1
    have hle : ∀ i : Fin n, (if G.Adj none (some i) then (1:ℤ) else 0) ≤
        (if (i:ℕ) < m then 1 else 0) - (if i = j then 1 else 0) := by
      intro i
      by_cases hi : (i:ℕ) < m
      · by_cases hij : i = j
        · subst hij
          simp [hjn, hi]
        · by_cases ha : G.Adj none (some i) <;> simp [ha, hi, hij]
      · have hij : i ≠ j := fun h => hi (by rw [h]; exact hjm)
        rw [if_neg (hno' i hi), if_neg hij]
        split_ifs <;> norm_num
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hle i)
    have hj1 : ∑ i : Fin n, (if i = j then (1:ℤ) else 0) = 1 := by simp
    rw [Finset.sum_sub_distrib, sum_lt n m hm, hj1] at hsum
    linarith
  obtain ⟨k, hkm, hkadj⟩ := hk
  have hjk : j < k := by
    show (j:ℕ) < (k:ℕ)
    omega
  have hdeg_le : dg G (some k) ≤ dg G (some j) := by
    rw [hG (some k), hG (some j)]
    exact he hjk.le
  obtain ⟨w, hjw, hwk, hkw⟩ :=
    exists_w G none (some j) (some k) (Option.some_ne_none _) hjn hkadj hdeg_le
  have hjne : some j ≠ none := Option.some_ne_none _
  have hkwne : some k ≠ w := fun h => hwk h.symm
  have hG' : ∀ v, dg (switchG G none (some j) (some k) w hjne hkwne) v = hubDeg m e v := by
    intro v
    rw [switch_deg G none (some j) (some k) w hjn hkadj hjw hkw hjne hkwne v]
    exact hG v
  have hwN : w ≠ none := by
    rintro rfl
    exact hjn (G.symm hjw)
  have hadj' : ∀ x : Fin n, (switchG G none (some j) (some k) w hjne hkwne).Adj none (some x) ↔
      ((G.Adj none (some x) ∧ x ≠ k) ∨ x = j) := by
    intro x
    rw [switch_adj]
    simp [hwN, hwN.symm]
  have hsub : Finset.univ.filter (fun i : Fin n => (i:ℕ) < m ∧
      ¬ (switchG G none (some j) (some k) w hjne hkwne).Adj none (some i)) ⊆
      Finset.univ.filter (fun i : Fin n => (i:ℕ) < m ∧ ¬ G.Adj none (some i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨hxm, hxn⟩ := hx
    rw [hadj'] at hxn
    have hxk : x ≠ k := fun h => hkm (by rw [← h]; exact hxm)
    exact ⟨hxm, fun ha => hxn (Or.inl ⟨ha, hxk⟩)⟩
  have hjS : j ∈ Finset.univ.filter (fun i : Fin n => (i:ℕ) < m ∧ ¬ G.Adj none (some i)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hjm, hjn⟩
  have hjS' : j ∉ Finset.univ.filter (fun i : Fin n => (i:ℕ) < m ∧
      ¬ (switchG G none (some j) (some k) w hjne hkwne).Adj none (some i)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    exact h.2 (by rw [hadj']; exact Or.inr rfl)
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨j, hjS, hjS'⟩)
  refine ih _ ?_ _ hG' rfl
  rw [← hc]
  exact hlt

def hubG {n : ℕ} (H : SimpleGraph (Fin n)) (m : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj x y := match x, y with
    | none, some i => (i : ℕ) < m
    | some i, none => (i : ℕ) < m
    | some i, some j => H.Adj i j
    | _, _ => False
  symm := by
    rintro (_ | i) (_ | j) h
    all_goals first | exact h | exact H.symm h
  loopless := by
    rintro (_ | i) h
    all_goals first | exact h | exact H.irrefl h

theorem hubG_adj_some_none {n m : ℕ} (H : SimpleGraph (Fin n)) (i : Fin n) :
    (hubG H m).Adj (some i) none ↔ (i:ℕ) < m := Iff.rfl

theorem hubG_adj_none_some {n m : ℕ} (H : SimpleGraph (Fin n)) (i : Fin n) :
    (hubG H m).Adj none (some i) ↔ (i:ℕ) < m := Iff.rfl

theorem dg_hubG_none {n m : ℕ} (H : SimpleGraph (Fin n)) (hm : m ≤ n) :
    dg (hubG H m) none = m := by
  rw [dg_none]
  have hc : ∀ i : Fin n, (if (hubG H m).Adj none (some i) then (1:ℤ) else 0) =
      if (i:ℕ) < m then 1 else 0 := fun i => by simp only [hubG_adj_none_some]
  simp only [hc]
  exact sum_lt n m hm

theorem dg_hubG_some {n m : ℕ} (H : SimpleGraph (Fin n)) (i : Fin n) :
    dg (hubG H m) (some i) = (if (i:ℕ) < m then 1 else 0) + dg H i := by
  have hc : (hubG H m).comap (fun i : Fin n => some i) = H := by
    ext a b
    exact Iff.rfl
  rw [dg_some, hc]
  simp only [hubG_adj_some_none]

theorem hh_iff {n : ℕ} (m : ℕ) (hm : m ≤ n) (e : Fin n → ℤ) (he : Antitone e) :
    Realizes (hubDeg m e) ↔
      Realizes (fun i : Fin n => e i - if (i:ℕ) < m then 1 else 0) := by
  constructor
  · rintro ⟨G, hG⟩
    obtain ⟨G', hG', htop⟩ := full_hub m hm e he _ G hG rfl
    have hexact : ∀ i : Fin n, (if G'.Adj none (some i) then (1:ℤ) else 0) =
        if (i:ℕ) < m then 1 else 0 := by
      have h1 := dg_none G'
      rw [hG' none] at h1
      simp only [hubDeg] at h1
      have hnn : ∀ i ∈ Finset.univ, (0:ℤ) ≤ (if G'.Adj none (some i) then (1:ℤ) else 0) -
          (if (i:ℕ) < m then 1 else 0) := by
        intro i _
        by_cases hi : (i:ℕ) < m
        · have ha := htop i hi
          simp [ha, hi]
        · by_cases ha : G'.Adj none (some i) <;> simp [ha, hi]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by
        rw [Finset.sum_sub_distrib, sum_lt n m hm]; linarith)
      intro i
      have := hzero i (Finset.mem_univ i)
      linarith
    have hadjc : ∀ i : Fin n, G'.Adj (some i) none ↔ (i:ℕ) < m := by
      intro i
      constructor
      · intro h
        by_contra hc
        have hn := G'.symm h
        have := hexact i
        rw [if_pos hn, if_neg hc] at this
        norm_num at this
      · intro hi
        exact G'.symm (htop i hi)
    refine ⟨SimpleGraph.comap (fun i : Fin n => some i) G', fun i => ?_⟩
    have h2 := dg_some G' i
    rw [hG' (some i)] at h2
    simp only [hubDeg] at h2
    have hite : (if G'.Adj (some i) none then (1:ℤ) else 0) =
        if (i:ℕ) < m then 1 else 0 := by
      simp only [hadjc i]
    rw [hite] at h2
    show dg _ i = e i - if (i:ℕ) < m then 1 else 0
    linarith
  · rintro ⟨H, hH⟩
    refine ⟨hubG H m, fun v => ?_⟩
    cases v with
    | none => rw [dg_hubG_none H hm]; rfl
    | some i =>
      rw [dg_hubG_some H i, hH i]
      dsimp only [hubDeg]
      ring

end HavelHakimi
