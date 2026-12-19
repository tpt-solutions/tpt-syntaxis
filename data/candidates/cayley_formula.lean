import Mathlib

open SimpleGraph Classical

namespace CayleyPrufer

noncomputable section

def IsTreeOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∀ a b, G.Adj a b → a ∈ S ∧ b ∈ S) ∧ (∀ a ∈ S, ∀ b ∈ S, G.Reachable a b) ∧
    G.IsAcyclic ∧ S.Nonempty

def attach {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) (hxy : x ≠ y) : SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  symm := fun a b h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  loopless := fun a h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.irrefl h
    · exact hxy (h1.symm.trans h2)
    · exact hxy (h2.symm.trans h1)

theorem nbr_x {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x y : Fin n}
    (hxy : x ≠ y) (hE : ∀ a b, G.Adj a b → a ∈ S ∧ b ∈ S) (hx : x ∉ S)
    {z : Fin n} (h : (attach G x y hxy).Adj x z) : z = y := by
  rcases h with h | ⟨_, h2⟩ | ⟨h1, _⟩
  · exact absurd (hE x z h).1 hx
  · exact h2
  · exact absurd h1 hxy

theorem bridge_walk {n : ℕ} {G : SimpleGraph (Fin n)} (hA : G.IsAcyclic) {v w : Fin n}
    (h : G.Adj v w) (p : G.Walk v w) : s(v, w) ∈ p.edges :=
  (isBridge_iff_adj_and_forall_walk_mem_edges.mp ((isAcyclic_iff_forall_adj_isBridge.mp hA) h)).2 p

theorem no_mid {V : Type*} {G : SimpleGraph V} {v : V}
    (hleaf : ∀ z w, G.Adj v z → G.Adj v w → z = w) :
    ∀ {x y : V} (p : G.Walk x y), p.IsPath → x ≠ v → y ≠ v → v ∉ p.support := by
  intro x y p
  induction p with
  | nil => intro _ hx _ hv; simp at hv; exact hx hv.symm
  | @cons x z y h q ih =>
    intro hp hx hy hv
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with hv | hv
    · exact hx hv.symm
    by_cases hzv : z = v
    · subst hzv
      cases q with
      | nil => exact hy rfl
      | @cons _ w _ h' q' =>
        have hxw : x = w := hleaf x w h.symm h'
        apply hp.2
        rw [Walk.support_cons, hxw]
        exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
    · exact ih hp.1 hzv hy hv

theorem attach_isTreeOn {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hT : IsTreeOn G S) {x y : Fin n} (hxy : x ≠ y) (hx : x ∉ S) (hy : y ∈ S) :
    IsTreeOn (attach G x y hxy) (insert x S) := by
  obtain ⟨hE, hR, hA, hne⟩ := hT
  set R := attach G x y hxy with hRdef
  have hGR : ∀ a b, G.Adj a b → R.Adj a b := fun a b h => Or.inl h
  have hEdges : ∀ a b, R.Adj a b → a ∈ insert x S ∧ b ∈ insert x S := by
    intro a b h
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Finset.mem_insert_of_mem (hE a b h).1, Finset.mem_insert_of_mem (hE a b h).2⟩
    · exact ⟨h1 ▸ Finset.mem_insert_self _ _, h2 ▸ Finset.mem_insert_of_mem hy⟩
    · exact ⟨h1 ▸ Finset.mem_insert_of_mem hy, h2 ▸ Finset.mem_insert_self _ _⟩
  have hToY : ∀ a ∈ S, R.Reachable a y := fun a ha => (hR a ha y hy).mono (fun _ _ h => hGR _ _ h)
  have hReach : ∀ a ∈ insert x S, ∀ b ∈ insert x S, R.Reachable a b := by
    have hXY : R.Reachable x y := Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hall : ∀ a ∈ insert x S, R.Reachable a y := by
      intro a ha
      rcases Finset.mem_insert.mp ha with h | h
      · rw [h]; exact hXY
      · exact hToY a h
    intro a ha b hb
    exact (hall a ha).trans (hall b hb).symm
  have hleaf : ∀ z w, R.Adj x z → R.Adj x w → z = w := fun z w hz hw =>
    (nbr_x hxy hE hx hz).trans (nbr_x hxy hE hx hw).symm
  have hcaseA : ∀ v w, G.Adj v w → ∀ p : R.Walk v w, s(v, w) ∈ p.edges := by
    intro v w hvw p
    by_contra hn
    set q := p.bypass with hqdef
    have hq : q.IsPath := p.bypass_isPath
    have hqe : ∀ e ∈ q.edges, e ∈ p.edges := fun e he => p.edges_bypass_subset he
    have hvS := (hE v w hvw).1
    have hwS := (hE v w hvw).2
    have hvx : v ≠ x := fun h => hx (h ▸ hvS)
    have hwx : w ≠ x := fun h => hx (h ▸ hwS)
    have hxq : x ∉ q.support := no_mid hleaf q hq hvx hwx
    have hsub : ∀ e ∈ q.edges, e ∈ G.edgeSet := by
      intro e he
      have hRe := q.edges_subset_edgeSet he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at hRe ⊢
        have ha : a ∈ q.support := q.fst_mem_support_of_mem_edges he
        have hb : b ∈ q.support := q.snd_mem_support_of_mem_edges he
        have hax : a ≠ x := fun h => hxq (h ▸ ha)
        have hbx : b ≠ x := fun h => hxq (h ▸ hb)
        rcases hRe with h | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h
        · exact absurd h1 hax
        · exact absurd h2 hbx
    let q' : G.Walk v w := q.transfer G hsub
    have hq'e : q'.edges = q.edges := by simp [q', Walk.edges_transfer]
    have := bridge_walk hA hvw q'
    rw [hq'e] at this
    exact hn (hqe _ this)
  have hcaseB : ∀ p : R.Walk x y, s(x, y) ∈ p.edges := by
    intro p
    cases p with
    | nil => exact absurd rfl hxy
    | @cons _ z _ h q =>
      have hz : z = y := nbr_x hxy hE hx h
      subst hz
      simp
  refine ⟨hEdges, hReach, ?_, ⟨x, Finset.mem_insert_self _ _⟩⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro v w hvw
  refine isBridge_iff_adj_and_forall_walk_mem_edges.mpr ⟨hvw, fun p => ?_⟩
  by_cases hG : G.Adj v w
  · exact hcaseA v w hG p
  · rcases hvw with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h hG
    · subst h1; subst h2
      exact hcaseB p
    · subst h1; subst h2
      have := hcaseB p.reverse
      rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at this
      exact this

def delV {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ≠ v ∧ b ≠ v
  symm := fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := fun a h => G.irrefl h.1

theorem reach_del {V : Type*} {G : SimpleGraph V} {v : V} :
    ∀ {a b : V} (p : G.Walk a b), v ∉ p.support → (delV G v).Reachable a b := by
  intro a b p
  induction p with
  | nil => intro _; exact Reachable.refl _
  | @cons x z y h q ih =>
    intro hs
    rw [Walk.support_cons, List.mem_cons, not_or] at hs
    have hzv : z ≠ v := fun e => hs.2 (e ▸ q.start_mem_support)
    exact ((show (delV G v).Adj x z from ⟨h, Ne.symm hs.1, hzv⟩).reachable).trans (ih hs.2)

theorem acyc_mono {V : Type*} {G G' : SimpleGraph V} (hG : G.IsAcyclic)
    (h : ∀ a b, G'.Adj a b → G.Adj a b) : G'.IsAcyclic := by
  intro v c hc
  exact hG (c.map (⟨id, fun {a b} hab => h a b hab⟩ : G' →g G))
    (hc.map Function.injective_id)

theorem leafdel_isTreeOn {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {v : Fin n}
    (hT : IsTreeOn G S) (hleaf : ∀ z w, G.Adj v z → G.Adj v w → z = w)
    (hex : ∃ x ∈ S, x ≠ v) : IsTreeOn (delV G v) (S.erase v) := by
  obtain ⟨hE, hR, hA, _⟩ := hT
  obtain ⟨x0, hx0S, hx0v⟩ := hex
  refine ⟨?_, ?_, acyc_mono hA (fun a b h => h.1), ⟨x0, Finset.mem_erase.mpr ⟨hx0v, hx0S⟩⟩⟩
  · intro a b h
    exact ⟨Finset.mem_erase.mpr ⟨h.2.1, (hE a b h.1).1⟩,
      Finset.mem_erase.mpr ⟨h.2.2, (hE a b h.1).2⟩⟩
  · intro a ha b hb
    obtain ⟨hav, haS⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbv, hbS⟩ := Finset.mem_erase.mp hb
    obtain ⟨p⟩ := hR a haS b hbS
    have hp : p.bypass.IsPath := p.bypass_isPath
    have hvn : v ∉ p.bypass.support := no_mid hleaf p.bypass hp hav hbv
    exact reach_del p.bypass hvn

theorem induce_acyc {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (s : Set V) :
    (G.induce s).IsAcyclic := by
  intro v c hc
  exact hG (c.map (⟨Subtype.val, fun h => h⟩ : G.induce s →g G))
    (hc.map Subtype.val_injective)

theorem reach_induce {V : Type*} {G : SimpleGraph V} {T : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ T) (hb : b ∈ T),
      (∀ x ∈ p.support, x ∈ T) → (G.induce T).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro a b p
  induction p with
  | nil => intro ha hb _; exact Reachable.refl _
  | @cons x z y h q ih =>
    intro ha hb hs
    have hz : z ∈ T := hs z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ q.start_mem_support)
    exact ((show (G.induce T).Adj ⟨x, ha⟩ ⟨z, hz⟩ from h).reachable).trans
      (ih hz hb (fun w hw => hs w (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hw)))

theorem walk_sub {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hE : ∀ a b, G.Adj a b → a ∈ S ∧ b ∈ S) :
    ∀ {a b : Fin n} (p : G.Walk a b), a ∈ S → ∀ x ∈ p.support, x ∈ S := by
  intro a b p
  induction p with
  | nil =>
    intro ha x hx
    rw [Walk.support_nil, List.mem_singleton] at hx
    rw [hx]; exact ha
  | @cons x z y h q ih =>
    intro ha w hw
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with hw | hw
    · rw [hw]; exact ha
    · exact ih (hE x z h).2 w hw

theorem deg_one_leaf {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj] {v : V}
    (h : H.degree v = 1) : ∃ u, H.Adj v u ∧ ∀ w, H.Adj v w → w = u := by
  have h1 : (H.neighborFinset v).card = 1 := by rw [H.card_neighborFinset_eq_degree]; exact h
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
  have hmem : ∀ w, H.Adj v w ↔ w = u := fun w => by
    have := Finset.ext_iff.mp hu w
    simpa [SimpleGraph.mem_neighborFinset] using this
  exact ⟨u, (hmem u).mpr rfl, fun w hw => (hmem w).mp hw⟩

theorem exists_adj_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {v w : V} (hvw : v ≠ w) : ∃ u, G.Adj v u := by
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hvw
  | cons h _ => exact ⟨_, h⟩

theorem exists_leaf_gen {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (hV : 2 ≤ Fintype.card V) : ∃ v, G.degree v = 1 := by
  by_contra h
  push_neg at h
  have hpos : ∀ v, 2 ≤ G.degree v := by
    intro v
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    obtain ⟨u, hu⟩ := exists_adj_of_connected hG.isConnected hw.symm
    have h1 : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr ⟨u, hu⟩
    have h2 := h v
    omega
  have hsum : ∑ v, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hcard := hG.card_edgeFinset
  have hlow : ∑ _v : V, 2 ≤ ∑ v, G.degree v := Finset.sum_le_sum (fun v _ => hpos v)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlow
  omega

def leafP {n : ℕ} (G : SimpleGraph (Fin n)) (l : Fin n) : Prop :=
  ∃ u, G.Adj l u ∧ ∀ w, G.Adj l w → w = u

def nbr {n : ℕ} (G : SimpleGraph (Fin n)) (l : Fin n) : Fin n :=
  if h : ∃ u, G.Adj l u then h.choose else l

theorem nbr_spec {n : ℕ} {G : SimpleGraph (Fin n)} {l : Fin n} (h : leafP G l) :
    G.Adj l (nbr G l) ∧ ∀ w, G.Adj l w → w = nbr G l := by
  obtain ⟨u, hu, hw⟩ := h
  have hex : ∃ v, G.Adj l v := ⟨u, hu⟩
  have hc := hex.choose_spec
  unfold nbr
  rw [dif_pos hex]
  exact ⟨hc, fun w hw' => (hw w hw').trans (hw _ hc).symm⟩

theorem has_nbr {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hT : IsTreeOn G S)
    (h2 : 2 ≤ S.card) {x : Fin n} (hx : x ∈ S) : ∃ y, G.Adj x y := by
  obtain ⟨y, hyS, hyx⟩ := Finset.exists_ne_of_one_lt_card (by omega : 1 < S.card) x
  obtain ⟨p⟩ := hT.2.1 x hx y hyS
  cases p with
  | nil => exact absurd rfl hyx
  | cons h _ => exact ⟨_, h⟩

theorem leaf_exists {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hT : IsTreeOn G S) (h2 : 2 ≤ S.card) : ∃ l ∈ S, leafP G l := by
  obtain ⟨hE, hR, hA, hne⟩ := hT
  obtain ⟨x0, hx0⟩ := hne
  have hpre : (G.induce (S : Set (Fin n))).Preconnected := by
    intro a b
    obtain ⟨p⟩ := hR a.1 a.2 b.1 b.2
    exact reach_induce p a.2 b.2 (walk_sub hE p a.2)
  haveI : Nonempty (S : Set (Fin n)) := ⟨⟨x0, hx0⟩⟩
  have hHT : (G.induce (S : Set (Fin n))).IsTree :=
    ⟨(connected_iff _).mpr ⟨hpre, inferInstance⟩, induce_acyc hA _⟩
  have hcard : 2 ≤ Fintype.card (S : Set (Fin n)) := by simpa using h2
  obtain ⟨v, hv⟩ := exists_leaf_gen hHT hcard
  obtain ⟨u, hu, huniq⟩ := deg_one_leaf hv
  refine ⟨v.1, v.2, u.1, hu, fun w hw => ?_⟩
  have hwS : w ∈ S := (hE _ _ hw).2
  exact congrArg Subtype.val (huniq ⟨w, hwS⟩ hw)

theorem min_leaf {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hT : IsTreeOn G S) (h2 : 2 ≤ S.card) :
    ∃ l, l ∈ S ∧ leafP G l ∧ ∀ x ∈ S, leafP G x → l ≤ x := by
  obtain ⟨m, hm, hmf⟩ := leaf_exists hT h2
  have hne : (S.filter (leafP G)).Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, hmf⟩⟩
  exact ⟨_, Finset.mem_of_mem_filter _ (Finset.min'_mem _ hne),
    (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2,
    fun x hx hlx => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hx, hlx⟩)⟩

def enc {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : List (Fin n) :=
  if h : (S.filter (leafP G)).Nonempty ∧ 3 ≤ S.card then
    nbr G ((S.filter (leafP G)).min' h.1) ::
      enc (delV G ((S.filter (leafP G)).min' h.1)) (S.erase ((S.filter (leafP G)).min' h.1))
  else []
termination_by S.card
decreasing_by
  simp_wf
  exact Finset.card_erase_lt_of_mem (Finset.mem_of_mem_filter _ (Finset.min'_mem _ h.1))

theorem enc_small {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (h : S.card < 3) :
    enc G S = [] := by
  rw [enc, dif_neg (fun h' => absurd h'.2 (by omega))]

theorem enc_eq' {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (l : Fin n)
    (hl : l ∈ S) (hlf : leafP G l) (hmin : ∀ x ∈ S, leafP G x → l ≤ x) (h3 : 3 ≤ S.card) :
    enc G S = nbr G l :: enc (delV G l) (S.erase l) := by
  have hmem : l ∈ S.filter (leafP G) := Finset.mem_filter.mpr ⟨hl, hlf⟩
  have hne : (S.filter (leafP G)).Nonempty := ⟨l, hmem⟩
  have hm : (S.filter (leafP G)).min' hne = l :=
    le_antisymm (Finset.min'_le _ _ hmem)
      (Finset.le_min' _ _ _ (fun y hy => hmin y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2))
  rw [enc, dif_pos ⟨hne, h3⟩, hm]

theorem enc_mem {n : ℕ} (k : ℕ) : ∀ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
    S.card = k → (∀ a b, G.Adj a b → a ∈ S ∧ b ∈ S) → ∀ x ∈ enc G S, x ∈ S := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro G S hk hE x hx
  rw [enc] at hx
  split_ifs at hx with h
  · obtain ⟨hlS, hlf⟩ := Finset.mem_filter.mp (Finset.min'_mem _ h.1)
    generalize (S.filter (leafP G)).min' h.1 = l at hx hlS hlf
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (hE _ _ (nbr_spec hlf).1).2
    · have hsub : ∀ a b, (delV G l).Adj a b → a ∈ S.erase l ∧ b ∈ S.erase l := fun a b hab =>
        ⟨Finset.mem_erase.mpr ⟨hab.2.1, (hE a b hab.1).1⟩,
          Finset.mem_erase.mpr ⟨hab.2.2, (hE a b hab.1).2⟩⟩
      have hcard : (S.erase l).card < k := by rw [← hk]; exact Finset.card_erase_lt_of_mem hlS
      exact Finset.mem_of_mem_erase (ih _ hcard (delV G l) (S.erase l) rfl hsub x hx)
  · simp at hx


theorem enc_nonleaf {n : ℕ} (k : ℕ) : ∀ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
    S.card = k → IsTreeOn G S → 2 ≤ S.card → ∀ v ∈ S, ∀ a b, G.Adj v a → G.Adj v b → a ≠ b →
      v ∈ enc G S := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro G S hk hT h2 v hv a b hva hvb hab
  by_cases h3 : 3 ≤ S.card
  · obtain ⟨l, hl, hlf, hmin⟩ := min_leaf hT h2
    have uniq : ∀ z w, G.Adj l z → G.Adj l w → z = w := fun z w hz hw =>
      ((nbr_spec hlf).2 z hz).trans ((nbr_spec hlf).2 w hw).symm
    rw [enc_eq' G S l hl hlf hmin h3, List.mem_cons]
    have hvl : v ≠ l := by
      intro e
      rw [e] at hva hvb
      exact hab (uniq a b hva hvb)
    by_cases hadj : G.Adj l v
    · exact Or.inl ((nbr_spec hlf).2 v hadj)
    · have hal : a ≠ l := fun e => hadj (by rw [e] at hva; exact hva.symm)
      have hbl : b ≠ l := fun e => hadj (by rw [e] at hvb; exact hvb.symm)
      have hdT := leafdel_isTreeOn hT uniq (by
        obtain ⟨b', hb', hb'l⟩ := Finset.exists_ne_of_one_lt_card (by omega : 1 < S.card) l
        exact ⟨b', hb', hb'l⟩)
      have hcard : (S.erase l).card < k := by rw [← hk]; exact Finset.card_erase_lt_of_mem hl
      have hvS : v ∈ S.erase l := Finset.mem_erase.mpr ⟨hvl, hv⟩
      have h2' : 2 ≤ (S.erase l).card := by rw [Finset.card_erase_of_mem hl]; omega
      exact Or.inr (ih _ hcard (delV G l) (S.erase l) rfl hdT h2' v hvS a b
        ⟨hva, hvl, hal⟩ ⟨hvb, hvl, hbl⟩ hab)
  · exfalso
    have ha : a ∈ S := (hT.1 v a hva).2
    have hb : b ∈ S := (hT.1 v b hvb).2
    exact absurd (Finset.two_lt_card.mpr ⟨v, hv, a, ha, b, hb, hva.ne, hvb.ne, hab⟩) (by omega)

theorem enc_len {n : ℕ} (k : ℕ) : ∀ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
    S.card = k → IsTreeOn G S → 2 ≤ S.card → (enc G S).length + 2 = S.card := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro G S hk hT h2
  by_cases h3 : 3 ≤ S.card
  · obtain ⟨l, hl, hlf, hmin⟩ := min_leaf hT h2
    rw [enc_eq' G S l hl hlf hmin h3, List.length_cons]
    have uniq : ∀ z w, G.Adj l z → G.Adj l w → z = w := fun z w hz hw =>
      ((nbr_spec hlf).2 z hz).trans ((nbr_spec hlf).2 w hw).symm
    have hdT := leafdel_isTreeOn hT uniq (by
      obtain ⟨b', hb', hb'l⟩ := Finset.exists_ne_of_one_lt_card (by omega : 1 < S.card) l
      exact ⟨b', hb', hb'l⟩)
    have hcard : (S.erase l).card < k := by rw [← hk]; exact Finset.card_erase_lt_of_mem hl
    have h2' : 2 ≤ (S.erase l).card := by rw [Finset.card_erase_of_mem hl]; omega
    have hc := ih _ hcard (delV G l) (S.erase l) rfl hdT h2'
    have hce : (S.erase l).card = S.card - 1 := Finset.card_erase_of_mem hl
    omega
  · rw [enc_small (by omega : S.card < 3)]
    simp
    omega

def completeOn_def {n : ℕ} (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ∈ S ∧ b ∈ S ∧ a ≠ b
  symm := fun a b h => ⟨h.2.1, h.1, Ne.symm h.2.2⟩
  loopless := fun a h => h.2.2 rfl

theorem bot_tree {n : ℕ} (y : Fin n) : IsTreeOn (⊥ : SimpleGraph (Fin n)) {y} :=
  ⟨fun a b h => absurd h (by simp), fun a ha b hb => by
    rw [Finset.mem_singleton] at ha hb
    rw [ha, hb],
   isAcyclic_bot, ⟨y, Finset.mem_singleton_self y⟩⟩

theorem completeOn_tree {n : ℕ} (S : Finset (Fin n)) (h : S.card = 2) :
    IsTreeOn (completeOn_def S) S := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
  have hEq : completeOn_def ({x, y} : Finset (Fin n)) = attach ⊥ x y hxy := by
    ext a b
    constructor
    · intro h
      obtain ⟨ha, hb, hab⟩ := h
      have ha' : a = x ∨ a = y := by simpa using ha
      have hb' : b = x ∨ b = y := by simpa using hb
      rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact absurd (h1.trans h2.symm) hab
    · intro h
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.elim
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hxy⟩
      · exact ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _, hxy.symm⟩
  rw [hEq]
  exact attach_isTreeOn (bot_tree y) hxy (by simpa using hxy) (Finset.mem_singleton_self y)

def decode {n : ℕ} : Finset (Fin n) → List (Fin n) → SimpleGraph (Fin n)
  | S, [] => completeOn_def S
  | S, c :: rest =>
    if h : (S \ (c :: rest).toFinset).Nonempty then
      if hne : (S \ (c :: rest).toFinset).min' h ≠ c then
        attach (decode (S.erase ((S \ (c :: rest).toFinset).min' h)) rest)
          ((S \ (c :: rest).toFinset).min' h) c hne
      else ⊥
    else ⊥

theorem decode_cons {n : ℕ} (S : Finset (Fin n)) (c : Fin n) (rest : List (Fin n)) (l : Fin n)
    (hl : l ∈ S \ (c :: rest).toFinset) (hmin : ∀ x ∈ S \ (c :: rest).toFinset, l ≤ x)
    (hne : l ≠ c) :
    decode S (c :: rest) = attach (decode (S.erase l) rest) l c hne := by
  have h : (S \ (c :: rest).toFinset).Nonempty := ⟨l, hl⟩
  have hm : (S \ (c :: rest).toFinset).min' h = l :=
    le_antisymm (Finset.min'_le _ _ hl) (hmin _ (Finset.min'_mem _ _))
  rw [decode, dif_pos h]
  simp only [hm, dif_pos hne]

theorem out_ne {n : ℕ} (S : Finset (Fin n)) (seq : List (Fin n)) (h : seq.length < S.card) :
    (S \ seq.toFinset).Nonempty := by
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hc
  have h1 := Finset.card_le_card hc
  have h2 := List.toFinset_card_le seq
  omega

theorem decode_edges {n : ℕ} (seq : List (Fin n)) : ∀ (S : Finset (Fin n)),
    (∀ c ∈ seq, c ∈ S) → ∀ a b, (decode S seq).Adj a b → a ∈ S ∧ b ∈ S := by
  induction seq with
  | nil =>
    intro S _ a b h
    have h' : (completeOn_def S).Adj a b := h
    exact ⟨h'.1, h'.2.1⟩
  | cons c rest ih =>
    intro S hseq a b h
    have hcS : c ∈ S := hseq c (by simp)
    by_cases hdec : (S \ (c :: rest).toFinset).Nonempty
    · obtain ⟨l, hl, hmin⟩ : ∃ l, l ∈ S \ (c :: rest).toFinset ∧
          ∀ x ∈ S \ (c :: rest).toFinset, l ≤ x :=
        ⟨_, Finset.min'_mem _ hdec, fun x hx => Finset.min'_le _ _ hx⟩
      have hlS : l ∈ S := (Finset.mem_sdiff.mp hl).1
      have hlX : l ∉ (c :: rest).toFinset := (Finset.mem_sdiff.mp hl).2
      have hne : l ≠ c := fun e => hlX (List.mem_toFinset.mpr (by rw [e]; simp))
      have hrest : ∀ x ∈ rest, x ∈ S.erase l := fun x hx =>
        Finset.mem_erase.mpr ⟨fun e => hlX (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (e ▸ hx))),
          hseq x (by simp [hx])⟩
      rw [decode_cons S c rest l hl hmin hne] at h
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := ih (S.erase l) hrest a b h
        exact ⟨Finset.mem_of_mem_erase this.1, Finset.mem_of_mem_erase this.2⟩
      · exact ⟨hlS, hcS⟩
      · exact ⟨hcS, hlS⟩
    · rw [decode, dif_neg hdec] at h
      simp at h

theorem decode_tree {n : ℕ} (seq : List (Fin n)) : ∀ (S : Finset (Fin n)),
    (∀ c ∈ seq, c ∈ S) → seq.length + 2 = S.card → IsTreeOn (decode S seq) S := by
  induction seq with
  | nil =>
    intro S _ h
    simp at h
    exact completeOn_tree S (by omega)
  | cons c rest ih =>
    intro S hseq hlen
    rw [List.length_cons] at hlen
    have hcS : c ∈ S := hseq c (by simp)
    have hdec : (S \ (c :: rest).toFinset).Nonempty :=
      out_ne S (c :: rest) (by rw [List.length_cons]; omega)
    obtain ⟨l, hl, hmin⟩ : ∃ l, l ∈ S \ (c :: rest).toFinset ∧
        ∀ x ∈ S \ (c :: rest).toFinset, l ≤ x :=
      ⟨_, Finset.min'_mem _ hdec, fun x hx => Finset.min'_le _ _ hx⟩
    have hlS : l ∈ S := (Finset.mem_sdiff.mp hl).1
    have hlX : l ∉ (c :: rest).toFinset := (Finset.mem_sdiff.mp hl).2
    have hne : l ≠ c := fun e => hlX (List.mem_toFinset.mpr (by rw [e]; simp))
    have hrest : ∀ x ∈ rest, x ∈ S.erase l := fun x hx =>
      Finset.mem_erase.mpr ⟨fun e => hlX (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (e ▸ hx))),
        hseq x (by simp [hx])⟩
    rw [decode_cons S c rest l hl hmin hne]
    have hT' := ih (S.erase l) hrest (by rw [Finset.card_erase_of_mem hlS]; omega)
    have h2 := attach_isTreeOn hT' hne (by simp) (Finset.mem_erase.mpr ⟨hne.symm, hcS⟩)
    rw [Finset.insert_erase hlS] at h2
    exact h2


theorem decode_deg2 {n : ℕ} (seq : List (Fin n)) : ∀ (S : Finset (Fin n)),
    (∀ c ∈ seq, c ∈ S) → seq.length + 2 = S.card →
    ∀ x ∈ seq, ∃ a b, a ≠ b ∧ (decode S seq).Adj x a ∧ (decode S seq).Adj x b := by
  induction seq with
  | nil => intro S _ _ x hx; simp at hx
  | cons c rest ih =>
    intro S hseq hlen x hx
    rw [List.length_cons] at hlen
    have hcS : c ∈ S := hseq c (by simp)
    have hdec : (S \ (c :: rest).toFinset).Nonempty :=
      out_ne S (c :: rest) (by rw [List.length_cons]; omega)
    obtain ⟨l, hl, hmin⟩ : ∃ l, l ∈ S \ (c :: rest).toFinset ∧
        ∀ x ∈ S \ (c :: rest).toFinset, l ≤ x :=
      ⟨_, Finset.min'_mem _ hdec, fun x hx => Finset.min'_le _ _ hx⟩
    have hlS : l ∈ S := (Finset.mem_sdiff.mp hl).1
    have hlX : l ∉ (c :: rest).toFinset := (Finset.mem_sdiff.mp hl).2
    have hne : l ≠ c := fun e => hlX (List.mem_toFinset.mpr (by rw [e]; simp))
    have hrest : ∀ x ∈ rest, x ∈ S.erase l := fun x hx =>
      Finset.mem_erase.mpr ⟨fun e => hlX (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (e ▸ hx))),
        hseq x (by simp [hx])⟩
    have hcardS : rest.length + 2 = (S.erase l).card := by
      rw [Finset.card_erase_of_mem hlS]; omega
    rw [decode_cons S c rest l hl hmin hne]
    have hT' := decode_tree rest (S.erase l) hrest hcardS
    rcases List.mem_cons.mp hx with hxc | hx'
    · have hcS' : c ∈ S.erase l := Finset.mem_erase.mpr ⟨hne.symm, hcS⟩
      have h2 : 2 ≤ (S.erase l).card := by rw [← hcardS]; omega
      obtain ⟨w, hw⟩ := has_nbr hT' h2 hcS'
      have hwS : w ∈ S.erase l := (decode_edges rest (S.erase l) hrest c w hw).2
      rw [hxc]
      exact ⟨l, w, (Finset.mem_erase.mp hwS).1.symm, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl hw⟩
    · obtain ⟨a, b, hab, ha, hb⟩ := ih (S.erase l) hrest hcardS x hx'
      exact ⟨a, b, hab, Or.inl ha, Or.inl hb⟩

theorem delV_attach {n : ℕ} {G' : SimpleGraph (Fin n)} {l u : Fin n} (hne : l ≠ u)
    (hno : ∀ z, ¬ G'.Adj l z) : delV (attach G' l u hne) l = G' := by
  ext a b
  constructor
  · rintro ⟨h1, ha, hb⟩
    rcases h1 with h | ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact h
    · exact absurd rfl ha
    · exact absurd rfl hb
  · intro h
    have ha : a ≠ l := fun e => hno b (e ▸ h)
    have hb : b ≠ l := fun e => hno a (e ▸ h.symm)
    exact ⟨Or.inl h, ha, hb⟩

theorem attach_delV {n : ℕ} {G : SimpleGraph (Fin n)} {l u : Fin n} (hadj : G.Adj l u)
    (huniq : ∀ z, G.Adj l z → z = u) : attach (delV G l) l u hadj.ne = G := by
  ext a b
  constructor
  · rintro (⟨h1, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h1
    · exact hadj
    · exact hadj.symm
  · intro h
    by_cases ha : a = l
    · rw [ha] at h ⊢
      exact Or.inr (Or.inl ⟨rfl, huniq b h⟩)
    · by_cases hb : b = l
      · rw [hb] at h ⊢
        exact Or.inr (Or.inr ⟨huniq a h.symm, rfl⟩)
      · exact Or.inl ⟨h, ha, hb⟩

theorem decode_inv {n : ℕ} (seq : List (Fin n)) : ∀ (S : Finset (Fin n)),
    (∀ c ∈ seq, c ∈ S) → seq.length + 2 = S.card → enc (decode S seq) S = seq := by
  induction seq with
  | nil =>
    intro S _ h
    apply enc_small
    simp at h
    omega
  | cons c rest ih =>
    intro S hseq hlen
    rw [List.length_cons] at hlen
    have hcS : c ∈ S := hseq c (by simp)
    have hdec : (S \ (c :: rest).toFinset).Nonempty :=
      out_ne S (c :: rest) (by rw [List.length_cons]; omega)
    obtain ⟨l, hl, hmin⟩ : ∃ l, l ∈ S \ (c :: rest).toFinset ∧
        ∀ x ∈ S \ (c :: rest).toFinset, l ≤ x :=
      ⟨_, Finset.min'_mem _ hdec, fun x hx => Finset.min'_le _ _ hx⟩
    have hlS : l ∈ S := (Finset.mem_sdiff.mp hl).1
    have hlX : l ∉ (c :: rest).toFinset := (Finset.mem_sdiff.mp hl).2
    have hne : l ≠ c := fun e => hlX (List.mem_toFinset.mpr (by rw [e]; simp))
    have hrest : ∀ x ∈ rest, x ∈ S.erase l := fun x hx =>
      Finset.mem_erase.mpr ⟨fun e => hlX (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (e ▸ hx))),
        hseq x (by simp [hx])⟩
    have hcardS : rest.length + 2 = (S.erase l).card := by
      rw [Finset.card_erase_of_mem hlS]; omega
    have hedges := decode_edges rest (S.erase l) hrest
    have hnoL : ∀ z, ¬ (decode (S.erase l) rest).Adj l z := fun z hz =>
      (Finset.mem_erase.mp (hedges l z hz).1).1 rfl
    rw [decode_cons S c rest l hl hmin hne]
    have hT' := decode_tree rest (S.erase l) hrest hcardS
    have hleafT : leafP (attach (decode (S.erase l) rest) l c hne) l := by
      refine ⟨c, Or.inr (Or.inl ⟨rfl, rfl⟩), fun w hw => ?_⟩
      rcases hw with h | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd h (hnoL w)
      · exact h2
      · exact absurd h1 hne
    have hmin3 : ∀ x ∈ S, leafP (attach (decode (S.erase l) rest) l c hne) x → l ≤ x := by
      intro x hxS hxleaf
      by_contra hlt
      push_neg at hlt
      have hxX : x ∈ (c :: rest).toFinset := by
        by_contra hnX
        exact absurd (hmin x (Finset.mem_sdiff.mpr ⟨hxS, hnX⟩)) (not_le.mpr hlt)
      obtain ⟨a, b, hab, ha, hb⟩ :=
        decode_deg2 (c :: rest) S hseq (by rw [List.length_cons]; omega) x
          (List.mem_toFinset.mp hxX)
      rw [decode_cons S c rest l hl hmin hne] at ha hb
      obtain ⟨u, _, hu⟩ := hxleaf
      exact hab ((hu a ha).trans (hu b hb).symm)
    rw [enc_eq' _ S l hlS hleafT hmin3 (by omega)]
    have hnb : nbr (attach (decode (S.erase l) rest) l c hne) l = c :=
      ((nbr_spec hleafT).2 c (Or.inr (Or.inl ⟨rfl, rfl⟩))).symm
    have hdel : delV (attach (decode (S.erase l) rest) l c hne) l = decode (S.erase l) rest :=
      delV_attach hne hnoL
    rw [hnb, hdel, ih (S.erase l) hrest hcardS]


theorem decode_enc {n : ℕ} (k : ℕ) : ∀ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
    S.card = k → IsTreeOn G S → 2 ≤ S.card → decode S (enc G S) = G := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro G S hk hT h2
  by_cases h3 : 3 ≤ S.card
  · obtain ⟨l, hl, hlf, hmin⟩ := min_leaf hT h2
    have uniq : ∀ z w, G.Adj l z → G.Adj l w → z = w := fun z w hz hw =>
      ((nbr_spec hlf).2 z hz).trans ((nbr_spec hlf).2 w hw).symm
    have hex : ∃ x ∈ S, x ≠ l := by
      obtain ⟨b', hb', hb'l⟩ := Finset.exists_ne_of_one_lt_card (by omega : 1 < S.card) l
      exact ⟨b', hb', hb'l⟩
    have hT' := leafdel_isTreeOn hT uniq hex
    have hadj := (nbr_spec hlf).1
    have hu := (nbr_spec hlf).2
    have hencS := enc_eq' G S l hl hlf hmin h3
    have hEsub : ∀ a b, (delV G l).Adj a b → a ∈ S.erase l ∧ b ∈ S.erase l := fun a b hab =>
      ⟨Finset.mem_erase.mpr ⟨hab.2.1, (hT.1 a b hab.1).1⟩,
        Finset.mem_erase.mpr ⟨hab.2.2, (hT.1 a b hab.1).2⟩⟩
    have hLsub : ∀ x ∈ enc (delV G l) (S.erase l), x ∈ S.erase l := fun x hx =>
      enc_mem _ (delV G l) (S.erase l) rfl hEsub x hx
    have hl' : l ∈ S \ (enc G S).toFinset := by
      refine Finset.mem_sdiff.mpr ⟨hl, fun hm => ?_⟩
      rw [List.mem_toFinset, hencS, List.mem_cons] at hm
      rcases hm with hm | hm
      · exact hadj.ne hm
      · exact (Finset.mem_erase.mp (hLsub l hm)).1 rfl
    have hmin' : ∀ x ∈ S \ (enc G S).toFinset, l ≤ x := by
      intro x hx
      obtain ⟨hxS, hxX⟩ := Finset.mem_sdiff.mp hx
      have hxleaf : leafP G x := by
        by_contra hnl
        obtain ⟨y, hy⟩ := has_nbr hT h2 hxS
        have hw : ∃ w, G.Adj x w ∧ w ≠ y := by
          by_contra hc
          push_neg at hc
          exact hnl ⟨y, hy, hc⟩
        obtain ⟨w, hw, hwy⟩ := hw
        exact hxX (List.mem_toFinset.mpr (enc_nonleaf _ G S rfl hT h2 x hxS y w hy hw hwy.symm))
      exact hmin x hxS hxleaf
    rw [hencS] at hl' hmin' ⊢
    rw [decode_cons S (nbr G l) (enc (delV G l) (S.erase l)) l hl' hmin' hadj.ne]
    have hIH := ih _ (by rw [← hk, Finset.card_erase_of_mem hl]; omega) (delV G l) (S.erase l) rfl
      hT' (by rw [Finset.card_erase_of_mem hl]; omega)
    rw [hIH]
    exact attach_delV hadj (fun z hz => hu z hz)
  · have hc2 : S.card = 2 := by omega
    rw [enc_small (by omega : S.card < 3)]
    obtain ⟨hE, hR, hA, hne⟩ := hT
    show completeOn_def S = G
    ext a b
    constructor
    · intro h
      obtain ⟨ha, hb, hab⟩ := h
      obtain ⟨p⟩ := hR a ha b hb
      cases p with
      | nil => exact absurd rfl hab
      | @cons _ z _ h q =>
        by_cases hzb : z = b
        · rw [hzb] at h
          exact h
        · exfalso
          have hz : z ∈ S := (hE _ _ h).2
          exact absurd (Finset.two_lt_card.mpr ⟨a, ha, b, hb, z, hz, hab, G.ne_of_adj h, Ne.symm hzb⟩)
            (by omega)
    · intro h
      exact ⟨(hE _ _ h).1, (hE _ _ h).2, h.ne⟩

theorem isTreeOn_univ {n : ℕ} {G : SimpleGraph (Fin n)} (hT : G.IsTree) :
    IsTreeOn G Finset.univ := by
  haveI := hT.isConnected.nonempty
  exact ⟨fun a b _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
    fun a _ b _ => hT.isConnected.preconnected a b, hT.IsAcyclic, Finset.univ_nonempty⟩

theorem isTree_of_univ {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 0 < n)
    (hT : IsTreeOn G Finset.univ) : G.IsTree := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨(connected_iff _).mpr ⟨fun a b => hT.2.1 a (Finset.mem_univ _) b (Finset.mem_univ _), inferInstance⟩,
    hT.2.2.1⟩

theorem ofFn_cast_get {α : Type*} (L : List α) (k : ℕ) (h : L.length = k) :
    List.ofFn (fun i : Fin k => L.get (Fin.cast h.symm i)) = L := by
  subst h
  simp

theorem fin1_subsingleton (G H : SimpleGraph (Fin 1)) : G = H := by
  ext a b
  rw [Subsingleton.elim a b]
  exact ⟨fun h => (G.irrefl h).elim, fun h => (H.irrefl h).elim⟩

theorem count_fin (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {G : SimpleGraph (Fin n) // G.IsTree} = n ^ (n - 2) := by
  have hlenk : ∀ g : Fin (n - 2) → Fin n, (List.ofFn g).length + 2 = (Finset.univ : Finset (Fin n)).card := by
    intro g
    rw [List.length_ofFn, Finset.card_univ, Fintype.card_fin]
    omega
  let Φ : (Fin (n - 2) → Fin n) → {G : SimpleGraph (Fin n) // G.IsTree} := fun g =>
    ⟨decode Finset.univ (List.ofFn g), isTree_of_univ (by omega)
      (decode_tree (List.ofFn g) Finset.univ (fun c _ => Finset.mem_univ c) (hlenk g))⟩
  have hinj : Function.Injective Φ := by
    intro g h hgh
    have e1 := decode_inv (List.ofFn g) Finset.univ (fun c _ => Finset.mem_univ c) (hlenk g)
    have e2 := decode_inv (List.ofFn h) Finset.univ (fun c _ => Finset.mem_univ c) (hlenk h)
    have hd : decode Finset.univ (List.ofFn g) = decode Finset.univ (List.ofFn h) :=
      congrArg Subtype.val hgh
    rw [hd] at e1
    exact List.ofFn_injective (e1.symm.trans e2)
  have hsurj : Function.Surjective Φ := by
    intro T
    have hTon := isTreeOn_univ T.2
    have hcard2 : 2 ≤ (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; exact hn
    have hlen := enc_len _ T.1 Finset.univ rfl hTon hcard2
    rw [Finset.card_univ, Fintype.card_fin] at hlen
    have hlen' : (enc T.1 Finset.univ).length = n - 2 := by omega
    refine ⟨fun i => (enc T.1 Finset.univ).get (Fin.cast hlen'.symm i), Subtype.ext ?_⟩
    show decode Finset.univ (List.ofFn _) = T.1
    rw [ofFn_cast_get _ _ hlen']
    exact decode_enc _ T.1 Finset.univ rfl hTon hcard2
  have hcount : Nat.card {G : SimpleGraph (Fin n) // G.IsTree} = Nat.card (Fin (n - 2) → Fin n) :=
    Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩).symm
  rw [hcount, Nat.card_fun]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]

theorem cayley_formula (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {G : SimpleGraph (Fin n) // G.IsTree} = n ^ (n - 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have hsub : Subsingleton {G : SimpleGraph (Fin 1) // G.IsTree} :=
      ⟨fun A B => Subtype.ext (fin1_subsingleton A.1 B.1)⟩
    have hnon : Nonempty {G : SimpleGraph (Fin 1) // G.IsTree} :=
      ⟨⟨⊥, ⟨(connected_iff _).mpr ⟨fun a b => by
        rw [Subsingleton.elim a b], inferInstance⟩, isAcyclic_bot⟩⟩⟩
    have h1 : Nat.card {G : SimpleGraph (Fin 1) // G.IsTree} = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨hsub, hnon⟩
    rw [h1]
    norm_num
  · exact count_fin n h

end

end CayleyPrufer
