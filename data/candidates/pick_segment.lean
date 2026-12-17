import Mathlib

open Finset

namespace PickSegment

/-- Lattice points of the closed segment between `P` and `Q`: inside the bounding box and collinear. -/
def segZ (P Q : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((Icc (min P.1 Q.1) (max P.1 Q.1)) ×ˢ (Icc (min P.2 Q.2) (max P.2 Q.2))).filter
    (fun z => (z.1 - P.1) * (Q.2 - P.2) = (z.2 - P.2) * (Q.1 - P.1))

/-- A point `c + S·u` with `0 ≤ S ≤ g` lies between `c` and `c + g·u`. -/
lemma box_aux (c u g S : ℤ) (h0 : 0 ≤ S) (hS : S ≤ g) :
    min c (c + g * u) ≤ c + S * u ∧ c + S * u ≤ max c (c + g * u) := by
  rcases le_total 0 u with hu | hu
  · constructor
    · exact le_trans (min_le_left _ _) (by nlinarith)
    · exact le_trans (by nlinarith) (le_max_right _ _)
  · constructor
    · exact le_trans (min_le_right _ _) (by nlinarith)
    · exact le_trans (by nlinarith) (le_max_left _ _)

/-- Inverse of `box_aux` for the coordinate `x`: bounds on `x` by the sign of `u`. -/
lemma box_inv (c u g x : ℤ) (hg : 0 ≤ g) (h1 : min c (c + g * u) ≤ x)
    (h2 : x ≤ max c (c + g * u)) :
    (0 ≤ u → c ≤ x ∧ x ≤ c + g * u) ∧ (u ≤ 0 → c + g * u ≤ x ∧ x ≤ c) := by
  constructor
  · intro hu
    have hle : c ≤ c + g * u := by nlinarith
    rw [min_eq_left hle] at h1
    rw [max_eq_right hle] at h2
    exact ⟨h1, h2⟩
  · intro hu
    have hle : c + g * u ≤ c := by nlinarith
    rw [min_eq_right hle] at h1
    rw [max_eq_left hle] at h2
    exact ⟨h1, h2⟩

theorem segZ_eq_image (P : ℤ × ℤ) (g : ℕ) (u v : ℤ) (hg : 0 < g) (huv : Int.gcd u v = 1) :
    segZ P (P.1 + g * u, P.2 + g * v) =
      (range (g + 1)).image (fun s : ℕ => (P.1 + (s : ℤ) * u, P.2 + (s : ℤ) * v)) := by
  have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  ext ⟨x, y⟩
  simp only [segZ, mem_filter, mem_product, mem_Icc, mem_image, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hc⟩
    have hc' : ((x - P.1) * v - (y - P.2) * u) * g = 0 := by
      ring_nf at hc ⊢
      linarith
    have hc'' : (x - P.1) * v = (y - P.2) * u := by
      rcases mul_eq_zero.mp hc' with h | h
      · linarith
      · exact absurd (by exact_mod_cast h) hg'
    rcases eq_or_ne u 0 with hu | hu
    · subst hu
      have hx : x = P.1 := by
        simp only [mul_zero, add_zero, min_self, max_self] at h1 h2
        omega
      have hv : v = 1 ∨ v = -1 := by
        have := huv
        simp only [Int.gcd_zero_left] at this
        omega
      rcases hv with rfl | rfl
      · obtain ⟨n, hn⟩ : ∃ n : ℕ, y - P.2 = n := Int.eq_ofNat_of_zero_le (by omega)
        refine ⟨n, by omega, ?_, ?_⟩
        · rw [hx]; ring
        · omega
      · obtain ⟨n, hn⟩ : ∃ n : ℕ, P.2 - y = n := Int.eq_ofNat_of_zero_le (by omega)
        refine ⟨n, by omega, ?_, ?_⟩
        · rw [hx]; ring
        · omega
    · have hdvd : u ∣ (x - P.1) := by
        have hcop : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr huv
        exact hcop.dvd_of_dvd_mul_right ⟨y - P.2, by linarith [hc'']⟩
      obtain ⟨s, hs⟩ := hdvd
      have key : u * (y - P.2) = u * (s * v) := by
        rw [hs] at hc''
        linear_combination -hc''
      have hb : y - P.2 = s * v := mul_left_cancel₀ hu key
      have hgnn : (0 : ℤ) ≤ g := by positivity
      have hbx := box_inv P.1 u g x hgnn h1 h2
      have hbounds : 0 ≤ s ∧ s ≤ g := by
        rcases lt_or_gt_of_ne hu with hu' | hu'
        · obtain ⟨h5, h6⟩ := hbx.2 hu'.le
          have _e1 : u * s ≤ 0 := by linarith
          have _e2 : g * u ≤ u * s := by linarith
          constructor <;> nlinarith
        · obtain ⟨h5, h6⟩ := hbx.1 hu'.le
          have _e1 : 0 ≤ u * s := by linarith
          have _e2 : u * s ≤ g * u := by linarith
          constructor <;> nlinarith
      obtain ⟨hs0, hsg⟩ := hbounds
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
      refine ⟨n, by omega, ?_, ?_⟩
      · linarith
      · linarith
  · rintro ⟨s, hs, rfl, rfl⟩
    have hsS0 : (0 : ℤ) ≤ (s : ℤ) := by positivity
    have hsS : (s : ℤ) ≤ (g : ℤ) := by exact_mod_cast (by omega : s ≤ g)
    refine ⟨⟨box_aux P.1 u g s hsS0 hsS, box_aux P.2 v g s hsS0 hsS⟩, by ring⟩

theorem segZ_card (P Q : ℤ × ℤ) :
    (segZ P Q).card = Int.gcd (Q.1 - P.1) (Q.2 - P.2) + 1 := by
  obtain ⟨g, hg⟩ : ∃ g, Int.gcd (Q.1 - P.1) (Q.2 - P.2) = g := ⟨_, rfl⟩
  rw [hg]
  rcases Nat.eq_zero_or_pos g with hg0 | hgpos
  · have h0 : Int.gcd (Q.1 - P.1) (Q.2 - P.2) = 0 := hg.trans hg0
    obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.mp h0
    have hQ : Q = P := Prod.ext (by omega) (by omega)
    subst hQ
    simp [segZ, hg0]
  · have hdx : (g : ℤ) ∣ Q.1 - P.1 := by
      rw [← hg]; exact Int.gcd_dvd_left
    have hdy : (g : ℤ) ∣ Q.2 - P.2 := by
      rw [← hg]; exact Int.gcd_dvd_right
    obtain ⟨u, hu⟩ := hdx
    obtain ⟨v, hv⟩ := hdy
    have huv : Int.gcd u v = 1 := by
      have h := Int.gcd_mul_left (g : ℤ) u v
      rw [← hu, ← hv, hg] at h
      simp only [Int.natAbs_ofNat] at h
      have h2 : g * Int.gcd u v = g * 1 := by rw [mul_one, ← h]
      exact Nat.eq_of_mul_eq_mul_left hgpos h2
    have hQ : Q = (P.1 + g * u, P.2 + g * v) := Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)
    rw [hQ, segZ_eq_image P g u v hgpos huv, card_image_of_injOn, card_range]
    intro s _ t _ hst
    simp only [Prod.mk.injEq] at hst
    have hcast : (s : ℤ) = (t : ℤ) := by
      by_cases hu0 : u = 0
      · have hv0 : v ≠ 0 := by
          intro h
          rw [hu0, h] at huv
          simp at huv
        apply mul_right_cancel₀ hv0
        linarith [hst.2]
      · apply mul_right_cancel₀ hu0
        linarith [hst.1]
    exact_mod_cast hcast

theorem mem_segZ_right (P Q : ℤ × ℤ) : Q ∈ segZ P Q := by
  simp only [segZ, mem_filter, mem_product, mem_Icc]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;> first | omega | ring

theorem mem_segZ_left (Q R : ℤ × ℤ) : Q ∈ segZ Q R := by
  simp only [segZ, mem_filter, mem_product, mem_Icc]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;> first | omega | ring

/-- Two sides `PQ` and `QR` of a nondegenerate triangle meet only in the shared vertex `Q`. -/
theorem segZ_inter_vertex (P Q R : ℤ × ℤ)
    (h : (Q.1 - P.1) * (R.2 - Q.2) - (Q.2 - P.2) * (R.1 - Q.1) ≠ 0) :
    segZ P Q ∩ segZ Q R = {Q} := by
  ext z
  rw [mem_inter, mem_singleton]
  constructor
  · rintro ⟨hz1, hz2⟩
    obtain ⟨x, y⟩ := z
    simp only [segZ, mem_filter, mem_product, mem_Icc] at hz1 hz2
    obtain ⟨_, h1⟩ := hz1
    obtain ⟨_, h2⟩ := hz2
    have e1 : (x - Q.1) * (Q.2 - P.2) - (y - Q.2) * (Q.1 - P.1) = 0 := by
      linear_combination h1
    have e2 : (x - Q.1) * (R.2 - Q.2) - (y - Q.2) * (R.1 - Q.1) = 0 := by
      linear_combination h2
    have hx : ((Q.1 - P.1) * (R.2 - Q.2) - (Q.2 - P.2) * (R.1 - Q.1)) * (x - Q.1) = 0 := by
      linear_combination (Q.1 - P.1) * e2 - (R.1 - Q.1) * e1
    have hy : ((Q.1 - P.1) * (R.2 - Q.2) - (Q.2 - P.2) * (R.1 - Q.1)) * (y - Q.2) = 0 := by
      linear_combination (Q.2 - P.2) * e2 - (R.2 - Q.2) * e1
    have hx' := (mul_eq_zero.mp hx).resolve_left h
    have hy' := (mul_eq_zero.mp hy).resolve_left h
    apply Prod.ext
    · show x = Q.1
      linarith
    · show y = Q.2
      linarith
  · rintro rfl
    exact ⟨mem_segZ_right P z, mem_segZ_left z R⟩

/-- Inclusion–exclusion for three finite sets with singleton pairwise intersections
and empty triple intersection. -/
theorem card_union3_eq {α : Type*} [DecidableEq α] (X Y Z : Finset α) {p q r : α}
    (hXY : X ∩ Y = {p}) (hYZ : Y ∩ Z = {q}) (hXZ : X ∩ Z = {r})
    (htriple : ∀ z, z ∈ X → z ∈ Y → z ∈ Z → False) :
    (X ∪ Y ∪ Z).card + 3 = X.card + Y.card + Z.card := by
  have h1 := Finset.card_union_add_card_inter X Y
  rw [hXY, card_singleton] at h1
  have h2 := Finset.card_union_add_card_inter (X ∪ Y) Z
  rw [Finset.union_inter_distrib_right] at h2
  have h3 := Finset.card_union_add_card_inter (X ∩ Z) (Y ∩ Z)
  have h4 : (X ∩ Z) ∩ (Y ∩ Z) = ∅ := by
    apply Finset.eq_empty_of_forall_not_mem
    intro z hz
    simp only [mem_inter] at hz
    exact htriple z hz.1.1 hz.2.1 hz.1.2
  have h5 : (X ∩ Z).card = 1 := by rw [hXZ, card_singleton]
  have h6 : (Y ∩ Z).card = 1 := by rw [hYZ, card_singleton]
  rw [h4, card_empty] at h3
  omega

/-- Boundary lattice points of a nondegenerate lattice triangle: the three sides, with vertices
counted once. -/
theorem triangle_boundary_card (A B C : ℤ × ℤ)
    (hT : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0) :
    (segZ A B ∪ segZ B C ∪ segZ C A).card =
      Int.gcd (B.1 - A.1) (B.2 - A.2) + Int.gcd (C.1 - B.1) (C.2 - B.2)
        + Int.gcd (A.1 - C.1) (A.2 - C.2) := by
  have hAB : (B.1 - A.1) * (C.2 - B.2) - (B.2 - A.2) * (C.1 - B.1) ≠ 0 := by
    intro h; apply hT; linear_combination h
  have hBC : (C.1 - B.1) * (A.2 - C.2) - (C.2 - B.2) * (A.1 - C.1) ≠ 0 := by
    intro h; apply hT; linear_combination h
  have hCA : (A.1 - C.1) * (B.2 - A.2) - (A.2 - C.2) * (B.1 - A.1) ≠ 0 := by
    intro h; apply hT; linear_combination h
  have hXY := segZ_inter_vertex A B C hAB
  have hYZ := segZ_inter_vertex B C A hBC
  have hZX : segZ C A ∩ segZ A B = {A} := segZ_inter_vertex C A B hCA
  have hXZ : segZ A B ∩ segZ C A = {A} := by rw [inter_comm]; exact hZX
  have htriple : ∀ z, z ∈ segZ A B → z ∈ segZ B C → z ∈ segZ C A → False := by
    intro z h1 h2 h3
    have hzB : z = B := by
      have : z ∈ segZ A B ∩ segZ B C := mem_inter.mpr ⟨h1, h2⟩
      rw [hXY, mem_singleton] at this
      exact this
    have hzC : z = C := by
      have : z ∈ segZ B C ∩ segZ C A := mem_inter.mpr ⟨h2, h3⟩
      rw [hYZ, mem_singleton] at this
      exact this
    apply hT
    have hBC' : B = C := hzB.symm.trans hzC
    rw [← hBC']
    ring
  have key := card_union3_eq (segZ A B) (segZ B C) (segZ C A) hXY hYZ hXZ htriple
  rw [segZ_card, segZ_card, segZ_card] at key
  omega

/-- Doubled signed area of the triangle `PQR` (positive when `PQR` is counterclockwise). -/
def det2 (P Q R : ℤ × ℤ) : ℤ := (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)

theorem det2_cyc (A B C z : ℤ × ℤ) :
    det2 A B z + det2 B C z + det2 C A z = det2 A B C := by
  simp only [det2]
  ring

/-- A lattice point strictly inside the triangle `ABC`: all three sub-triangle orientations
have the sign of `ABC`. -/
def Inside (A B C z : ℤ × ℤ) : Prop :=
  0 < det2 A B C * det2 A B z ∧ 0 < det2 A B C * det2 B C z ∧ 0 < det2 A B C * det2 C A z

/-- If the doubled area is 1, no lattice point lies strictly inside. -/
theorem no_inside_of_unimodular (A B C z : ℤ × ℤ) (hd : det2 A B C * det2 A B C = 1) :
    ¬ Inside A B C z := by
  rintro ⟨h1, h2, h3⟩
  have hid := det2_cyc A B C z
  have hs : det2 A B C * det2 A B z + det2 A B C * det2 B C z
      + det2 A B C * det2 C A z = 1 := by
    linear_combination det2 A B C * hid + hd
  have _a1 := Int.add_one_le_iff.mpr h1
  have _a2 := Int.add_one_le_iff.mpr h2
  have _a3 := Int.add_one_le_iff.mpr h3
  linarith

/-- The gcd of a vector's coordinates divides every cross product it appears in. -/
theorem gcd_dvd_det2 (w1 w2 v1 v2 : ℤ) :
    ((Int.gcd w1 w2 : ℕ) : ℤ) ∣ w1 * v2 - w2 * v1 :=
  dvd_sub (dvd_mul_of_dvd_left Int.gcd_dvd_left _) (dvd_mul_of_dvd_left Int.gcd_dvd_right _)

/-- In a unimodular triangle every side is primitive. -/
theorem side_gcd_one (X Y Z : ℤ × ℤ) (hd : det2 X Y Z * det2 X Y Z = 1) :
    Int.gcd (Y.1 - X.1) (Y.2 - X.2) = 1 := by
  have hdvd : ((Int.gcd (Y.1 - X.1) (Y.2 - X.2) : ℕ) : ℤ) ∣ det2 X Y Z :=
    gcd_dvd_det2 (Y.1 - X.1) (Y.2 - X.2) (Z.1 - X.1) (Z.2 - X.2)
  have hdvd1 : ((Int.gcd (Y.1 - X.1) (Y.2 - X.2) : ℕ) : ℤ) ∣ 1 := by
    rw [← hd]
    exact dvd_mul_of_dvd_left hdvd _
  have := Int.eq_one_of_dvd_one (by positivity) hdvd1
  exact_mod_cast this

/-- Pick's formula in the unimodular case: boundary `3`, no interior points. -/
theorem unimodular_pick (A B C : ℤ × ℤ) (hd : det2 A B C * det2 A B C = 1) :
    (segZ A B ∪ segZ B C ∪ segZ C A).card = 3 ∧ ∀ z, ¬ Inside A B C z := by
  have hne : det2 A B C ≠ 0 := by
    intro h; rw [h] at hd; simp at hd
  have hBC : det2 B C A * det2 B C A = 1 := by
    have : det2 B C A = det2 A B C := by simp only [det2]; ring
    rw [this]; exact hd
  have hCA : det2 C A B * det2 C A B = 1 := by
    have : det2 C A B = det2 A B C := by simp only [det2]; ring
    rw [this]; exact hd
  have g1 := side_gcd_one A B C hd
  have g2 := side_gcd_one B C A hBC
  have g3 := side_gcd_one C A B hCA
  refine ⟨?_, fun z => no_inside_of_unimodular A B C z hd⟩
  rw [triangle_boundary_card A B C hne]
  have e2 : Int.gcd (C.1 - B.1) (C.2 - B.2) = 1 := g2
  have e3 : Int.gcd (A.1 - C.1) (A.2 - C.2) = 1 := g3
  rw [g1, e2, e3]

/-- Existence of a lattice point in the closed triangle `0, u, v` other than its vertices, when
`D = det(u,v) ≥ 2`, in barycentric form `D·z = α·u + β·v` with `0 ≤ α, β`, `α + β ≤ D`,
`α, β < D`, `0 < α + β`. -/
theorem exists_witness (u1 u2 v1 v2 D : ℤ) (hD : D = u1 * v2 - u2 * v1) (h2 : 2 ≤ D) :
    ∃ α β z1 z2 : ℤ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧ α + β ≤ D ∧ α < D ∧ β < D ∧
      D * z1 = α * u1 + β * v1 ∧ D * z2 = α * u2 + β * v2 := by
  have hD0 : D ≠ 0 := by omega
  have hDpos : 0 < D := by omega
  have key : ∃ a b c1 c2 : ℤ, 0 ≤ a ∧ a < D ∧ 0 ≤ b ∧ b < D ∧ 0 < a + b ∧
      D * c1 = a * u1 + b * v1 ∧ D * c2 = a * u2 + b * v2 := by
    by_cases hc : D ∣ v2 ∧ D ∣ u2
    · obtain ⟨⟨p2, hp2⟩, ⟨p1', hq2⟩⟩ := hc
      have hnot : ¬ (D ∣ v1 ∧ D ∣ u1) := by
        rintro ⟨⟨r1, hr1⟩, ⟨s1, hs1⟩⟩
        subst hr1 hs1 hp2 hq2
        have hX : D * (D * (s1 * p2 - p1' * r1) - 1) = 0 := by
          linear_combination (-1 : ℤ) * hD
        have hY : D * (s1 * p2 - p1' * r1) = 1 := by
          rcases mul_eq_zero.mp hX with h | h
          · exact absurd h hD0
          · linarith
        have : D = 1 := Int.eq_one_of_dvd_one (by omega) ⟨_, hY.symm⟩
        omega
      obtain ⟨α, hα⟩ : ∃ α, α = (-v1) % D := ⟨_, rfl⟩
      obtain ⟨β, hβ⟩ : ∃ β, β = u1 % D := ⟨_, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k, k = (-v1) / D := ⟨_, rfl⟩
      obtain ⟨l, hl⟩ : ∃ l, l = u1 / D := ⟨_, rfl⟩
      have hkA : α + D * k = -v1 := by rw [hα, hk]; exact Int.emod_add_ediv (-v1) D
      have hkB : β + D * l = u1 := by rw [hβ, hl]; exact Int.emod_add_ediv u1 D
      have hα0 : 0 ≤ α := by rw [hα]; exact Int.emod_nonneg _ hD0
      have hαD : α < D := by rw [hα]; exact Int.emod_lt_of_pos _ hDpos
      have hβ0 : 0 ≤ β := by rw [hβ]; exact Int.emod_nonneg _ hD0
      have hβD : β < D := by rw [hβ]; exact Int.emod_lt_of_pos _ hDpos
      have hpos : 0 < α + β := by
        by_contra hneg
        have hα' : α = 0 := by omega
        have hβ' : β = 0 := by omega
        apply hnot
        exact ⟨⟨-k, by linear_combination hkA - hα'⟩, ⟨l, by linear_combination -hkB + hβ'⟩⟩
      exact ⟨α, β, -k * u1 - l * v1, 1 - k * u2 - l * v2, hα0, hαD, hβ0, hβD, hpos,
        by linear_combination (-u1) * hkA + (-v1) * hkB,
        by linear_combination hD - u2 * hkA - v2 * hkB⟩
    · obtain ⟨α, hα⟩ : ∃ α, α = v2 % D := ⟨_, rfl⟩
      obtain ⟨β, hβ⟩ : ∃ β, β = (-u2) % D := ⟨_, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k, k = v2 / D := ⟨_, rfl⟩
      obtain ⟨l, hl⟩ : ∃ l, l = (-u2) / D := ⟨_, rfl⟩
      have hkA : α + D * k = v2 := by rw [hα, hk]; exact Int.emod_add_ediv v2 D
      have hkB : β + D * l = -u2 := by rw [hβ, hl]; exact Int.emod_add_ediv (-u2) D
      have hα0 : 0 ≤ α := by rw [hα]; exact Int.emod_nonneg _ hD0
      have hαD : α < D := by rw [hα]; exact Int.emod_lt_of_pos _ hDpos
      have hβ0 : 0 ≤ β := by rw [hβ]; exact Int.emod_nonneg _ hD0
      have hβD : β < D := by rw [hβ]; exact Int.emod_lt_of_pos _ hDpos
      have hpos : 0 < α + β := by
        by_contra hneg
        have hα' : α = 0 := by omega
        have hβ' : β = 0 := by omega
        exact hc ⟨⟨k, by linear_combination -hkA + hα'⟩, ⟨-l, by linear_combination hkB - hβ'⟩⟩
      exact ⟨α, β, 1 - k * u1 - l * v1, -(k * u2 + l * v2), hα0, hαD, hβ0, hβD, hpos,
        by linear_combination hD - u1 * hkA - v1 * hkB,
        by linear_combination (-u2) * hkA + (-v2) * hkB⟩
  obtain ⟨a, b, c1, c2, ha0, haD, hb0, hbD, hpos, h1, h2'⟩ := key
  by_cases hs : a + b ≤ D
  · exact ⟨a, b, c1, c2, ha0, hb0, hpos, hs, haD, hbD, h1, h2'⟩
  · refine ⟨D - a, D - b, (u1 + v1) - c1, (u2 + v2) - c2, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
    · linear_combination -h1
    · linear_combination -h2'

/-- For `z` strictly inside a triangle with sub-triangle doubled areas `a₁, a₂, a₃` and a point with
signed areas `s₁, s₂, s₃` against the sides, one of the three sub-triangles has the minimal ratio
`sᵢ / aᵢ`, so the point lies in that sub-triangle's sign region. -/
theorem subtri_cover (s1 s2 s3 a1 a2 a3 : ℤ) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) :
    (s1 * a2 ≤ s2 * a1 ∧ s1 * a3 ≤ s3 * a1) ∨
    (s2 * a3 ≤ s3 * a2 ∧ s2 * a1 ≤ s1 * a2) ∨
    (s3 * a1 ≤ s1 * a3 ∧ s3 * a2 ≤ s2 * a3) := by
  have hid : (s3 * a1 - s1 * a3) * a2 = (s3 * a2 - s2 * a3) * a1 + (s2 * a1 - s1 * a2) * a3 := by
    ring
  rcases le_total 0 (s2 * a1 - s1 * a2) with h12 | h12
  · rcases le_total 0 (s3 * a1 - s1 * a3) with h13 | h13
    · left
      constructor <;> linarith
    · right; right
      constructor
      · linarith
      · by_contra hc
        push_neg at hc
        have : 0 < (s3 * a2 - s2 * a3) * a1 := mul_pos (by linarith) ha1
        have : 0 ≤ (s2 * a1 - s1 * a2) * a3 := mul_nonneg h12 ha3.le
        nlinarith
  · rcases le_total 0 (s3 * a2 - s2 * a3) with h23 | h23
    · right; left
      constructor <;> linarith
    · right; right
      constructor
      · by_contra hc
        push_neg at hc
        have : 0 < (s3 * a1 - s1 * a3) * a2 := mul_pos (by linarith) ha2
        have : (s3 * a2 - s2 * a3) * a1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h23 ha1.le
        have : (s2 * a1 - s1 * a2) * a3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h12 ha3.le
        nlinarith
      · linarith

end PickSegment
