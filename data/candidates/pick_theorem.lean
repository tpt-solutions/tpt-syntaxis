import Mathlib

open Finset

def det2 (P Q R : Int × Int) : Int := (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)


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


namespace PickContain


theorem key_BC (A B C z p : ℤ × ℤ) :
    det2 A B z * det2 B C p = det2 B C z * det2 A B p + det2 A B C * det2 B z p := by
  simp only [det2]; ring

theorem key_CA (A B C z p : ℤ × ℤ) :
    det2 A B z * det2 C A p = det2 C A z * det2 A B p + det2 A B C * det2 z A p := by
  simp only [det2]; ring

theorem contain_sub (A B C z p : ℤ × ℤ)
    (hABz : 0 < det2 A B C * det2 A B z)
    (hBCz : 0 < det2 A B C * det2 B C z)
    (hCAz : 0 < det2 A B C * det2 C A z)
    (g1 : 0 ≤ det2 A B z * det2 A B p)
    (g2 : 0 ≤ det2 A B z * det2 B z p)
    (g3 : 0 ≤ det2 A B z * det2 z A p) :
    0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧ 0 ≤ det2 A B C * det2 C A p := by
  set d := det2 A B C with hd
  set s := det2 A B z with hs
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hABz
    exact lt_irrefl 0 hABz
  have hs2 : 0 < s ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs0))
  have hd0 : 0 < d * s := hABz
  have hdBC := hBCz
  have hdCA := hCAz
  -- side AB: s * (d * g1) = d * (s * g1) ... so d*g1 has the sign of s*g1 times d*s
  have h1 : 0 ≤ d * det2 A B p := by
    have : s ^ 2 * (d * det2 A B p) = (d * s) * (s * det2 A B p) := by ring
    have hnn : 0 ≤ s ^ 2 * (d * det2 A B p) := by
      rw [this]; exact mul_nonneg hd0.le g1
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg hs2 hneg
    linarith
  -- side BC
  have h2 : 0 ≤ d * det2 B C p := by
    have key := key_BC A B C z p
    have hX : s ^ 2 * (d * det2 B C p) = (d * det2 B C z) * (s * det2 A B p) + d ^ 2 * (s * det2 B z p) := by
      rw [← hd, ← hs] at key
      linear_combination (s * d) * key
    have hnn : 0 ≤ s ^ 2 * (d * det2 B C p) := by
      rw [hX]
      exact add_nonneg (mul_nonneg hdBC.le g1) (mul_nonneg (sq_nonneg d) g2)
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg hs2 hneg
    linarith
  -- side CA
  have h3 : 0 ≤ d * det2 C A p := by
    have key := key_CA A B C z p
    have hX : s ^ 2 * (d * det2 C A p) = (d * det2 C A z) * (s * det2 A B p) + d ^ 2 * (s * det2 z A p) := by
      rw [← hd, ← hs] at key
      linear_combination (s * d) * key
    have hnn : 0 ≤ s ^ 2 * (d * det2 C A p) := by
      rw [hX]
      exact add_nonneg (mul_nonneg hdCA.le g1) (mul_nonneg (sq_nonneg d) g3)
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg hs2 hneg
    linarith
  exact ⟨h1, h2, h3⟩

theorem det2_rot1 (A B C : ℤ × ℤ) : det2 B C A = det2 A B C := by simp only [det2]; ring

theorem det2_rot2 (A B C : ℤ × ℤ) : det2 C A B = det2 A B C := by simp only [det2]; ring

theorem contain_BCz (A B C z p : ℤ × ℤ)
    (hABz : 0 < det2 A B C * det2 A B z)
    (hBCz : 0 < det2 A B C * det2 B C z)
    (hCAz : 0 < det2 A B C * det2 C A z)
    (g1 : 0 ≤ det2 B C z * det2 B C p)
    (g2 : 0 ≤ det2 B C z * det2 C z p)
    (g3 : 0 ≤ det2 B C z * det2 z B p) :
    0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧ 0 ≤ det2 A B C * det2 C A p := by
  have e := det2_rot1 A B C
  have := contain_sub B C A z p (by rw [e]; exact hBCz) (by rw [e]; exact hCAz)
    (by rw [e]; exact hABz) g1 g2 g3
  rw [e] at this
  obtain ⟨h1, h2, h3⟩ := this
  exact ⟨h3, h1, h2⟩

theorem contain_CAz (A B C z p : ℤ × ℤ)
    (hABz : 0 < det2 A B C * det2 A B z)
    (hBCz : 0 < det2 A B C * det2 B C z)
    (hCAz : 0 < det2 A B C * det2 C A z)
    (g1 : 0 ≤ det2 C A z * det2 C A p)
    (g2 : 0 ≤ det2 C A z * det2 A z p)
    (g3 : 0 ≤ det2 C A z * det2 z C p) :
    0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧ 0 ≤ det2 A B C * det2 C A p := by
  have e := det2_rot2 A B C
  have := contain_sub C A B z p (by rw [e]; exact hCAz) (by rw [e]; exact hABz)
    (by rw [e]; exact hBCz) g1 g2 g3
  rw [e] at this
  obtain ⟨h1, h2, h3⟩ := this
  exact ⟨h2, h3, h1⟩

end PickContain


namespace PickCover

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

theorem cover_int (W X Y s t u d : ℤ) (hs : 0 < d * s) (ht : 0 < d * t) (hu : 0 < d * u) :
    (W * t ≤ X * s ∧ W * u ≤ Y * s) ∨
    (X * u ≤ Y * t ∧ X * s ≤ W * t) ∨
    (Y * s ≤ W * u ∧ Y * t ≤ X * u) := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have hs' : s < 0 := by nlinarith
    have ht' : t < 0 := by nlinarith
    have hu' : u < 0 := by nlinarith
    have h := subtri_cover (-W) (-X) (-Y) (-s) (-t) (-u) (by linarith) (by linarith) (by linarith)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> nlinarith
    · right; left; constructor <;> nlinarith
    · right; right; constructor <;> nlinarith
  · subst hd; simp at hs
  · have hs' : 0 < s := pos_of_mul_pos_right hs hd.le
    have ht' : 0 < t := pos_of_mul_pos_right ht hd.le
    have hu' : 0 < u := pos_of_mul_pos_right hu hd.le
    exact subtri_cover W X Y s t u hs' ht' hu'

theorem aux_sign (d k q L : ℤ) (hk : 0 < d * k) (hq : d * q = L) (hL : 0 ≤ L) : 0 ≤ k * q := by
  by_contra hneg
  push_neg at hneg
  have h1 : (k * q) * (d * k) = k ^ 2 * L := by rw [← hq]; ring
  have h2 : k * q * (d * k) < 0 := mul_neg_of_neg_of_pos hneg hk
  have h3 : 0 ≤ k ^ 2 * L := mul_nonneg (sq_nonneg k) hL
  linarith


theorem cover_pt (A B C z p : ℤ × ℤ)
    (hs : 0 < det2 A B C * det2 A B z) (ht : 0 < det2 A B C * det2 B C z)
    (hu : 0 < det2 A B C * det2 C A z)
    (hW : 0 ≤ det2 A B C * det2 A B p) (hX : 0 ≤ det2 A B C * det2 B C p)
    (hY : 0 ≤ det2 A B C * det2 C A p) :
    (0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧ 0 ≤ det2 A B z * det2 z A p) ∨
    (0 ≤ det2 B C z * det2 B C p ∧ 0 ≤ det2 B C z * det2 C z p ∧ 0 ≤ det2 B C z * det2 z B p) ∨
    (0 ≤ det2 C A z * det2 C A p ∧ 0 ≤ det2 C A z * det2 A z p ∧ 0 ≤ det2 C A z * det2 z C p) := by
  have I1 : det2 A B C * det2 B z p = det2 A B z * det2 B C p - det2 B C z * det2 A B p := by
    simp only [det2]; ring
  have I2 : det2 A B C * det2 z A p = det2 A B z * det2 C A p - det2 C A z * det2 A B p := by
    simp only [det2]; ring
  have I3 : det2 A B C * det2 C z p = det2 B C z * det2 C A p - det2 C A z * det2 B C p := by
    simp only [det2]; ring
  have I4 : det2 A B C * det2 z B p = det2 B C z * det2 A B p - det2 A B z * det2 B C p := by
    simp only [det2]; ring
  have I5 : det2 A B C * det2 A z p = det2 C A z * det2 A B p - det2 A B z * det2 C A p := by
    simp only [det2]; ring
  have I6 : det2 A B C * det2 z C p = det2 C A z * det2 B C p - det2 B C z * det2 C A p := by
    simp only [det2]; ring
  rcases cover_int (det2 A B p) (det2 B C p) (det2 C A p) (det2 A B z) (det2 B C z) (det2 C A z)
    (det2 A B C) hs ht hu with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
  · left
    refine ⟨aux_sign _ _ _ _ hs rfl hW, aux_sign _ _ _ _ hs I1 ?_, aux_sign _ _ _ _ hs I2 ?_⟩ <;>
      linarith
  · right; left
    refine ⟨aux_sign _ _ _ _ ht rfl hX, aux_sign _ _ _ _ ht I3 ?_, aux_sign _ _ _ _ ht I4 ?_⟩ <;>
      linarith
  · right; right
    refine ⟨aux_sign _ _ _ _ hu rfl hY, aux_sign _ _ _ _ hu I5 ?_, aux_sign _ _ _ _ hu I6 ?_⟩ <;>
      linarith

end PickCover


namespace PickTriple


theorem aux_rev (d k q L : Int) (hk : 0 < d * k) (hq : d * q = L) (hkq : 0 ≤ k * q) : 0 ≤ L := by
  by_contra hneg
  push_neg at hneg
  have hk2 : 0 < k ^ 2 := by
    have : k ≠ 0 := by rintro rfl; simp at hk
    positivity
  have h1 : (k * q) * (d * k) = k ^ 2 * L := by rw [← hq]; ring
  have h2 : 0 ≤ (k * q) * (d * k) := mul_nonneg hkq hk.le
  have h3 : k ^ 2 * L < 0 := mul_neg_of_pos_of_neg hk2 hneg
  linarith

theorem det_zero_eq (A B z p : Int × Int) (hs : det2 A B z ≠ 0)
    (h1 : det2 B z p = 0) (h2 : det2 z A p = 0) : p = z := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨z1, z2⟩ := z
  obtain ⟨A1, A2⟩ := A
  obtain ⟨B1, B2⟩ := B
  simp only [det2] at h1 h2 hs
  simp only [Prod.mk.injEq]
  have ea : ((A1 - z1) * (z2 - B2) - (z1 - B1) * (A2 - z2)) * (p1 - z1) = 0 := by
    linear_combination -(A1 - z1) * h1 + (z1 - B1) * h2
  have eb : ((A1 - z1) * (z2 - B2) - (z1 - B1) * (A2 - z2)) * (p2 - z2) = 0 := by
    linear_combination -(A2 - z2) * h1 + (z2 - B2) * h2
  have hdet : (A1 - z1) * (z2 - B2) - (z1 - B1) * (A2 - z2) ≠ 0 := by
    intro h0
    apply hs
    linear_combination -h0
  constructor
  · have := (mul_eq_zero.mp ea).resolve_left hdet
    linarith
  · have := (mul_eq_zero.mp eb).resolve_left hdet
    linarith

theorem triple_eq_z (A B C z p : Int × Int)
    (hs : 0 < det2 A B C * det2 A B z) (ht : 0 < det2 A B C * det2 B C z)
    (hu : 0 < det2 A B C * det2 C A z)
    (h1a : 0 ≤ det2 A B z * det2 A B p) (h1b : 0 ≤ det2 A B z * det2 B z p)
    (h1c : 0 ≤ det2 A B z * det2 z A p)
    (h2a : 0 ≤ det2 B C z * det2 B C p) (h2b : 0 ≤ det2 B C z * det2 C z p)
    (h2c : 0 ≤ det2 B C z * det2 z B p)
    (h3a : 0 ≤ det2 C A z * det2 C A p) (h3b : 0 ≤ det2 C A z * det2 A z p)
    (h3c : 0 ≤ det2 C A z * det2 z C p) :
    p = z := by
  have I1 : det2 A B C * det2 B z p = det2 A B z * det2 B C p - det2 B C z * det2 A B p := by
    simp only [det2]; ring
  have I2 : det2 A B C * det2 z A p = det2 A B z * det2 C A p - det2 C A z * det2 A B p := by
    simp only [det2]; ring
  have I3 : det2 A B C * det2 C z p = det2 B C z * det2 C A p - det2 C A z * det2 B C p := by
    simp only [det2]; ring
  have I4 : det2 A B C * det2 z B p = det2 B C z * det2 A B p - det2 A B z * det2 B C p := by
    simp only [det2]; ring
  have I5 : det2 A B C * det2 A z p = det2 C A z * det2 A B p - det2 A B z * det2 C A p := by
    simp only [det2]; ring
  have I6 : det2 A B C * det2 z C p = det2 C A z * det2 B C p - det2 B C z * det2 C A p := by
    simp only [det2]; ring
  have L1 := aux_rev _ _ _ _ hs I1 h1b
  have L2 := aux_rev _ _ _ _ hs I2 h1c
  have L3 := aux_rev _ _ _ _ ht I3 h2b
  have L4 := aux_rev _ _ _ _ ht I4 h2c
  have L5 := aux_rev _ _ _ _ hu I5 h3b
  have L6 := aux_rev _ _ _ _ hu I6 h3c
  have hd0 : det2 A B C ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs; exact lt_irrefl 0 hs
  have hsz : det2 A B z ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hs; exact lt_irrefl 0 hs
  have e1 : det2 A B z * det2 B C p - det2 B C z * det2 A B p = 0 := by linarith
  have e2 : det2 A B z * det2 C A p - det2 C A z * det2 A B p = 0 := by linarith
  have q1 : det2 B z p = 0 := by
    have : det2 A B C * det2 B z p = 0 := by rw [I1, e1]
    exact (mul_eq_zero.mp this).resolve_left hd0
  have q2 : det2 z A p = 0 := by
    have : det2 A B C * det2 z A p = 0 := by rw [I2, e2]
    exact (mul_eq_zero.mp this).resolve_left hd0
  exact det_zero_eq A B z p hsz q1 q2

end PickTriple


namespace PickPair


theorem betw (s a x y b : Int) (hs : s ≠ 0) (h0 : 0 ≤ a) (h1 : a ≤ s ^ 2)
    (e : s ^ 2 * (x - b) = a * (y - b)) : min b y ≤ x ∧ x ≤ max b y := by
  have hs2 : 0 < s ^ 2 := by positivity
  rcases le_total b y with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · by_contra hc
      push_neg at hc
      have h2 : s ^ 2 * (x - b) < 0 := mul_neg_of_pos_of_neg hs2 (by linarith)
      have h3 : 0 ≤ a * (y - b) := mul_nonneg h0 (by linarith)
      linarith
    · by_contra hc
      push_neg at hc
      have h2 : 0 < s ^ 2 * (x - y) := mul_pos hs2 (by linarith)
      have h3 : (s ^ 2 - a) * (y - b) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · by_contra hc
      push_neg at hc
      have h2 : 0 < s ^ 2 * (y - x) := mul_pos hs2 (by linarith)
      have h3 : a * (b - y) ≥ 0 := mul_nonneg h0 (by linarith)
      nlinarith
    · by_contra hc
      push_neg at hc
      have h2 : s ^ 2 * (x - b) > 0 := mul_pos hs2 (by linarith)
      have h3 : a * (y - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
      linarith

theorem seg_fwd (A B C z p : Int × Int)
    (hs : 0 < det2 A B C * det2 A B z) (ht : 0 < det2 A B C * det2 B C z)
    (h1a : 0 ≤ det2 A B z * det2 A B p) (h1b : 0 ≤ det2 A B z * det2 B z p)
    (h1c : 0 ≤ det2 A B z * det2 z A p)
    (h2c : 0 ≤ det2 B C z * det2 z B p) :
    det2 B z p = 0 ∧ 0 ≤ det2 A B z * det2 A B p ∧
      0 ≤ det2 A B z * (det2 A B z - det2 A B p) := by
  have hd : det2 A B C ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs; exact lt_irrefl 0 hs
  have hst : 0 < det2 A B z * det2 B C z := by
    by_contra h
    push_neg at h
    have e : (det2 A B C * det2 A B z) * (det2 A B C * det2 B C z)
        = det2 A B C ^ 2 * (det2 A B z * det2 B C z) := by ring
    have h4 : 0 < (det2 A B C * det2 A B z) * (det2 A B C * det2 B C z) := mul_pos hs ht
    have h5 : det2 A B C ^ 2 * (det2 A B z * det2 B C z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
    linarith
  have hzB : det2 z B p = -det2 B z p := by simp only [det2]; ring
  rw [hzB] at h2c
  have hq : det2 B z p = 0 := by
    rcases lt_trichotomy (det2 B z p) 0 with hq | hq | hq
    · exfalso
      have hsn : det2 A B z ≤ 0 := by nlinarith
      have htn : 0 ≤ det2 B C z := by nlinarith
      have := mul_nonpos_of_nonpos_of_nonneg hsn htn
      linarith
    · exact hq
    · exfalso
      have hsn : 0 ≤ det2 A B z := by nlinarith
      have htn : det2 B C z ≤ 0 := by nlinarith
      have := mul_nonpos_of_nonneg_of_nonpos hsn htn
      linarith
  refine ⟨hq, h1a, ?_⟩
  have hid : det2 A B C * (det2 z A p - (det2 A B z - det2 A B p)) = -(det2 A B C * det2 B z p) := by
    simp only [det2]; ring
  have hzA : det2 z A p = det2 A B z - det2 A B p := by
    have : det2 A B C * (det2 z A p - (det2 A B z - det2 A B p)) = 0 := by
      rw [hid, hq]; ring
    have := (mul_eq_zero.mp this).resolve_left hd
    linarith
  rw [← hzA]
  exact h1c

theorem zA_eq (A B C z p : Int × Int) (hd : det2 A B C ≠ 0) (hq : det2 B z p = 0) :
    det2 z A p = det2 A B z - det2 A B p := by
  have hid : det2 A B C * (det2 z A p - (det2 A B z - det2 A B p)) = -(det2 A B C * det2 B z p) := by
    simp only [det2]; ring
  have : det2 A B C * (det2 z A p - (det2 A B z - det2 A B p)) = 0 := by
    rw [hid, hq]; ring
  have := (mul_eq_zero.mp this).resolve_left hd
  linarith

theorem box_of_line (A B C z p : Int × Int) (hs : 0 < det2 A B C * det2 A B z)
    (hq : det2 B z p = 0) (F1 : 0 ≤ det2 A B z * det2 A B p)
    (F2 : 0 ≤ det2 A B z * (det2 A B z - det2 A B p)) :
    min B.1 z.1 ≤ p.1 ∧ p.1 ≤ max B.1 z.1 ∧ min B.2 z.2 ≤ p.2 ∧ p.2 ≤ max B.2 z.2 := by
  have hs0 : det2 A B z ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hs; exact lt_irrefl 0 hs
  have k1 : det2 A B z * (p.1 - B.1) - det2 A B p * (z.1 - B.1) = (A.1 - B.1) * det2 B z p := by
    simp only [det2]; ring
  have k2 : det2 A B z * (p.2 - B.2) - det2 A B p * (z.2 - B.2) = (A.2 - B.2) * det2 B z p := by
    simp only [det2]; ring
  rw [hq, mul_zero] at k1 k2
  have e1 : det2 A B z ^ 2 * (p.1 - B.1) = (det2 A B z * det2 A B p) * (z.1 - B.1) := by
    linear_combination det2 A B z * k1
  have e2 : det2 A B z ^ 2 * (p.2 - B.2) = (det2 A B z * det2 A B p) * (z.2 - B.2) := by
    linear_combination det2 A B z * k2
  have hle : det2 A B z * det2 A B p ≤ det2 A B z ^ 2 := by nlinarith
  exact ⟨(betw _ _ _ _ _ hs0 F1 hle e1).1, (betw _ _ _ _ _ hs0 F1 hle e1).2,
    (betw _ _ _ _ _ hs0 F1 hle e2).1, (betw _ _ _ _ _ hs0 F1 hle e2).2⟩

theorem btw_prod (x b y : Int) (h : min b y ≤ x ∧ x ≤ max b y) :
    0 ≤ (x - b) * (y - b) ∧ 0 ≤ (y - x) * (y - b) := by
  rcases le_total b y with hby | hby
  · rw [min_eq_left hby, max_eq_right hby] at h
    constructor <;> nlinarith [h.1, h.2]
  · rw [min_eq_right hby, max_eq_left hby] at h
    constructor <;> nlinarith [h.1, h.2]

theorem line_of_box (A B C z p : Int × Int) (hs : 0 < det2 A B C * det2 A B z)
    (hbx : min B.1 z.1 ≤ p.1 ∧ p.1 ≤ max B.1 z.1)
    (hby : min B.2 z.2 ≤ p.2 ∧ p.2 ≤ max B.2 z.2)
    (hcol : (p.1 - B.1) * (z.2 - B.2) = (p.2 - B.2) * (z.1 - B.1)) :
    0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * (det2 A B z - det2 A B p) := by
  have hs0 : det2 A B z ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hs; exact lt_irrefl 0 hs
  have hq : det2 B z p = 0 := by
    simp only [det2]; linear_combination -hcol
  have k1 : det2 A B z * (p.1 - B.1) - det2 A B p * (z.1 - B.1) = (A.1 - B.1) * det2 B z p := by
    simp only [det2]; ring
  have k2 : det2 A B z * (p.2 - B.2) - det2 A B p * (z.2 - B.2) = (A.2 - B.2) * det2 B z p := by
    simp only [det2]; ring
  rw [hq, mul_zero] at k1 k2
  have f1 : det2 A B z * det2 A B p * (z.1 - B.1) = det2 A B z ^ 2 * (p.1 - B.1) := by
    linear_combination (-det2 A B z) * k1
  have f2 : det2 A B z * det2 A B p * (z.2 - B.2) = det2 A B z ^ 2 * (p.2 - B.2) := by
    linear_combination (-det2 A B z) * k2
  have hN : 0 < (z.1 - B.1) ^ 2 + (z.2 - B.2) ^ 2 := by
    by_contra h
    push_neg at h
    have e1 : z.1 = B.1 := by nlinarith [sq_nonneg (z.1 - B.1), sq_nonneg (z.2 - B.2)]
    have e2 : z.2 = B.2 := by nlinarith [sq_nonneg (z.1 - B.1), sq_nonneg (z.2 - B.2)]
    apply hs0
    simp only [det2, e1, e2]; ring
  have b1 := btw_prod _ _ _ hbx
  have b2 := btw_prod _ _ _ hby
  have key1 : det2 A B z * det2 A B p * ((z.1 - B.1) ^ 2 + (z.2 - B.2) ^ 2)
      = det2 A B z ^ 2 * ((p.1 - B.1) * (z.1 - B.1) + (p.2 - B.2) * (z.2 - B.2)) := by
    linear_combination (z.1 - B.1) * f1 + (z.2 - B.2) * f2
  have key2 : det2 A B z * (det2 A B z - det2 A B p) * ((z.1 - B.1) ^ 2 + (z.2 - B.2) ^ 2)
      = det2 A B z ^ 2 * ((z.1 - p.1) * (z.1 - B.1) + (z.2 - p.2) * (z.2 - B.2)) := by
    linear_combination (-(z.1 - B.1)) * f1 - (z.2 - B.2) * f2 + 0 * hq
  constructor
  · by_contra h
    push_neg at h
    have := mul_neg_of_neg_of_pos h hN
    have hpos : 0 ≤ det2 A B z ^ 2 * ((p.1 - B.1) * (z.1 - B.1) + (p.2 - B.2) * (z.2 - B.2)) :=
      mul_nonneg (sq_nonneg _) (add_nonneg b1.1 b2.1)
    linarith
  · by_contra h
    push_neg at h
    have := mul_neg_of_neg_of_pos h hN
    have hpos : 0 ≤ det2 A B z ^ 2 * ((z.1 - p.1) * (z.1 - B.1) + (z.2 - p.2) * (z.2 - B.2)) :=
      mul_nonneg (sq_nonneg _) (add_nonneg b1.2 b2.2)
    linarith

theorem pair_iff (A B C z p : Int × Int) (hs : 0 < det2 A B C * det2 A B z)
    (ht : 0 < det2 A B C * det2 B C z) :
    ((0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧ 0 ≤ det2 A B z * det2 z A p) ∧
     (0 ≤ det2 B C z * det2 B C p ∧ 0 ≤ det2 B C z * det2 C z p ∧ 0 ≤ det2 B C z * det2 z B p)) ↔
    ((min B.1 z.1 ≤ p.1 ∧ p.1 ≤ max B.1 z.1 ∧ min B.2 z.2 ≤ p.2 ∧ p.2 ≤ max B.2 z.2) ∧
     (p.1 - B.1) * (z.2 - B.2) = (p.2 - B.2) * (z.1 - B.1)) := by
  have hd : det2 A B C ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs; exact lt_irrefl 0 hs
  have hs0 : det2 A B z ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hs; exact lt_irrefl 0 hs
  constructor
  · rintro ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩
    obtain ⟨hq, F1, F2⟩ := seg_fwd A B C z p hs ht a1 b1 c1 c2
    have hbox := box_of_line A B C z p hs hq F1 F2
    refine ⟨hbox, ?_⟩
    simp only [det2] at hq
    linear_combination -hq
  · rintro ⟨⟨hb1, hb2, hb3, hb4⟩, hcol⟩
    obtain ⟨F1, F2⟩ := line_of_box A B C z p hs ⟨hb1, hb2⟩ ⟨hb3, hb4⟩ hcol
    have hq : det2 B z p = 0 := by
      simp only [det2]; linear_combination -hcol
    have I1 : det2 A B C * det2 B z p = det2 A B z * det2 B C p - det2 B C z * det2 A B p := by
      simp only [det2]; ring
    have hsXtW : det2 A B z * det2 B C p = det2 B C z * det2 A B p := by
      have : det2 A B z * det2 B C p - det2 B C z * det2 A B p = 0 := by
        rw [← I1, hq, mul_zero]
      linarith
    have k6 : det2 A B z * det2 C z p
        = det2 B C z * (det2 A B z - det2 A B p) - (det2 C A z + det2 B C z) * det2 B z p := by
      simp only [det2]; ring
    have hzB : det2 z B p = -det2 B z p := by simp only [det2]; ring
    have hs2 : 0 < det2 A B z ^ 2 := by positivity
    refine ⟨⟨F1, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [hq, mul_zero]
    · rw [zA_eq A B C z p hd hq]; exact F2
    · have e : (det2 B C z * det2 B C p) * det2 A B z ^ 2
          = det2 B C z ^ 2 * (det2 A B z * det2 A B p) := by
        linear_combination (det2 B C z * det2 A B z) * hsXtW
      have hnn : 0 ≤ (det2 B C z * det2 B C p) * det2 A B z ^ 2 := by
        rw [e]; exact mul_nonneg (sq_nonneg _) F1
      by_contra h
      push_neg at h
      have := mul_neg_of_neg_of_pos h hs2
      linarith
    · have k6' : det2 A B z * det2 C z p = det2 B C z * (det2 A B z - det2 A B p) := by
        rw [k6, hq, mul_zero, sub_zero]
      have e : (det2 B C z * det2 C z p) * det2 A B z ^ 2
          = det2 B C z ^ 2 * (det2 A B z * (det2 A B z - det2 A B p)) := by
        linear_combination (det2 B C z * det2 A B z) * k6'
      have hnn : 0 ≤ (det2 B C z * det2 C z p) * det2 A B z ^ 2 := by
        rw [e]; exact mul_nonneg (sq_nonneg _) F2
      by_contra h
      push_neg at h
      have := mul_neg_of_neg_of_pos h hs2
      linarith
    · rw [hzB, hq]; simp

end PickPair


namespace PickBase


theorem det2_PQP (P Q : Int × Int) : det2 P Q P = 0 := by simp only [det2]; ring
theorem det2_PQQ (P Q : Int × Int) : det2 P Q Q = 0 := by simp only [det2]; ring
theorem det2_rot1 (A B C : Int × Int) : det2 B C A = det2 A B C := by simp only [det2]; ring
theorem det2_rot2 (A B C : Int × Int) : det2 C A B = det2 A B C := by simp only [det2]; ring

theorem eq_of_two_lines (P Q R p : Int × Int) (hd : det2 P Q R ≠ 0)
    (h1 : det2 P Q p = 0) (h2 : det2 Q R p = 0) : p = Q := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨P1, P2⟩ := P
  obtain ⟨Q1, Q2⟩ := Q
  obtain ⟨R1, R2⟩ := R
  simp only [det2] at h1 h2 hd
  simp only [Prod.mk.injEq]
  have ea : ((Q1 - P1) * (R2 - Q2) - (Q2 - P2) * (R1 - Q1)) * (p1 - Q1) = 0 := by
    linear_combination (R1 - Q1) * h1 - (Q1 - P1) * h2
  have eb : ((Q1 - P1) * (R2 - Q2) - (Q2 - P2) * (R1 - Q1)) * (p2 - Q2) = 0 := by
    linear_combination (R2 - Q2) * h1 - (Q2 - P2) * h2
  have hdet : (Q1 - P1) * (R2 - Q2) - (Q2 - P2) * (R1 - Q1) ≠ 0 := by
    intro h0; apply hd; linear_combination h0
  constructor
  · have := (mul_eq_zero.mp ea).resolve_left hdet; linarith
  · have := (mul_eq_zero.mp eb).resolve_left hdet; linarith

theorem closed_unimodular_iff (A B C p : Int × Int) (hd : det2 A B C * det2 A B C = 1) :
    (0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧ 0 ≤ det2 A B C * det2 C A p) ↔
    (p = A ∨ p = B ∨ p = C) := by
  have hdne : det2 A B C ≠ 0 := by
    intro h0; rw [h0] at hd; norm_num at hd
  have sum : det2 A B p + det2 B C p + det2 C A p = det2 A B C := by
    simp only [det2]; ring
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hsum : det2 A B C * det2 A B p + det2 A B C * det2 B C p + det2 A B C * det2 C A p = 1 := by
      linear_combination det2 A B C * sum + hd
    have hcases : (det2 A B C * det2 A B p = 0 ∧ det2 A B C * det2 B C p = 0 ∧ det2 A B C * det2 C A p = 1) ∨
        (det2 A B C * det2 A B p = 0 ∧ det2 A B C * det2 B C p = 1 ∧ det2 A B C * det2 C A p = 0) ∨
        (det2 A B C * det2 A B p = 1 ∧ det2 A B C * det2 B C p = 0 ∧ det2 A B C * det2 C A p = 0) := by
      omega
    rcases hcases with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · -- W = 0 and X = 0: p = B
      have f1 : det2 A B p = 0 := (mul_eq_zero.mp e1).resolve_left hdne
      have f2 : det2 B C p = 0 := (mul_eq_zero.mp e2).resolve_left hdne
      right; left
      exact eq_of_two_lines A B C p hdne f1 f2
    · -- W = 0 and Y = 0: p = A
      have f1 : det2 A B p = 0 := (mul_eq_zero.mp e1).resolve_left hdne
      have f3 : det2 C A p = 0 := (mul_eq_zero.mp e3).resolve_left hdne
      left
      apply eq_of_two_lines B A C p
      · rw [show det2 B A C = -det2 A B C by simp only [det2]; ring]
        exact neg_ne_zero.mpr hdne
      · simp only [det2] at f1 ⊢; linear_combination -f1
      · simp only [det2] at f3 ⊢; linear_combination -f3
    · -- X = 0 and Y = 0: p = C
      have f2 : det2 B C p = 0 := (mul_eq_zero.mp e2).resolve_left hdne
      have f3 : det2 C A p = 0 := (mul_eq_zero.mp e3).resolve_left hdne
      right; right
      exact eq_of_two_lines B C A p (by rw [det2_rot1]; exact hdne) f2 f3
  · rintro (h | h | h) <;> rw [h]
    all_goals simp [det2_PQP, det2_PQQ, det2_rot1, det2_rot2, mul_self_nonneg]

end PickBase


namespace PickCut

open PickSegment PickContain PickCover PickTriple PickPair

theorem card_union3 {α : Type*} [DecidableEq α] (S1 S2 S3 : Finset α) :
    (S1 ∪ S2 ∪ S3).card + (S1 ∩ S2).card + (S2 ∩ S3).card + (S1 ∩ S3).card
      = S1.card + S2.card + S3.card + (S1 ∩ S2 ∩ S3).card := by
  have h1 := Finset.card_union_add_card_inter (S1 ∪ S2) S3
  have h2 := Finset.card_union_add_card_inter S1 S2
  have h3 := Finset.card_union_add_card_inter (S1 ∩ S3) (S2 ∩ S3)
  have e1 : (S1 ∪ S2) ∩ S3 = (S1 ∩ S3) ∪ (S2 ∩ S3) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have e2 : (S1 ∩ S3) ∩ (S2 ∩ S3) = S1 ∩ S2 ∩ S3 := by
    ext x; simp only [Finset.mem_inter]; tauto
  rw [e1] at h1
  rw [e2] at h3
  omega

theorem mem_segZ_iff' (P Q p : Int × Int) : p ∈ segZ P Q ↔
    (min P.1 Q.1 ≤ p.1 ∧ p.1 ≤ max P.1 Q.1 ∧ min P.2 Q.2 ≤ p.2 ∧ p.2 ≤ max P.2 Q.2) ∧
    (p.1 - P.1) * (Q.2 - P.2) = (p.2 - P.2) * (Q.1 - P.1) := by
  simp only [segZ, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

theorem interior_cut_count (A B C z : Int × Int) (Q : Finset (Int × Int))
    (hs : 0 < det2 A B C * det2 A B z) (ht : 0 < det2 A B C * det2 B C z)
    (hu : 0 < det2 A B C * det2 C A z)
    (hQ : ∀ p : Int × Int, (0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p) → p ∈ Q) :
    (Q.filter (fun p => 0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p)).card
      + (segZ B z).card + (segZ C z).card + (segZ A z).card
      = (Q.filter (fun p => (0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧
            0 ≤ det2 A B z * det2 z A p))).card
        + (Q.filter (fun p => (0 ≤ det2 B C z * det2 B C p ∧ 0 ≤ det2 B C z * det2 C z p ∧
            0 ≤ det2 B C z * det2 z B p))).card
        + (Q.filter (fun p => (0 ≤ det2 C A z * det2 C A p ∧ 0 ≤ det2 C A z * det2 A z p ∧
            0 ≤ det2 C A z * det2 z C p))).card + 1 := by
  have hr1 : 0 < det2 B C A * det2 B C z := by rw [det2_rot1]; exact ht
  have hr2 : 0 < det2 B C A * det2 C A z := by rw [det2_rot1]; exact hu
  have hr3 : 0 < det2 C A B * det2 C A z := by rw [det2_rot2]; exact hu
  have hr4 : 0 < det2 C A B * det2 A B z := by rw [det2_rot2]; exact hs
  have hunion : Q.filter (fun p => 0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p)
      = (Q.filter (fun p => (0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧
            0 ≤ det2 A B z * det2 z A p))) ∪
        (Q.filter (fun p => (0 ≤ det2 B C z * det2 B C p ∧ 0 ≤ det2 B C z * det2 C z p ∧
            0 ≤ det2 B C z * det2 z B p))) ∪
        (Q.filter (fun p => (0 ≤ det2 C A z * det2 C A p ∧ 0 ≤ det2 C A z * det2 A z p ∧
            0 ≤ det2 C A z * det2 z C p))) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpQ, hp⟩
      rcases cover_pt A B C z p hs ht hu hp.1 hp.2.1 hp.2.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hpQ, h⟩)
      · exact Or.inl (Or.inr ⟨hpQ, h⟩)
      · exact Or.inr ⟨hpQ, h⟩
    · rintro ((⟨hpQ, h⟩ | ⟨hpQ, h⟩) | ⟨hpQ, h⟩)
      · exact ⟨hpQ, contain_sub A B C z p hs ht hu h.1 h.2.1 h.2.2⟩
      · exact ⟨hpQ, contain_BCz A B C z p hs ht hu h.1 h.2.1 h.2.2⟩
      · exact ⟨hpQ, contain_CAz A B C z p hs ht hu h.1 h.2.1 h.2.2⟩
  have h12 : (Q.filter (fun p => (0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧
            0 ≤ det2 A B z * det2 z A p))) ∩
        (Q.filter (fun p => (0 ≤ det2 B C z * det2 B C p ∧ 0 ≤ det2 B C z * det2 C z p ∧
            0 ≤ det2 B C z * det2 z B p))) = segZ B z := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter, mem_segZ_iff']
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      exact (pair_iff A B C z p hs ht).mp ⟨h1, h2⟩
    · intro h
      obtain ⟨h1, h2⟩ := (pair_iff A B C z p hs ht).mpr h
      have hpQ : p ∈ Q := hQ p (contain_sub A B C z p hs ht hu h1.1 h1.2.1 h1.2.2)
      exact ⟨⟨hpQ, h1⟩, ⟨hpQ, h2⟩⟩
  have h23 : (Q.filter (fun p => (0 ≤ det2 B C z * det2 B C p ∧ 0 ≤ det2 B C z * det2 C z p ∧
            0 ≤ det2 B C z * det2 z B p))) ∩
        (Q.filter (fun p => (0 ≤ det2 C A z * det2 C A p ∧ 0 ≤ det2 C A z * det2 A z p ∧
            0 ≤ det2 C A z * det2 z C p))) = segZ C z := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter, mem_segZ_iff']
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      exact (pair_iff B C A z p hr1 hr2).mp ⟨h1, h2⟩
    · intro h
      obtain ⟨h1, h2⟩ := (pair_iff B C A z p hr1 hr2).mpr h
      have hpQ : p ∈ Q := hQ p (contain_BCz A B C z p hs ht hu h1.1 h1.2.1 h1.2.2)
      exact ⟨⟨hpQ, h1⟩, ⟨hpQ, h2⟩⟩
  have h13 : (Q.filter (fun p => (0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧
            0 ≤ det2 A B z * det2 z A p))) ∩
        (Q.filter (fun p => (0 ≤ det2 C A z * det2 C A p ∧ 0 ≤ det2 C A z * det2 A z p ∧
            0 ≤ det2 C A z * det2 z C p))) = segZ A z := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter, mem_segZ_iff']
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      exact (pair_iff C A B z p hr3 hr4).mp ⟨h2, h1⟩
    · intro h
      obtain ⟨h1, h2⟩ := (pair_iff C A B z p hr3 hr4).mpr h
      have hpQ : p ∈ Q := hQ p (contain_sub A B C z p hs ht hu h2.1 h2.2.1 h2.2.2)
      exact ⟨⟨hpQ, h2⟩, ⟨hpQ, h1⟩⟩
  have hzQ : z ∈ Q := hQ z ⟨hs.le, ht.le, hu.le⟩
  have h123 : (Q.filter (fun p => (0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧
            0 ≤ det2 A B z * det2 z A p))) ∩
        (Q.filter (fun p => (0 ≤ det2 B C z * det2 B C p ∧ 0 ≤ det2 B C z * det2 C z p ∧
            0 ≤ det2 B C z * det2 z B p))) ∩
        (Q.filter (fun p => (0 ≤ det2 C A z * det2 C A p ∧ 0 ≤ det2 C A z * det2 A z p ∧
            0 ≤ det2 C A z * det2 z C p))) = {z} := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, ⟨_, h3⟩⟩
      exact triple_eq_z A B C z p hs ht hu h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 h3.1 h3.2.1 h3.2.2
    · intro h
      rw [h]
      refine ⟨⟨⟨hzQ, ?_, ?_, ?_⟩, ⟨hzQ, ?_, ?_, ?_⟩⟩, ⟨hzQ, ?_, ?_, ?_⟩⟩ <;>
        first | exact mul_self_nonneg _ | simp [PickBase.det2_PQQ, PickBase.det2_PQP]
  have key := card_union3 (Q.filter (fun p => (0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧
            0 ≤ det2 A B z * det2 z A p)))
      (Q.filter (fun p => (0 ≤ det2 B C z * det2 B C p ∧ 0 ≤ det2 B C z * det2 C z p ∧
            0 ≤ det2 B C z * det2 z B p)))
      (Q.filter (fun p => (0 ≤ det2 C A z * det2 C A p ∧ 0 ≤ det2 C A z * det2 A z p ∧
            0 ≤ det2 C A z * det2 z C p)))
  rw [h123, h12, h23, h13, Finset.card_singleton, ← hunion] at key
  omega

end PickCut


namespace PickEdge


theorem nonneg_of_mul_sq (x c : Int) (hc : c ≠ 0) (h : 0 ≤ x * (c * c)) : 0 ≤ x := by
  by_contra hneg
  push_neg at hneg
  have hcc : 0 < c * c := mul_self_pos.mpr hc
  have := mul_neg_of_neg_of_pos hneg hcc
  linarith

theorem helper2 (d k q L : Int) (hd : d ≠ 0) (e : d * q = k * L) (hL : 0 ≤ d * L) : 0 ≤ k * q := by
  apply nonneg_of_mul_sq _ d hd
  have h1 : (k * q) * (d * d) = k ^ 2 * (d * L) := by linear_combination (k * d) * e
  rw [h1]; exact mul_nonneg (sq_nonneg k) hL

theorem helper3 (d k q L : Int) (hd : d ≠ 0) (e : d * q = L) (hL : 0 ≤ k * d * L) : 0 ≤ k * q := by
  apply nonneg_of_mul_sq _ d hd
  have h1 : (k * q) * (d * d) = k * d * L := by linear_combination (k * d) * e
  rw [h1]; exact hL

theorem I1 (A B C z p : Int × Int) : det2 A B C * det2 B z p = det2 A B z * det2 B C p - det2 B C z * det2 A B p := by
  simp only [det2]; ring
theorem I2 (A B C z p : Int × Int) : det2 A B C * det2 z A p = det2 A B z * det2 C A p - det2 C A z * det2 A B p := by
  simp only [det2]; ring
theorem I5 (A B C z p : Int × Int) : det2 A B C * det2 A z p = det2 C A z * det2 A B p - det2 A B z * det2 C A p := by
  simp only [det2]; ring
theorem I6 (A B C z p : Int × Int) : det2 A B C * det2 z C p = det2 C A z * det2 B C p - det2 B C z * det2 C A p := by
  simp only [det2]; ring

theorem cover_edge (A B C z p : Int × Int) (hd : det2 A B C ≠ 0)
    (hs : 0 < det2 A B C * det2 A B z) (hu : 0 < det2 A B C * det2 C A z)
    (ht0 : det2 B C z = 0)
    (hW : 0 ≤ det2 A B C * det2 A B p) (hX : 0 ≤ det2 A B C * det2 B C p)
    (hY : 0 ≤ det2 A B C * det2 C A p) :
    (0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧ 0 ≤ det2 A B z * det2 z A p) ∨
    (0 ≤ det2 C A z * det2 A z p ∧ 0 ≤ det2 C A z * det2 z C p ∧ 0 ≤ det2 C A z * det2 C A p) := by
  have e1 := I1 A B C z p
  rw [ht0, zero_mul, sub_zero] at e1
  have e6 := I6 A B C z p
  rw [ht0, zero_mul, sub_zero] at e6
  have hud : 0 ≤ det2 C A z * det2 A B C := by rw [mul_comm]; exact hu.le
  have hsd : 0 ≤ det2 A B z * det2 A B C := by rw [mul_comm]; exact hs.le
  rcases le_total (det2 A B z * det2 C A p) (det2 C A z * det2 A B p) with hc | hc
  · right
    refine ⟨?_, ?_, ?_⟩
    · exact helper3 _ _ _ _ hd (I5 A B C z p) (mul_nonneg hud (sub_nonneg.mpr hc))
    · exact helper2 _ _ _ _ hd e6 hX
    · exact nonneg_of_mul_sq _ _ hd (by
        have h : det2 C A z * det2 C A p * (det2 A B C * det2 A B C)
            = (det2 C A z * det2 A B C) * (det2 A B C * det2 C A p) := by ring
        rw [h]; exact mul_nonneg hud hY)
  · left
    refine ⟨?_, ?_, ?_⟩
    · exact nonneg_of_mul_sq _ _ hd (by
        have h : det2 A B z * det2 A B p * (det2 A B C * det2 A B C)
            = (det2 A B z * det2 A B C) * (det2 A B C * det2 A B p) := by ring
        rw [h]; exact mul_nonneg hsd hW)
    · exact helper2 _ _ _ _ hd e1 hX
    · exact helper3 _ _ _ _ hd (I2 A B C z p) (mul_nonneg hsd (sub_nonneg.mpr hc))

theorem contain_edgeL (A B C z p : Int × Int)
    (hs : 0 < det2 A B C * det2 A B z) (hu : 0 < det2 A B C * det2 C A z)
    (ht0 : det2 B C z = 0)
    (g1 : 0 ≤ det2 A B z * det2 A B p) (g2 : 0 ≤ det2 A B z * det2 B z p)
    (g3 : 0 ≤ det2 A B z * det2 z A p) :
    0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧ 0 ≤ det2 A B C * det2 C A p := by
  have hs_ne : det2 A B z ≠ 0 := by
    intro h; rw [h, mul_zero] at hs; exact lt_irrefl 0 hs
  have e1 := I1 A B C z p
  rw [ht0, zero_mul, sub_zero] at e1
  have e2 := I2 A B C z p
  refine ⟨?_, ?_, ?_⟩
  · apply nonneg_of_mul_sq _ _ hs_ne
    have h : det2 A B C * det2 A B p * (det2 A B z * det2 A B z)
        = (det2 A B C * det2 A B z) * (det2 A B z * det2 A B p) := by ring
    rw [h]; exact mul_nonneg hs.le g1
  · apply nonneg_of_mul_sq _ _ hs_ne
    have h : det2 A B C * det2 B C p * (det2 A B z * det2 A B z)
        = (det2 A B C * det2 A B C) * (det2 A B z * det2 B z p) := by
      linear_combination (-(det2 A B C * det2 A B z)) * e1
    rw [h]; exact mul_nonneg (mul_self_nonneg _) g2
  · apply nonneg_of_mul_sq _ _ hs_ne
    have h : det2 A B C * det2 C A p * (det2 A B z * det2 A B z)
        = (det2 A B C * det2 C A z) * (det2 A B z * det2 A B p)
          + (det2 A B C * det2 A B C) * (det2 A B z * det2 z A p) := by
      linear_combination (-(det2 A B C * det2 A B z)) * e2
    rw [h]; exact add_nonneg (mul_nonneg hu.le g1) (mul_nonneg (mul_self_nonneg _) g3)

theorem contain_edgeR (A B C z p : Int × Int)
    (hs : 0 < det2 A B C * det2 A B z) (hu : 0 < det2 A B C * det2 C A z)
    (ht0 : det2 B C z = 0)
    (g1 : 0 ≤ det2 C A z * det2 A z p) (g2 : 0 ≤ det2 C A z * det2 z C p)
    (g3 : 0 ≤ det2 C A z * det2 C A p) :
    0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧ 0 ≤ det2 A B C * det2 C A p := by
  have hu_ne : det2 C A z ≠ 0 := by
    intro h; rw [h, mul_zero] at hu; exact lt_irrefl 0 hu
  have e6 := I6 A B C z p
  rw [ht0, zero_mul, sub_zero] at e6
  have e5 := I5 A B C z p
  refine ⟨?_, ?_, ?_⟩
  · apply nonneg_of_mul_sq _ _ hu_ne
    have hs_ne : det2 A B z ≠ 0 := by
      intro h; rw [h, mul_zero] at hs; exact lt_irrefl 0 hs
    have h : det2 A B C * det2 A B p * (det2 C A z * det2 C A z)
        = (det2 A B C * det2 A B z) * (det2 C A z * det2 C A p)
          + (det2 A B C * det2 A B C) * (det2 C A z * det2 A z p) := by
      linear_combination (-(det2 A B C * det2 C A z)) * e5
    rw [h]; exact add_nonneg (mul_nonneg hs.le g3) (mul_nonneg (mul_self_nonneg _) g1)
  · apply nonneg_of_mul_sq _ _ hu_ne
    have h : det2 A B C * det2 B C p * (det2 C A z * det2 C A z)
        = (det2 A B C * det2 A B C) * (det2 C A z * det2 z C p) := by
      linear_combination (-(det2 A B C * det2 C A z)) * e6
    rw [h]; exact mul_nonneg (mul_self_nonneg _) g2
  · apply nonneg_of_mul_sq _ _ hu_ne
    have h : det2 A B C * det2 C A p * (det2 C A z * det2 C A z)
        = (det2 A B C * det2 C A z) * (det2 C A z * det2 C A p) := by ring
    rw [h]; exact mul_nonneg hu.le g3

theorem betw (s a x y b : Int) (hs : s ≠ 0) (h0 : 0 ≤ a) (h1 : a ≤ s ^ 2)
    (e : s ^ 2 * (x - b) = a * (y - b)) : min b y ≤ x ∧ x ≤ max b y := by
  have hs2 : 0 < s ^ 2 := by positivity
  rcases le_total b y with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · by_contra hc
      push_neg at hc
      have h2 : s ^ 2 * (x - b) < 0 := mul_neg_of_pos_of_neg hs2 (by linarith)
      have h3 : 0 ≤ a * (y - b) := mul_nonneg h0 (by linarith)
      linarith
    · by_contra hc
      push_neg at hc
      have h2 : 0 < s ^ 2 * (x - y) := mul_pos hs2 (by linarith)
      have h3 : (s ^ 2 - a) * (y - b) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · by_contra hc
      push_neg at hc
      have h2 : 0 < s ^ 2 * (y - x) := mul_pos hs2 (by linarith)
      have h3 : a * (b - y) ≥ 0 := mul_nonneg h0 (by linarith)
      nlinarith
    · by_contra hc
      push_neg at hc
      have h2 : s ^ 2 * (x - b) > 0 := mul_pos hs2 (by linarith)
      have h3 : a * (y - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
      linarith

theorem btw_prod (x b y : Int) (h : min b y ≤ x ∧ x ≤ max b y) :
    0 ≤ (x - b) * (y - b) ∧ 0 ≤ (y - x) * (y - b) := by
  rcases le_total b y with hby | hby
  · rw [min_eq_left hby, max_eq_right hby] at h
    constructor <;> nlinarith [h.1, h.2]
  · rw [min_eq_right hby, max_eq_left hby] at h
    constructor <;> nlinarith [h.1, h.2]

theorem line_of_box_A (A B C z p : Int × Int) (hs : 0 < det2 A B C * det2 A B z)
    (hbx : min A.1 z.1 ≤ p.1 ∧ p.1 ≤ max A.1 z.1)
    (hby : min A.2 z.2 ≤ p.2 ∧ p.2 ≤ max A.2 z.2)
    (hcol : (p.1 - A.1) * (z.2 - A.2) = (p.2 - A.2) * (z.1 - A.1)) :
    0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * (det2 A B z - det2 A B p) := by
  have hs0 : det2 A B z ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hs; exact lt_irrefl 0 hs
  have hq : det2 z A p = 0 := by
    simp only [det2]
    first | linear_combination hcol | linear_combination -hcol
  have k1 : det2 A B z * (p.1 - A.1) - det2 A B p * (z.1 - A.1) = (B.1 - A.1) * det2 z A p := by
    simp only [det2]; ring
  have k2 : det2 A B z * (p.2 - A.2) - det2 A B p * (z.2 - A.2) = (B.2 - A.2) * det2 z A p := by
    simp only [det2]; ring
  rw [hq, mul_zero] at k1 k2
  have f1 : det2 A B z * det2 A B p * (z.1 - A.1) = det2 A B z ^ 2 * (p.1 - A.1) := by
    linear_combination (-det2 A B z) * k1
  have f2 : det2 A B z * det2 A B p * (z.2 - A.2) = det2 A B z ^ 2 * (p.2 - A.2) := by
    linear_combination (-det2 A B z) * k2
  have hN : 0 < (z.1 - A.1) ^ 2 + (z.2 - A.2) ^ 2 := by
    by_contra h
    push_neg at h
    have e1 : z.1 = A.1 := by nlinarith [sq_nonneg (z.1 - A.1), sq_nonneg (z.2 - A.2)]
    have e2 : z.2 = A.2 := by nlinarith [sq_nonneg (z.1 - A.1), sq_nonneg (z.2 - A.2)]
    apply hs0
    simp only [det2, e1, e2]; ring
  have b1 := btw_prod _ _ _ hbx
  have b2 := btw_prod _ _ _ hby
  have key1 : det2 A B z * det2 A B p * ((z.1 - A.1) ^ 2 + (z.2 - A.2) ^ 2)
      = det2 A B z ^ 2 * ((p.1 - A.1) * (z.1 - A.1) + (p.2 - A.2) * (z.2 - A.2)) := by
    linear_combination (z.1 - A.1) * f1 + (z.2 - A.2) * f2
  have key2 : det2 A B z * (det2 A B z - det2 A B p) * ((z.1 - A.1) ^ 2 + (z.2 - A.2) ^ 2)
      = det2 A B z ^ 2 * ((z.1 - p.1) * (z.1 - A.1) + (z.2 - p.2) * (z.2 - A.2)) := by
    linear_combination (-(z.1 - A.1)) * f1 - (z.2 - A.2) * f2
  constructor
  · by_contra h
    push_neg at h
    have := mul_neg_of_neg_of_pos h hN
    have hpos : 0 ≤ det2 A B z ^ 2 * ((p.1 - A.1) * (z.1 - A.1) + (p.2 - A.2) * (z.2 - A.2)) :=
      mul_nonneg (sq_nonneg _) (add_nonneg b1.1 b2.1)
    linarith
  · by_contra h
    push_neg at h
    have := mul_neg_of_neg_of_pos h hN
    have hpos : 0 ≤ det2 A B z ^ 2 * ((z.1 - p.1) * (z.1 - A.1) + (z.2 - p.2) * (z.2 - A.2)) :=
      mul_nonneg (sq_nonneg _) (add_nonneg b1.2 b2.2)
    linarith

theorem pair_edge_iff (A B C z p : Int × Int)
    (hs : 0 < det2 A B C * det2 A B z) (hu : 0 < det2 A B C * det2 C A z)
    (ht0 : det2 B C z = 0) :
    ((0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧ 0 ≤ det2 A B z * det2 z A p) ∧
     (0 ≤ det2 C A z * det2 A z p ∧ 0 ≤ det2 C A z * det2 z C p ∧ 0 ≤ det2 C A z * det2 C A p)) ↔
    ((min A.1 z.1 ≤ p.1 ∧ p.1 ≤ max A.1 z.1 ∧ min A.2 z.2 ≤ p.2 ∧ p.2 ≤ max A.2 z.2) ∧
     (p.1 - A.1) * (z.2 - A.2) = (p.2 - A.2) * (z.1 - A.1)) := by
  have hs0 : det2 A B z ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hs; exact lt_irrefl 0 hs
  have hu0 : det2 C A z ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hu; exact lt_irrefl 0 hu
  have hsu : 0 < det2 A B z * det2 C A z := by
    by_contra h
    push_neg at h
    nlinarith [mul_pos hs hu, mul_nonneg (mul_self_nonneg (det2 A B C))
      (neg_nonneg.mpr h)]
  have J4 : det2 A B z * det2 z C p = det2 C A z * (det2 A B z - det2 A B p) + (det2 A B z - det2 A B C) * det2 z A p := by
    simp only [det2]; ring
  have J5 : det2 A B z * det2 C A p = det2 A B C * det2 z A p + det2 C A z * det2 A B p := by
    simp only [det2]; ring
  have J3 : det2 B z p = det2 A B z - det2 A B p - det2 z A p := by
    simp only [det2]; ring
  have eRA : det2 A z p = - det2 z A p := by simp only [det2]; ring
  constructor
  · rintro ⟨⟨a1, b1, c1⟩, ⟨d1, d2, d3⟩⟩
    rw [eRA] at d1
    have hqA : det2 z A p = 0 := by
      rcases lt_trichotomy (det2 z A p) 0 with h | h | h
      · exfalso
        have hsn : det2 A B z ≤ 0 := by nlinarith
        have hun : 0 ≤ det2 C A z := by nlinarith
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hsn hun]
      · exact h
      · exfalso
        have hsp : 0 ≤ det2 A B z := by nlinarith
        have hun : det2 C A z ≤ 0 := by nlinarith
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hsp hun]
    have hJ4 : det2 A B z * det2 z C p = det2 C A z * (det2 A B z - det2 A B p) := by
      rw [J4, hqA, mul_zero, add_zero]
    have hsq : 0 ≤ det2 A B z * (det2 A B z - det2 A B p) := by
      have hJ : (det2 A B z * (det2 A B z - det2 A B p)) * (det2 C A z * det2 C A z)
          = (det2 A B z * det2 A B z) * (det2 C A z * det2 z C p) := by
        linear_combination (-(det2 A B z * det2 C A z)) * hJ4
      apply nonneg_of_mul_sq _ _ hu0
      rw [hJ]; exact mul_nonneg (mul_self_nonneg _) d2
    have hbox1 : min A.1 z.1 ≤ p.1 ∧ p.1 ≤ max A.1 z.1 := by
      have k1 : det2 A B z * (p.1 - A.1) - det2 A B p * (z.1 - A.1) = (B.1 - A.1) * det2 z A p := by
        simp only [det2]; ring
      rw [hqA, mul_zero] at k1
      have f1 : det2 A B z * det2 A B p * (z.1 - A.1) = det2 A B z ^ 2 * (p.1 - A.1) := by
        linear_combination (-det2 A B z) * k1
      have hle : det2 A B z * det2 A B p ≤ det2 A B z ^ 2 := by nlinarith
      exact betw _ _ _ _ _ hs0 a1 hle (by linear_combination det2 A B z * k1)
    have hbox2 : min A.2 z.2 ≤ p.2 ∧ p.2 ≤ max A.2 z.2 := by
      have k2 : det2 A B z * (p.2 - A.2) - det2 A B p * (z.2 - A.2) = (B.2 - A.2) * det2 z A p := by
        simp only [det2]; ring
      rw [hqA, mul_zero] at k2
      have hle : det2 A B z * det2 A B p ≤ det2 A B z ^ 2 := by nlinarith
      exact betw _ _ _ _ _ hs0 a1 hle (by linear_combination det2 A B z * k2)
    refine ⟨⟨hbox1.1, hbox1.2, hbox2.1, hbox2.2⟩, ?_⟩
    simp only [det2] at hqA
    first | linear_combination hqA | linear_combination -hqA
  · rintro ⟨⟨hb1, hb2, hb3, hb4⟩, hcol⟩
    obtain ⟨F1, F2⟩ := line_of_box_A A B C z p hs ⟨hb1, hb2⟩ ⟨hb3, hb4⟩ hcol
    have hqA : det2 z A p = 0 := by
      simp only [det2]
      first | linear_combination hcol | linear_combination -hcol
    have hqB : det2 B z p = det2 A B z - det2 A B p := by
      rw [J3, hqA, sub_zero]
    have hJ4 : det2 A B z * det2 z C p = det2 C A z * (det2 A B z - det2 A B p) := by
      rw [J4, hqA, mul_zero, add_zero]
    have hJ5 : det2 A B z * det2 C A p = det2 A B z * det2 C A p := rfl
    refine ⟨⟨F1, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [hqB]; exact F2
    · rw [hqA]; simp
    · rw [eRA, hqA]; simp
    · apply nonneg_of_mul_sq _ _ hs0
      have h : (det2 C A z * det2 z C p) * (det2 A B z * det2 A B z)
          = (det2 C A z * det2 C A z) * (det2 A B z * (det2 A B z - det2 A B p)) := by
        linear_combination (det2 C A z * det2 A B z) * hJ4
      rw [h]; exact mul_nonneg (mul_self_nonneg _) F2
    · apply nonneg_of_mul_sq _ _ hs0
      have h : (det2 C A z * det2 C A p) * (det2 A B z * det2 A B z)
          = (det2 C A z * det2 C A z) * (det2 A B z * det2 A B p) := by
        linear_combination (det2 C A z * det2 A B z) * J5 + (det2 C A z * det2 A B z * det2 A B C) * hqA
      rw [h]; exact mul_nonneg (mul_self_nonneg _) F1

end PickEdge


namespace PickBox


theorem bary_id (A B C p : Int × Int) :
    det2 A B C * p.1 = det2 B C p * A.1 + det2 C A p * B.1 + det2 A B p * C.1 := by
  simp only [det2]; ring

theorem bary_id2 (A B C p : Int × Int) :
    det2 A B C * p.2 = det2 B C p * A.2 + det2 C A p * B.2 + det2 A B p * C.2 := by
  simp only [det2]; ring

theorem sum_id (A B C p : Int × Int) :
    det2 B C p + det2 C A p + det2 A B p = det2 A B C := by
  simp only [det2]; ring

theorem coord_bound (A B C p : Int × Int) (m M : Int) (hd : det2 A B C ≠ 0)
    (hA : m ≤ A.1 ∧ A.1 ≤ M) (hB : m ≤ B.1 ∧ B.1 ≤ M) (hC : m ≤ C.1 ∧ C.1 ≤ M)
    (h1 : 0 ≤ det2 A B C * det2 A B p) (h2 : 0 ≤ det2 A B C * det2 B C p)
    (h3 : 0 ≤ det2 A B C * det2 C A p) :
    m ≤ p.1 ∧ p.1 ≤ M := by
  have hpos : 0 < det2 A B C * det2 A B C := mul_self_pos.mpr hd
  have e1 := bary_id A B C p
  have e2 := sum_id A B C p
  have hx : 0 ≤ det2 A B C * det2 B C p := h2
  have hy : 0 ≤ det2 A B C * det2 C A p := h3
  have hw : 0 ≤ det2 A B C * det2 A B p := h1
  -- d^2 (p1 - m) = dX (A1 - m) + dY (B1 - m) + dW (C1 - m) ≥ 0
  have key_lo : det2 A B C * det2 A B C * (p.1 - m) =
      (det2 A B C * det2 B C p) * (A.1 - m) + (det2 A B C * det2 C A p) * (B.1 - m)
        + (det2 A B C * det2 A B p) * (C.1 - m) := by
    linear_combination det2 A B C * e1 + (m * det2 A B C) * e2
  have key_hi : det2 A B C * det2 A B C * (M - p.1) =
      (det2 A B C * det2 B C p) * (M - A.1) + (det2 A B C * det2 C A p) * (M - B.1)
        + (det2 A B C * det2 A B p) * (M - C.1) := by
    linear_combination (-det2 A B C) * e1 + (-(M * det2 A B C)) * e2
  have lo : 0 ≤ det2 A B C * det2 A B C * (p.1 - m) := by
    rw [key_lo]
    have a1 := mul_nonneg hx (show (0:Int) ≤ A.1 - m by linarith [hA.1])
    have a2 := mul_nonneg hy (show (0:Int) ≤ B.1 - m by linarith [hB.1])
    have a3 := mul_nonneg hw (show (0:Int) ≤ C.1 - m by linarith [hC.1])
    linarith
  have hi : 0 ≤ det2 A B C * det2 A B C * (M - p.1) := by
    rw [key_hi]
    have a1 := mul_nonneg hx (show (0:Int) ≤ M - A.1 by linarith [hA.2])
    have a2 := mul_nonneg hy (show (0:Int) ≤ M - B.1 by linarith [hB.2])
    have a3 := mul_nonneg hw (show (0:Int) ≤ M - C.1 by linarith [hC.2])
    linarith
  constructor
  · by_contra h; push_neg at h
    have := mul_neg_of_pos_of_neg hpos (show p.1 - m < 0 by linarith)
    linarith
  · by_contra h; push_neg at h
    have := mul_neg_of_pos_of_neg hpos (show M - p.1 < 0 by linarith)
    linarith

end PickBox

namespace PickEdgeCount

open PickSegment PickCut PickEdge

theorem edge_cut_count (A B C z : Int × Int) (Q : Finset (Int × Int))
    (hs : 0 < det2 A B C * det2 A B z) (hu : 0 < det2 A B C * det2 C A z)
    (ht0 : det2 B C z = 0)
    (hQ : ∀ p : Int × Int, (0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p) → p ∈ Q) :
    (Q.filter (fun p => 0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p)).card + (segZ A z).card
      = (Q.filter (fun p => (0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧
            0 ≤ det2 A B z * det2 z A p))).card
        + (Q.filter (fun p => (0 ≤ det2 C A z * det2 A z p ∧ 0 ≤ det2 C A z * det2 z C p ∧
            0 ≤ det2 C A z * det2 C A p))).card := by
  have hunion : Q.filter (fun p => 0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p)
      = (Q.filter (fun p => (0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧
            0 ≤ det2 A B z * det2 z A p))) ∪
        (Q.filter (fun p => (0 ≤ det2 C A z * det2 A z p ∧ 0 ≤ det2 C A z * det2 z C p ∧
            0 ≤ det2 C A z * det2 C A p))) := by
    have hd : det2 A B C ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hs; exact lt_irrefl 0 hs
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpQ, hp⟩
      rcases cover_edge A B C z p hd hs hu ht0 hp.1 hp.2.1 hp.2.2 with h | h
      · exact Or.inl ⟨hpQ, h⟩
      · exact Or.inr ⟨hpQ, h⟩
    · rintro (⟨hpQ, h⟩ | ⟨hpQ, h⟩)
      · exact ⟨hpQ, contain_edgeL A B C z p hs hu ht0 h.1 h.2.1 h.2.2⟩
      · exact ⟨hpQ, contain_edgeR A B C z p hs hu ht0 h.1 h.2.1 h.2.2⟩
  have hint : (Q.filter (fun p => (0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧
            0 ≤ det2 A B z * det2 z A p))) ∩
        (Q.filter (fun p => (0 ≤ det2 C A z * det2 A z p ∧ 0 ≤ det2 C A z * det2 z C p ∧
            0 ≤ det2 C A z * det2 C A p))) = segZ A z := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter, mem_segZ_iff']
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      exact (pair_edge_iff A B C z p hs hu ht0).mp ⟨h1, h2⟩
    · intro h
      obtain ⟨h1, h2⟩ := (pair_edge_iff A B C z p hs hu ht0).mpr h
      have hpQ : p ∈ Q := hQ p (contain_edgeL A B C z p hs hu ht0 h1.1 h1.2.1 h1.2.2)
      exact ⟨⟨hpQ, h1⟩, ⟨hpQ, h2⟩⟩
  have key := Finset.card_union_add_card_inter
    (Q.filter (fun p => (0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧
            0 ≤ det2 A B z * det2 z A p)))
    (Q.filter (fun p => (0 ≤ det2 C A z * det2 A z p ∧ 0 ≤ det2 C A z * det2 z C p ∧
            0 ≤ det2 C A z * det2 C A p)))
  rw [hint, ← hunion] at key
  omega

end PickEdgeCount

namespace PickGcd

open PickCut PickContain

theorem gcd_add_seg (B C z : Int × Int) (hz : z ∈ PickSegment.segZ B C) :
    Int.gcd (z.1 - B.1) (z.2 - B.2) + Int.gcd (C.1 - z.1) (C.2 - z.2)
      = Int.gcd (C.1 - B.1) (C.2 - B.2) := by
  rw [mem_segZ_iff'] at hz
  obtain ⟨⟨hb1, hb2, hb3, hb4⟩, hcol⟩ := hz
  obtain ⟨g, hg⟩ : ∃ g, Int.gcd (C.1 - B.1) (C.2 - B.2) = g := ⟨_, rfl⟩
  rw [hg]
  rcases Nat.eq_zero_or_pos g with g0 | gpos
  · subst g0
    have h0 := Int.gcd_eq_zero_iff.mp hg
    have hc1 : C.1 = B.1 := by linarith [h0.1]
    have hc2 : C.2 = B.2 := by linarith [h0.2]
    rw [hc1] at hb1 hb2
    rw [hc2] at hb3 hb4
    simp only [min_self, max_self] at hb1 hb2 hb3 hb4
    have e1 : z.1 = B.1 := le_antisymm hb2 hb1
    have e2 : z.2 = B.2 := le_antisymm hb4 hb3
    rw [e1, e2, hc1, hc2]
    simp
  · have gd1 : ((Int.gcd (C.1 - B.1) (C.2 - B.2) : ℕ) : ℤ) ∣ C.1 - B.1 := Int.gcd_dvd_left
    have gd2 : ((Int.gcd (C.1 - B.1) (C.2 - B.2) : ℕ) : ℤ) ∣ C.2 - B.2 := Int.gcd_dvd_right
    rw [hg] at gd1 gd2
    obtain ⟨w1, hw1⟩ := gd1
    obtain ⟨w2, hw2⟩ := gd2
    have hgne : (g : Int) ≠ 0 := by exact_mod_cast gpos.ne'
    have hcop1 : Int.gcd ((C.1 - B.1) / (g : Int)) ((C.2 - B.2) / (g : Int)) = 1 := by
      have := Int.gcd_div_gcd_div_gcd (i := C.1 - B.1) (j := C.2 - B.2) (by rw [hg]; exact gpos)
      rwa [hg] at this
    rw [hw1, hw2, Int.mul_ediv_cancel_left _ hgne, Int.mul_ediv_cancel_left _ hgne] at hcop1
    have hcop : IsCoprime w1 w2 := Int.isCoprime_iff_gcd_eq_one.mpr hcop1
    have hN : 0 < w1 ^ 2 + w2 ^ 2 := by
      by_contra hneg
      push_neg at hneg
      have hw1z : w1 = 0 := by nlinarith [sq_nonneg w1, sq_nonneg w2]
      have hw2z : w2 = 0 := by nlinarith [sq_nonneg w1, sq_nonneg w2]
      rw [hw1z, hw2z] at hcop1
      simp at hcop1
    have hcl : (z.1 - B.1) * w2 = (z.2 - B.2) * w1 := by
      have h' : (g : Int) * ((z.1 - B.1) * w2 - (z.2 - B.2) * w1) = 0 := by
        rw [hw1, hw2] at hcol
        linear_combination hcol
      have := (mul_eq_zero.mp h').resolve_left hgne
      linarith
    obtain ⟨k, hk1, hk2⟩ : ∃ k : Int, z.1 - B.1 = w1 * k ∧ z.2 - B.2 = w2 * k := by
      by_cases hw1z : w1 = 0
      · have hw2sq : w2 ^ 2 = 1 := by
          rw [hw1z, Int.gcd_zero_left] at hcop1
          rcases Int.natAbs_eq w2 with h | h <;> rw [hcop1] at h <;> rw [h] <;> norm_num
        have hz1 : z.1 - B.1 = 0 := by
          have h := hcl
          rw [hw1z, mul_zero] at h
          exact (mul_eq_zero.mp h).resolve_right (by intro h0; rw [h0] at hw2sq; norm_num at hw2sq)
        refine ⟨(z.2 - B.2) * w2, by rw [hw1z, hz1]; ring, ?_⟩
        linear_combination (-(z.2 - B.2)) * hw2sq
      · have hdv : w1 ∣ (z.1 - B.1) * w2 := ⟨z.2 - B.2, by rw [hcl]; ring⟩
        obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_right hdv
        refine ⟨k, hk, ?_⟩
        have h3 : w1 * ((z.2 - B.2) - w2 * k) = 0 := by
          rw [hk] at hcl
          linear_combination (-1 : Int) * hcl
        have := (mul_eq_zero.mp h3).resolve_left hw1z
        linarith
    have hgN : 0 < (g : Int) * (w1 ^ 2 + w2 ^ 2) := mul_pos (by exact_mod_cast gpos) hN
    have s11 : 0 ≤ (w1 * k) * ((g : Int) * w1) := by
      have := (PickPair.btw_prod z.1 B.1 C.1 ⟨hb1, hb2⟩).1
      rwa [hk1, hw1] at this
    have s12 : 0 ≤ (w2 * k) * ((g : Int) * w2) := by
      have := (PickPair.btw_prod z.2 B.2 C.2 ⟨hb3, hb4⟩).1
      rwa [hk2, hw2] at this
    have s21 : 0 ≤ ((g : Int) * w1 - w1 * k) * ((g : Int) * w1) := by
      have := (PickPair.btw_prod z.1 B.1 C.1 ⟨hb1, hb2⟩).2
      have e : C.1 - z.1 = (g : Int) * w1 - w1 * k := by linear_combination hw1 - hk1
      rw [e, hw1] at this
      exact this
    have s22 : 0 ≤ ((g : Int) * w2 - w2 * k) * ((g : Int) * w2) := by
      have := (PickPair.btw_prod z.2 B.2 C.2 ⟨hb3, hb4⟩).2
      have e : C.2 - z.2 = (g : Int) * w2 - w2 * k := by linear_combination hw2 - hk2
      rw [e, hw2] at this
      exact this
    have T1 : 0 ≤ k * ((g : Int) * (w1 ^ 2 + w2 ^ 2)) := by
      have h := add_nonneg s11 s12
      ring_nf at h ⊢; linarith
    have T2 : 0 ≤ ((g : Int) - k) * ((g : Int) * (w1 ^ 2 + w2 ^ 2)) := by
      have h := add_nonneg s21 s22
      ring_nf at h ⊢; linarith
    have hk0 : 0 ≤ k := by
      by_contra h; push_neg at h
      have := mul_neg_of_neg_of_pos h hgN
      linarith
    have hkg : 0 ≤ (g : Int) - k := by
      by_contra h; push_neg at h
      have := mul_neg_of_neg_of_pos h hgN
      linarith
    have G1 : Int.gcd (z.1 - B.1) (z.2 - B.2) = k.natAbs := by
      rw [hk1, hk2, mul_comm w1 k, mul_comm w2 k, Int.gcd_mul_left, hcop1, mul_one]
    have e1 : C.1 - z.1 = ((g : Int) - k) * w1 := by linear_combination hw1 - hk1
    have e2 : C.2 - z.2 = ((g : Int) - k) * w2 := by linear_combination hw2 - hk2
    have G2 : Int.gcd (C.1 - z.1) (C.2 - z.2) = ((g : Int) - k).natAbs := by
      rw [e1, e2, Int.gcd_mul_left, hcop1, mul_one]
    rw [G1, G2]
    have h1 : ((k.natAbs : ℕ) : ℤ) = k := Int.natAbs_of_nonneg hk0
    have h2 : ((((g : Int) - k).natAbs : ℕ) : ℤ) = (g : Int) - k := Int.natAbs_of_nonneg hkg
    have key : ((k.natAbs + ((g : Int) - k).natAbs : ℕ) : ℤ) = ((g : ℕ) : ℤ) := by
      rw [Nat.cast_add, h1, h2]; ring
    exact_mod_cast key

end PickGcd

namespace PickWit

open PickCut PickSegment

theorem mem_segZ_of_scale (P Q z : Int × Int) (D k : Int) (hD : 0 < D) (hk0 : 0 ≤ k) (hk1 : k ≤ D)
    (e1 : D * (z.1 - P.1) = k * (Q.1 - P.1)) (e2 : D * (z.2 - P.2) = k * (Q.2 - P.2)) :
    z ∈ segZ P Q := by
  rw [mem_segZ_iff']
  have bet : ∀ x w : Int, D * x = k * w → min 0 w ≤ x ∧ x ≤ max 0 w := by
    intro x w h
    rcases le_total 0 w with hw | hw
    · rw [min_eq_left hw, max_eq_right hw]
      constructor
      · by_contra hc; push_neg at hc
        nlinarith
      · by_contra hc; push_neg at hc
        nlinarith
    · rw [min_eq_right hw, max_eq_left hw]
      constructor
      · by_contra hc; push_neg at hc
        nlinarith
      · by_contra hc; push_neg at hc
        nlinarith
  have b1 := bet _ _ e1
  have b2 := bet _ _ e2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have := b1.1
    have hm : min P.1 Q.1 = P.1 + min 0 (Q.1 - P.1) := by
      rcases le_total P.1 Q.1 with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]; ring
      · rw [min_eq_right h, min_eq_right (by linarith)]; ring
    have hM : max P.1 Q.1 = P.1 + max 0 (Q.1 - P.1) := by
      rcases le_total P.1 Q.1 with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    rw [hm]; linarith
  · have hM : max P.1 Q.1 = P.1 + max 0 (Q.1 - P.1) := by
      rcases le_total P.1 Q.1 with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    rw [hM]; linarith [b1.2]
  · have hm : min P.2 Q.2 = P.2 + min 0 (Q.2 - P.2) := by
      rcases le_total P.2 Q.2 with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]; ring
      · rw [min_eq_right h, min_eq_right (by linarith)]; ring
    rw [hm]; linarith [b2.1]
  · have hM : max P.2 Q.2 = P.2 + max 0 (Q.2 - P.2) := by
      rcases le_total P.2 Q.2 with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    rw [hM]; linarith [b2.2]
  · have hD' : D * ((z.1 - P.1) * (Q.2 - P.2) - (z.2 - P.2) * (Q.1 - P.1)) = 0 := by
      linear_combination (Q.2 - P.2) * e1 - (Q.1 - P.1) * e2
    have := (mul_eq_zero.mp hD').resolve_left (ne_of_gt hD)
    linarith

theorem segZ_comm (P Q z : Int × Int) : z ∈ segZ P Q ↔ z ∈ segZ Q P := by
  rw [mem_segZ_iff', mem_segZ_iff']
  constructor
  · rintro ⟨⟨a, b, c, d⟩, h⟩
    refine ⟨⟨by rw [min_comm]; exact a, by rw [max_comm]; exact b,
      by rw [min_comm]; exact c, by rw [max_comm]; exact d⟩, ?_⟩
    linear_combination -h
  · rintro ⟨⟨a, b, c, d⟩, h⟩
    refine ⟨⟨by rw [min_comm]; exact a, by rw [max_comm]; exact b,
      by rw [min_comm]; exact c, by rw [max_comm]; exact d⟩, ?_⟩
    linear_combination -h

end PickWit

namespace PickWit2

open PickCut PickSegment PickWit

theorem witness_pos (A B C : Int × Int) (hD : 2 ≤ det2 A B C) : ∃ z : Int × Int,
    (0 < det2 A B C * det2 A B z ∧ 0 < det2 A B C * det2 B C z ∧ 0 < det2 A B C * det2 C A z) ∨
    (det2 B C z = 0 ∧ 0 < det2 A B C * det2 A B z ∧ 0 < det2 A B C * det2 C A z ∧ z ∈ segZ B C) ∨
    (det2 C A z = 0 ∧ 0 < det2 A B C * det2 A B z ∧ 0 < det2 A B C * det2 B C z ∧ z ∈ segZ C A) ∨
    (det2 A B z = 0 ∧ 0 < det2 A B C * det2 B C z ∧ 0 < det2 A B C * det2 C A z ∧ z ∈ segZ A B) := by
  obtain ⟨α, β, z1, z2, hα, hβ, hpos, hsum, hαD, hβD, hz1, hz2⟩ :=
    exists_witness (B.1 - A.1) (B.2 - A.2) (C.1 - A.1) (C.2 - A.2) (det2 A B C)
      (by simp only [det2] <;> ring) hD
  have hDne : det2 A B C ≠ 0 := by omega
  refine ⟨(A.1 + z1, A.2 + z2), ?_⟩
  have hS : det2 A B (A.1 + z1, A.2 + z2) = β := by
    have h : det2 A B C * det2 A B (A.1 + z1, A.2 + z2) = det2 A B C * β := by
      simp only [det2] at hz1 hz2 ⊢
      linear_combination (B.1 - A.1) * hz2 - (B.2 - A.2) * hz1
    exact mul_left_cancel₀ hDne h
  have hU : det2 C A (A.1 + z1, A.2 + z2) = α := by
    have h : det2 A B C * det2 C A (A.1 + z1, A.2 + z2) = det2 A B C * α := by
      simp only [det2] at hz1 hz2 ⊢
      linear_combination (-(C.1 - A.1)) * hz2 + (C.2 - A.2) * hz1
    exact mul_left_cancel₀ hDne h
  have hT : det2 B C (A.1 + z1, A.2 + z2) = det2 A B C - α - β := by
    have := det2_cyc A B C (A.1 + z1, A.2 + z2)
    linarith
  have hD0 : 0 < det2 A B C := by omega
  rw [hS, hU, hT]
  rcases eq_or_lt_of_le hsum with hEq | hlt
  · right; left
    refine ⟨by linarith, mul_pos hD0 (by linarith), mul_pos hD0 (by linarith), ?_⟩
    apply mem_segZ_of_scale B C (A.1 + z1, A.2 + z2) (det2 A B C) β hD0 hβ (by linarith)
    · linear_combination hz1 + (B.1 - A.1) * hEq
    · linear_combination hz2 + (B.2 - A.2) * hEq
  · rcases eq_or_lt_of_le hα with hα0 | hαpos
    · right; right; left
      refine ⟨hα0.symm, mul_pos hD0 (by linarith), mul_pos hD0 (by linarith), ?_⟩
      apply mem_segZ_of_scale C A (A.1 + z1, A.2 + z2) (det2 A B C) (det2 A B C - β) hD0
        (by linarith) (by linarith)
      · linear_combination hz1 - (B.1 - A.1) * hα0
      · linear_combination hz2 - (B.2 - A.2) * hα0
    · rcases eq_or_lt_of_le hβ with hβ0 | hβpos
      · right; right; right
        refine ⟨hβ0.symm, mul_pos hD0 (by linarith), mul_pos hD0 hαpos, ?_⟩
        apply mem_segZ_of_scale A B (A.1 + z1, A.2 + z2) (det2 A B C) α hD0 hα (by linarith)
        · linear_combination hz1 - (C.1 - A.1) * hβ0
        · linear_combination hz2 - (C.2 - A.2) * hβ0
      · left
        exact ⟨mul_pos hD0 hβpos, mul_pos hD0 (by linarith), mul_pos hD0 hαpos⟩

end PickWit2

namespace PickMain

theorem det2_PPR (P R : Int × Int) : det2 P P R = 0 := by simp only [det2]; ring

theorem pos_of_dmul {d a : Int} (hd : 0 < d) (h : 0 < d * a) : 0 < a := by
  by_contra hc
  push_neg at hc
  nlinarith

theorem closed_swap (A B C p : Int × Int) :
    (0 ≤ det2 A C B * det2 A C p ∧ 0 ≤ det2 A C B * det2 C B p ∧ 0 ≤ det2 A C B * det2 B A p) ↔
    (0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧ 0 ≤ det2 A B C * det2 C A p) := by
  have h1 : det2 A C B = -det2 A B C := by simp only [det2]; ring
  have h2 : det2 A C p = -det2 C A p := by simp only [det2]; ring
  have h3 : det2 C B p = -det2 B C p := by simp only [det2]; ring
  have h4 : det2 B A p = -det2 A B p := by simp only [det2]; ring
  rw [h1, h2, h3, h4]
  simp only [neg_mul_neg]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨c, b, a⟩
  · rintro ⟨a, b, c⟩; exact ⟨c, b, a⟩

theorem count_swap (A B C : Int × Int) (Q : Finset (Int × Int)) :
    (Q.filter (fun p => 0 ≤ det2 A C B * det2 A C p ∧ 0 ≤ det2 A C B * det2 C B p ∧
        0 ≤ det2 A C B * det2 B A p)).card
      = (Q.filter (fun p => 0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p)).card :=
  congrArg Finset.card (Finset.filter_congr (fun p _ => closed_swap A B C p))

theorem gsw (a b : Int × Int) :
    Int.gcd (a.1 - b.1) (a.2 - b.2) = Int.gcd (b.1 - a.1) (b.2 - a.2) := by
  rw [show b.1 - a.1 = -(a.1 - b.1) by ring, show b.2 - a.2 = -(a.2 - b.2) by ring]
  simp only [Int.gcd, Int.natAbs_neg]

theorem G_swap (A B C : Int × Int) :
    Int.gcd (C.1 - A.1) (C.2 - A.2) + Int.gcd (B.1 - C.1) (B.2 - C.2) + Int.gcd (A.1 - B.1) (A.2 - B.2)
      = Int.gcd (B.1 - A.1) (B.2 - A.2) + Int.gcd (C.1 - B.1) (C.2 - B.2)
          + Int.gcd (A.1 - C.1) (A.2 - C.2) := by
  rw [gsw C A, gsw B C, gsw A B]; omega

theorem base_unimod (A B C : Int × Int) (hd1 : det2 A B C = 1) (Q : Finset (Int × Int))
    (hQ : ∀ p : Int × Int, (0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p) → p ∈ Q) :
    2 * (Q.filter (fun p => 0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p)).card
      = 1 + (Int.gcd (B.1 - A.1) (B.2 - A.2) + Int.gcd (C.1 - B.1) (C.2 - B.2)
          + Int.gcd (A.1 - C.1) (A.2 - C.2)) + 2 := by
  have hsq : det2 A B C * det2 A B C = 1 := by rw [hd1]; norm_num
  have hAB : A ≠ B := by
    intro h; rw [h, det2_PPR] at hd1; norm_num at hd1
  have hAC : A ≠ C := by
    intro h; rw [h, PickBase.det2_PQP] at hd1; norm_num at hd1
  have hBC : B ≠ C := by
    intro h; rw [h, PickBase.det2_PQQ] at hd1; norm_num at hd1
  have hiff := PickBase.closed_unimodular_iff A B C
  have hset : Q.filter (fun p => 0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p) = {A, B, C} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => (hiff p hsq).mp h.2, fun h => ⟨hQ p ((hiff p hsq).mpr h), (hiff p hsq).mpr h⟩⟩
  have hc3 : ({A, B, C} : Finset (Int × Int)).card = 3 :=
    Finset.card_eq_three.mpr ⟨A, B, C, hAB, hAC, hBC, rfl⟩
  have g1 := PickSegment.side_gcd_one A B C hsq
  have g2 := PickSegment.side_gcd_one B C A (by rw [PickBase.det2_rot1 A B C]; exact hsq)
  have g3 := PickSegment.side_gcd_one C A B (by rw [PickBase.det2_rot2 A B C]; exact hsq)
  rw [hset, hc3, g1, g2, g3]

theorem edge_step (n : ℕ)
    (ih : ∀ m : ℕ, m < n → ∀ A B C : Int × Int, 0 < det2 A B C → (det2 A B C).natAbs = m →
      ∀ Q : Finset (Int × Int), (∀ p : Int × Int, (0 ≤ det2 A B C * det2 A B p ∧
        0 ≤ det2 A B C * det2 B C p ∧ 0 ≤ det2 A B C * det2 C A p) → p ∈ Q) →
      2 * (Q.filter (fun p => 0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p)).card
        = m + (Int.gcd (B.1 - A.1) (B.2 - A.2) + Int.gcd (C.1 - B.1) (C.2 - B.2)
          + Int.gcd (A.1 - C.1) (A.2 - C.2)) + 2)
    (A B C z : Int × Int) (hpos : 0 < det2 A B C) (hn : (det2 A B C).natAbs = n)
    (Q : Finset (Int × Int))
    (hQ : ∀ p : Int × Int, (0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p) → p ∈ Q)
    (hs : 0 < det2 A B C * det2 A B z) (hu : 0 < det2 A B C * det2 C A z)
    (ht0 : det2 B C z = 0) (hzBC : z ∈ PickSegment.segZ B C) :
    2 * (Q.filter (fun p => 0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p)).card
      = n + (Int.gcd (B.1 - A.1) (B.2 - A.2) + Int.gcd (C.1 - B.1) (C.2 - B.2)
          + Int.gcd (A.1 - C.1) (A.2 - C.2)) + 2 := by
  have hs' := pos_of_dmul hpos hs
  have hu' := pos_of_dmul hpos hu
  have e1 := Int.natAbs_of_nonneg hs'.le
  have e3 := Int.natAbs_of_nonneg hu'.le
  have hsum := PickBox.sum_id A B C z
  have hsu : (det2 A B z).natAbs + (det2 C A z).natAbs = n := by omega
  have hQab : ∀ p : Int × Int, (0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧
      0 ≤ det2 A B z * det2 z A p) → p ∈ Q := fun p hp =>
    hQ p (PickEdge.contain_edgeL A B C z p hs hu ht0 hp.1 hp.2.1 hp.2.2)
  have hQca : ∀ p : Int × Int, (0 ≤ det2 C A z * det2 C A p ∧ 0 ≤ det2 C A z * det2 A z p ∧
      0 ≤ det2 C A z * det2 z C p) → p ∈ Q := fun p hp =>
    hQ p (PickEdge.contain_edgeR A B C z p hs hu ht0 hp.2.1 hp.2.2 hp.1)
  have IH1 := ih (det2 A B z).natAbs (by omega) A B z hs' rfl Q hQab
  have IH3 := ih (det2 C A z).natAbs (by omega) C A z hu' rfl Q hQca
  have hcut := PickEdgeCount.edge_cut_count A B C z Q hs hu ht0 hQ
  have hperm : Q.filter (fun p => 0 ≤ det2 C A z * det2 A z p ∧ 0 ≤ det2 C A z * det2 z C p ∧
      0 ≤ det2 C A z * det2 C A p) = Q.filter (fun p => 0 ≤ det2 C A z * det2 C A p ∧
      0 ≤ det2 C A z * det2 A z p ∧ 0 ≤ det2 C A z * det2 z C p) :=
    Finset.filter_congr (fun p _ => by tauto)
  rw [hperm, PickSegment.segZ_card A z] at hcut
  have hg := PickGcd.gcd_add_seg B C z hzBC
  have eA := gsw A z
  omega

theorem pos_count : ∀ n : ℕ, ∀ A B C : Int × Int, 0 < det2 A B C → (det2 A B C).natAbs = n →
    ∀ Q : Finset (Int × Int), (∀ p : Int × Int, (0 ≤ det2 A B C * det2 A B p ∧
      0 ≤ det2 A B C * det2 B C p ∧ 0 ≤ det2 A B C * det2 C A p) → p ∈ Q) →
    2 * (Q.filter (fun p => 0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p)).card
      = n + (Int.gcd (B.1 - A.1) (B.2 - A.2) + Int.gcd (C.1 - B.1) (C.2 - B.2)
          + Int.gcd (A.1 - C.1) (A.2 - C.2)) + 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B C hpos hn Q hQ
  have hcast : ((det2 A B C).natAbs : ℤ) = det2 A B C := Int.natAbs_of_nonneg hpos.le
  rcases (show det2 A B C = 1 ∨ 2 ≤ det2 A B C by omega) with h1 | h2
  · have hn1 : n = 1 := by omega
    subst hn1
    exact base_unimod A B C h1 Q hQ
  · obtain ⟨z, hz⟩ := PickWit2.witness_pos A B C h2
    rcases hz with ⟨hs, ht, hu⟩ | ⟨ht0, hs, hu, hzBC⟩ | ⟨hu0, hs, ht, hzCA⟩ | ⟨hs0, ht, hu, hzAB⟩
    · have hs' := pos_of_dmul hpos hs
      have ht' := pos_of_dmul hpos ht
      have hu' := pos_of_dmul hpos hu
      have e1 := Int.natAbs_of_nonneg hs'.le
      have e2 := Int.natAbs_of_nonneg ht'.le
      have e3 := Int.natAbs_of_nonneg hu'.le
      have hsum := PickBox.sum_id A B C z
      have hsn : (det2 A B z).natAbs + (det2 B C z).natAbs + (det2 C A z).natAbs = n := by omega
      have hQab : ∀ p : Int × Int, (0 ≤ det2 A B z * det2 A B p ∧ 0 ≤ det2 A B z * det2 B z p ∧
          0 ≤ det2 A B z * det2 z A p) → p ∈ Q := fun p hp =>
        hQ p (PickContain.contain_sub A B C z p hs ht hu hp.1 hp.2.1 hp.2.2)
      have hQbc : ∀ p : Int × Int, (0 ≤ det2 B C z * det2 B C p ∧ 0 ≤ det2 B C z * det2 C z p ∧
          0 ≤ det2 B C z * det2 z B p) → p ∈ Q := fun p hp =>
        hQ p (PickContain.contain_BCz A B C z p hs ht hu hp.1 hp.2.1 hp.2.2)
      have hQca : ∀ p : Int × Int, (0 ≤ det2 C A z * det2 C A p ∧ 0 ≤ det2 C A z * det2 A z p ∧
          0 ≤ det2 C A z * det2 z C p) → p ∈ Q := fun p hp =>
        hQ p (PickContain.contain_CAz A B C z p hs ht hu hp.1 hp.2.1 hp.2.2)
      have IH1 := ih (det2 A B z).natAbs (by omega) A B z hs' rfl Q hQab
      have IH2 := ih (det2 B C z).natAbs (by omega) B C z ht' rfl Q hQbc
      have IH3 := ih (det2 C A z).natAbs (by omega) C A z hu' rfl Q hQca
      have hcut := PickCut.interior_cut_count A B C z Q hs ht hu hQ
      rw [PickSegment.segZ_card B z, PickSegment.segZ_card C z, PickSegment.segZ_card A z] at hcut
      have eB := gsw B z
      have eC := gsw C z
      have eA := gsw A z
      omega
    · exact edge_step n ih A B C z hpos hn Q hQ hs hu ht0 hzBC
    · have R := edge_step n ih B C A z
        (by rw [PickBase.det2_rot1 A B C]; exact hpos)
        (by rw [PickBase.det2_rot1 A B C]; exact hn)
        Q
        (fun p hp => hQ p (by rw [PickBase.det2_rot1 A B C] at hp; exact ⟨hp.2.2, hp.1, hp.2.1⟩))
        (by rw [PickBase.det2_rot1 A B C]; exact ht)
        (by rw [PickBase.det2_rot1 A B C]; exact hs)
        hu0 hzCA
      rw [PickBase.det2_rot1 A B C] at R
      have hf : Q.filter (fun p => 0 ≤ det2 A B C * det2 B C p ∧ 0 ≤ det2 A B C * det2 C A p ∧
          0 ≤ det2 A B C * det2 A B p) = Q.filter (fun p => 0 ≤ det2 A B C * det2 A B p ∧
          0 ≤ det2 A B C * det2 B C p ∧ 0 ≤ det2 A B C * det2 C A p) :=
        Finset.filter_congr (fun p _ => by tauto)
      rw [hf] at R
      omega
    · have R := edge_step n ih C A B z
        (by rw [PickBase.det2_rot2 A B C]; exact hpos)
        (by rw [PickBase.det2_rot2 A B C]; exact hn)
        Q
        (fun p hp => hQ p (by rw [PickBase.det2_rot2 A B C] at hp; exact ⟨hp.2.1, hp.2.2, hp.1⟩))
        (by rw [PickBase.det2_rot2 A B C]; exact hu)
        (by rw [PickBase.det2_rot2 A B C]; exact ht)
        hs0 hzAB
      rw [PickBase.det2_rot2 A B C] at R
      have hf : Q.filter (fun p => 0 ≤ det2 A B C * det2 C A p ∧ 0 ≤ det2 A B C * det2 A B p ∧
          0 ≤ det2 A B C * det2 B C p) = Q.filter (fun p => 0 ≤ det2 A B C * det2 A B p ∧
          0 ≤ det2 A B C * det2 B C p ∧ 0 ≤ det2 A B C * det2 C A p) :=
        Finset.filter_congr (fun p _ => by tauto)
      rw [hf] at R
      omega

theorem pick_count (A B C : Int × Int) (hd : det2 A B C ≠ 0) (Q : Finset (Int × Int))
    (hQ : ∀ p : Int × Int, (0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p) → p ∈ Q) :
    2 * (Q.filter (fun p => 0 ≤ det2 A B C * det2 A B p ∧ 0 ≤ det2 A B C * det2 B C p ∧
        0 ≤ det2 A B C * det2 C A p)).card
      = (det2 A B C).natAbs + (Int.gcd (B.1 - A.1) (B.2 - A.2) + Int.gcd (C.1 - B.1) (C.2 - B.2)
          + Int.gcd (A.1 - C.1) (A.2 - C.2)) + 2 := by
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have h1 : det2 A C B = -det2 A B C := by simp only [det2]; ring
    have hpos' : 0 < det2 A C B := by rw [h1]; omega
    have key := pos_count _ A C B hpos' rfl Q (fun p hp => hQ p ((closed_swap A B C p).mp hp))
    rw [count_swap A B C Q, h1, Int.natAbs_neg, G_swap A B C] at key
    exact key
  · exact pos_count _ A B C hpos rfl Q hQ

theorem coord_bound2(A B C p : Int × Int) (m M : Int) (hd : det2 A B C ≠ 0)
    (hA : m ≤ A.2 ∧ A.2 ≤ M) (hB : m ≤ B.2 ∧ B.2 ≤ M) (hC : m ≤ C.2 ∧ C.2 ≤ M)
    (h1 : 0 ≤ det2 A B C * det2 A B p) (h2 : 0 ≤ det2 A B C * det2 B C p)
    (h3 : 0 ≤ det2 A B C * det2 C A p) :
    m ≤ p.2 ∧ p.2 ≤ M := by
  have hpos : 0 < det2 A B C * det2 A B C := mul_self_pos.mpr hd
  have e1 := PickBox.bary_id2 A B C p
  have e2 := PickBox.sum_id A B C p
  have hx : 0 ≤ det2 A B C * det2 B C p := h2
  have hy : 0 ≤ det2 A B C * det2 C A p := h3
  have hw : 0 ≤ det2 A B C * det2 A B p := h1
  have key_lo : det2 A B C * det2 A B C * (p.2 - m) =
      (det2 A B C * det2 B C p) * (A.2 - m) + (det2 A B C * det2 C A p) * (B.2 - m)
        + (det2 A B C * det2 A B p) * (C.2 - m) := by
    linear_combination det2 A B C * e1 + (m * det2 A B C) * e2
  have key_hi : det2 A B C * det2 A B C * (M - p.2) =
      (det2 A B C * det2 B C p) * (M - A.2) + (det2 A B C * det2 C A p) * (M - B.2)
        + (det2 A B C * det2 A B p) * (M - C.2) := by
    linear_combination (-det2 A B C) * e1 + (-(M * det2 A B C)) * e2
  have lo : 0 ≤ det2 A B C * det2 A B C * (p.2 - m) := by
    rw [key_lo]
    have a1 := mul_nonneg hx (show (0:Int) ≤ A.2 - m by linarith [hA.1])
    have a2 := mul_nonneg hy (show (0:Int) ≤ B.2 - m by linarith [hB.1])
    have a3 := mul_nonneg hw (show (0:Int) ≤ C.2 - m by linarith [hC.1])
    linarith
  have hi : 0 ≤ det2 A B C * det2 A B C * (M - p.2) := by
    rw [key_hi]
    have a1 := mul_nonneg hx (show (0:Int) ≤ M - A.2 by linarith [hA.2])
    have a2 := mul_nonneg hy (show (0:Int) ≤ M - B.2 by linarith [hB.2])
    have a3 := mul_nonneg hw (show (0:Int) ≤ M - C.2 by linarith [hC.2])
    linarith
  constructor
  · by_contra h; push_neg at h
    have := mul_neg_of_pos_of_neg hpos (show p.2 - m < 0 by linarith)
    linarith
  · by_contra h; push_neg at h
    have := mul_neg_of_pos_of_neg hpos (show M - p.2 < 0 by linarith)
    linarith

theorem exists_box (A B C : Int × Int) (hd : det2 A B C ≠ 0) :
    ∃ Q : Finset (Int × Int), ∀ p : Int × Int, (0 ≤ det2 A B C * det2 A B p ∧
      0 ≤ det2 A B C * det2 B C p ∧ 0 ≤ det2 A B C * det2 C A p) → p ∈ Q := by
  refine ⟨Finset.Icc (min (min A.1 B.1) C.1) (max (max A.1 B.1) C.1) ×ˢ
    Finset.Icc (min (min A.2 B.2) C.2) (max (max A.2 B.2) C.2), fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hp
  have hx := PickBox.coord_bound A B C p (min (min A.1 B.1) C.1) (max (max A.1 B.1) C.1) hd
    (by omega) (by omega) (by omega) h1 h2 h3
  have hy := coord_bound2 A B C p (min (min A.2 B.2) C.2) (max (max A.2 B.2) C.2) hd
    (by omega) (by omega) (by omega) h1 h2 h3
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨⟨hx.1, hx.2⟩, ⟨hy.1, hy.2⟩⟩

theorem pick_theorem (A B C : Int × Int) (hd : det2 A B C ≠ 0) :
    ∃ Q : Finset (Int × Int), 2 * (Q.filter (fun p => 0 ≤ det2 A B C * det2 A B p ∧
        0 ≤ det2 A B C * det2 B C p ∧ 0 ≤ det2 A B C * det2 C A p)).card
      = (det2 A B C).natAbs + (Int.gcd (B.1 - A.1) (B.2 - A.2) + Int.gcd (C.1 - B.1) (C.2 - B.2)
          + Int.gcd (A.1 - C.1) (A.2 - C.2)) + 2 := by
  obtain ⟨Q, hQ⟩ := exists_box A B C hd
  exact ⟨Q, pick_count A B C hd Q hQ⟩

end PickMain

#print axioms PickMain.pick_theorem
