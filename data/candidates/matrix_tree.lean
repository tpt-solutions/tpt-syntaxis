import Mathlib

open Finset Matrix Classical

namespace CauchyBinet

variable {R : Type*} [CommRing R]

lemma det_expand {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    M.det = ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, M (σ i) i := by
  rw [Matrix.det_apply]
  refine sum_congr rfl (fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]

theorem cauchy_binet_factorial {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) :
    (m.factorial : R) * (A * B).det =
      ∑ f : Fin m → Fin n, (A.submatrix id f).det * (B.submatrix f id).det := by
  have key : ∀ σ τ : Equiv.Perm (Fin m),
      ∑ f : Fin m → Fin n, (∏ i, A (σ i) (f i)) * (∏ i, B (f (τ i)) i) =
        ∏ j, (A * B) (σ j) (τ⁻¹ j) := by
    intro σ τ
    have hB : ∀ f : Fin m → Fin n, ∏ i, B (f (τ i)) i = ∏ j, B (f j) (τ⁻¹ j) := by
      intro f
      have := Equiv.prod_comp τ (fun j => B (f j) (τ⁻¹ j))
      simpa using this
    have hstep : ∀ f : Fin m → Fin n, (∏ i, A (σ i) (f i)) * (∏ i, B (f (τ i)) i) =
        ∏ j, (A (σ j) (f j) * B (f j) (τ⁻¹ j)) := by
      intro f
      rw [hB f, ← Finset.prod_mul_distrib]
    simp only [hstep]
    have hAB : ∀ j, (A * B) (σ j) (τ⁻¹ j) = ∑ x, A (σ j) x * B x (τ⁻¹ j) :=
      fun j => by simp [Matrix.mul_apply]
    rw [show (∏ j, (A * B) (σ j) (τ⁻¹ j)) = ∏ j, ∑ x, A (σ j) x * B x (τ⁻¹ j) from
      prod_congr rfl (fun j _ => hAB j)]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have hdetA : ∀ f : Fin m → Fin n, (A.submatrix id f).det =
      ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A (σ i) (f i) := by
    intro f
    rw [det_expand]
    simp [Matrix.submatrix_apply]
  have hdetB : ∀ f : Fin m → Fin n, (B.submatrix f id).det =
      ∑ τ : Equiv.Perm (Fin m), ((Equiv.Perm.sign τ : ℤ) : R) * ∏ i, B (f (τ i)) i := by
    intro f
    rw [det_expand]
    simp [Matrix.submatrix_apply]
  have hR : ∑ f : Fin m → Fin n, (A.submatrix id f).det * (B.submatrix f id).det =
      ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) *
          ∏ j, (A * B) (σ j) (τ⁻¹ j) := by
    have h1 : ∀ f : Fin m → Fin n, (A.submatrix id f).det * (B.submatrix f id).det =
        ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) *
            ((∏ i, A (σ i) (f i)) * (∏ i, B (f (τ i)) i)) := by
      intro f
      rw [hdetA f, hdetB f, Finset.sum_mul_sum]
      refine sum_congr rfl (fun σ _ => sum_congr rfl (fun τ _ => ?_))
      ring
    simp only [h1]
    rw [Finset.sum_comm]
    refine sum_congr rfl (fun σ _ => ?_)
    rw [Finset.sum_comm]
    refine sum_congr rfl (fun τ _ => ?_)
    rw [← key σ τ, Finset.mul_sum]
  calc (m.factorial : R) * (A * B).det
      = ∑ _τ : Equiv.Perm (Fin m), (A * B).det := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    _ = ∑ _τ : Equiv.Perm (Fin m), ∑ ρ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign ρ : ℤ) : R) * ∏ k, (A * B) (ρ k) k := by
        refine sum_congr rfl (fun τ _ => ?_)
        exact det_expand (A * B)
    _ = ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign (σ * τ) : ℤ) : R) * ∏ k, (A * B) ((σ * τ) k) k := by
        conv_rhs => rw [Finset.sum_comm]
        refine sum_congr rfl (fun τ _ => ?_)
        exact (Equiv.sum_comp (Equiv.mulRight τ)
          (fun ρ : Equiv.Perm (Fin m) => ((Equiv.Perm.sign ρ : ℤ) : R) * ∏ k, (A * B) (ρ k) k)).symm
    _ = ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) *
            ∏ j, (A * B) (σ j) (τ⁻¹ j) := by
        refine sum_congr rfl (fun σ _ => sum_congr rfl (fun τ _ => ?_))
        have hp : ∏ k, (A * B) ((σ * τ) k) k = ∏ j, (A * B) (σ j) (τ⁻¹ j) := by
          calc ∏ k, (A * B) ((σ * τ) k) k
              = ∏ k, (fun j => (A * B) (σ j) (τ⁻¹ j)) (τ k) :=
                prod_congr rfl (fun k _ => by simp [Equiv.Perm.mul_apply])
            _ = ∏ j, (fun j => (A * B) (σ j) (τ⁻¹ j)) j :=
                Equiv.prod_comp τ (fun j => (A * B) (σ j) (τ⁻¹ j))
        rw [hp, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
    _ = ∑ f : Fin m → Fin n, (A.submatrix id f).det * (B.submatrix f id).det := hR.symm

lemma sign_sq {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
  have h : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have := congrArg (Int.cast (R := R)) h
  push_cast at this
  exact this

/-- The summand `det(A_f)·det(B_f)` is invariant under precomposing `f` with a permutation. -/
lemma D_comp_perm {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (f : Fin m → Fin n) (σ : Equiv.Perm (Fin m)) :
    (A.submatrix id (f ∘ σ)).det * (B.submatrix (f ∘ σ) id).det =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  have h1 : A.submatrix id (f ∘ σ) = (A.submatrix id f).submatrix id σ := by
    ext i j
    simp [Matrix.submatrix_apply]
  have h2 : B.submatrix (f ∘ σ) id = (B.submatrix f id).submatrix σ id := by
    ext i j
    simp [Matrix.submatrix_apply]
  rw [h1, h2, det_permute', det_permute]
  have hs := sign_sq (R := R) σ
  calc ((Equiv.Perm.sign σ : ℤ) : R) * (A.submatrix id f).det *
        (((Equiv.Perm.sign σ : ℤ) : R) * (B.submatrix f id).det)
      = (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R)) *
          ((A.submatrix id f).det * (B.submatrix f id).det) := by ring
    _ = (A.submatrix id f).det * (B.submatrix f id).det := by rw [hs, one_mul]

lemma D_noninj {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (f : Fin m → Fin n) (hf : ¬ Function.Injective f) :
    (A.submatrix id f).det * (B.submatrix f id).det = 0 := by
  obtain ⟨i, j, hfij, hij⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    simpa [Function.Injective] using hf
  have hcol : (A.submatrix id f).det = 0 :=
    det_zero_of_column_eq hij (fun k => by simp [hfij])
  rw [hcol, zero_mul]

/-- For each `f`, exactly one column permutation `σ` makes `f ∘ σ` strictly monotone
(when `f` is injective), and none does otherwise. -/
lemma fibre {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (f : Fin m → Fin n) :
    ∑ σ : Equiv.Perm (Fin m), (if StrictMono (f ∘ σ) then
      (A.submatrix id f).det * (B.submatrix f id).det else 0) =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  by_cases hinj : Function.Injective f
  · have hs : StrictMono (f ∘ Tuple.sort f) :=
      Monotone.strictMono_of_injective (Tuple.monotone_sort f)
        (hinj.comp (Equiv.injective _))
    rw [Finset.sum_eq_single (Tuple.sort f)]
    · rw [if_pos hs]
    · intro τ _ hτ
      rw [if_neg]
      intro hτs
      apply hτ
      have hr : Set.range (f ∘ τ) = Set.range (f ∘ Tuple.sort f) := by
        rw [Function.Surjective.range_comp τ.surjective,
          Function.Surjective.range_comp (Tuple.sort f).surjective]
      haveI : WellFoundedLT (Fin m) := Finite.to_wellFoundedLT
      have heq : f ∘ τ = f ∘ Tuple.sort f :=
        (StrictMono.range_inj (f := f ∘ τ) (g := f ∘ Tuple.sort f) hτs hs).1 hr
      exact Equiv.ext (fun i => hinj (congrFun heq i))
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hzero : ∀ σ : Equiv.Perm (Fin m), ¬ StrictMono (f ∘ σ) := by
      intro σ hsm
      apply hinj
      have hfeq : f = (f ∘ σ) ∘ σ.symm := by
        ext i
        simp
      rw [hfeq]
      exact hsm.injective.comp σ.symm.injective
    rw [D_noninj A B f hinj]
    exact sum_eq_zero (fun σ _ => if_neg (hzero σ))

theorem cauchy_binet [IsDomain R] [CharZero R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det = ∑ f ∈ (univ : Finset (Fin m → Fin n)).filter (fun f => StrictMono f),
      (A.submatrix id f).det * (B.submatrix f id).det := by
  set G : (Fin m → Fin n) → R := fun g =>
    if StrictMono g then (A.submatrix id g).det * (B.submatrix g id).det else 0 with hG
  have hsum : ∑ f : Fin m → Fin n, (A.submatrix id f).det * (B.submatrix f id).det =
      ∑ _σ : Equiv.Perm (Fin m), ∑ g : Fin m → Fin n, G g := by
    calc ∑ f : Fin m → Fin n, (A.submatrix id f).det * (B.submatrix f id).det
        = ∑ f : Fin m → Fin n, ∑ σ : Equiv.Perm (Fin m), (if StrictMono (f ∘ σ) then
            (A.submatrix id f).det * (B.submatrix f id).det else 0) :=
          sum_congr rfl (fun f _ => (fibre A B f).symm)
      _ = ∑ σ : Equiv.Perm (Fin m), ∑ f : Fin m → Fin n, (if StrictMono (f ∘ σ) then
            (A.submatrix id f).det * (B.submatrix f id).det else 0) := Finset.sum_comm
      _ = ∑ _σ : Equiv.Perm (Fin m), ∑ g : Fin m → Fin n, G g := by
          refine sum_congr rfl (fun σ _ => ?_)
          have hbij : Function.Bijective (fun f : Fin m → Fin n => f ∘ σ) := by
            constructor
            · intro f g h
              funext i
              have := congrFun h (σ.symm i)
              simpa using this
            · intro g
              exact ⟨g ∘ σ.symm, by ext i; simp⟩
          refine Fintype.sum_bijective (fun f : Fin m → Fin n => f ∘ σ) hbij _ _ (fun f => ?_)
          simp only [hG]
          rw [D_comp_perm A B f σ]
  have hfac := cauchy_binet_factorial A B
  have hsum2 : ∑ _σ : Equiv.Perm (Fin m), ∑ g : Fin m → Fin n, G g =
      (m.factorial : R) * ∑ g ∈ (univ : Finset (Fin m → Fin n)).filter (fun f => StrictMono f),
        (A.submatrix id g).det * (B.submatrix g id).det := by
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Finset.sum_filter]
  have hm : (m.factorial : R) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  apply mul_left_cancel₀ hm
  rw [hfac, hsum, hsum2]

end CauchyBinet

namespace MatrixTree

def inc {m k : ℕ} (a b : Fin k → Fin (m + 1)) (v : Fin (m + 1)) (e : Fin k) : ℚ :=
  (if a e = v then 1 else 0) - (if b e = v then 1 else 0)

def red {m k : ℕ} (a b : Fin k → Fin (m + 1)) : Matrix (Fin m) (Fin k) ℚ :=
  fun i e => inc a b i.succ e

def adjT {m k : ℕ} (a b : Fin k → Fin (m + 1)) (T : Finset (Fin k)) (x y : Fin (m + 1)) : Prop :=
  ∃ e ∈ T, (a e = x ∧ b e = y) ∨ (a e = y ∧ b e = x)

def Conn {m k : ℕ} (a b : Fin k → Fin (m + 1)) (T : Finset (Fin k)) : Prop :=
  ∀ v, Relation.ReflTransGen (adjT a b T) 0 v

noncomputable def skipPred {n : ℕ} (v x : Fin (n + 2)) : Fin (n + 1) :=
  if h : x = v then 0 else Classical.choose (Fin.exists_succAbove_eq h)

lemma skipPred_spec {n : ℕ} (v x : Fin (n + 2)) (hx : x ≠ v) :
    v.succAbove (skipPred v x) = x := by
  unfold skipPred
  rw [dif_neg hx]
  exact Classical.choose_spec (Fin.exists_succAbove_eq hx)

lemma skipPred_succAbove {n : ℕ} (v : Fin (n + 2)) (z : Fin (n + 1)) :
    skipPred v (v.succAbove z) = z := by
  apply Fin.succAbove_right_injective (p := v)
  rw [skipPred_spec v _ (Fin.succAbove_ne v z)]

lemma skipPred_inj {n : ℕ} (v x y : Fin (n + 2)) (hx : x ≠ v) (hy : y ≠ v)
    (h : skipPred v x = skipPred v y) : x = y := by
  rw [← skipPred_spec v x hx, ← skipPred_spec v y hy, h]

lemma skipPred_zero {n : ℕ} (v : Fin (n + 2)) (hv : v ≠ 0) : skipPred v 0 = 0 := by
  obtain ⟨w, rfl⟩ := Fin.exists_succ_eq.mpr hv
  have h : w.succ.succAbove 0 = 0 := Fin.succ_succAbove_zero w
  have := skipPred_succAbove w.succ 0
  rw [h] at this
  exact this

lemma red_submatrix {m k : ℕ} (a b : Fin k → Fin (m + 1)) (f : Fin m → Fin k) :
    (red a b).submatrix id f = red (fun j => a (f j)) (fun j => b (f j)) := by
  ext i j
  rfl

lemma conn_image {m k : ℕ} (a b : Fin k → Fin (m + 1)) (f : Fin m → Fin k) :
    Conn a b (univ.image f) ↔ Conn (fun j => a (f j)) (fun j => b (f j)) univ := by
  have key : adjT a b (univ.image f) = adjT (fun j => a (f j)) (fun j => b (f j)) univ := by
    funext x y
    apply propext
    constructor
    · rintro ⟨e, he, h⟩
      obtain ⟨j, -, rfl⟩ := mem_image.mp he
      exact ⟨j, mem_univ _, h⟩
    · rintro ⟨j, -, h⟩
      exact ⟨f j, mem_image_of_mem f (mem_univ _), h⟩
  unfold Conn
  rw [key]

lemma det_zero_of_not_conn {m k : ℕ} (a b : Fin k → Fin (m + 1)) (f : Fin m → Fin k)
    (hT : ¬ Conn a b (univ.image f)) :
    ((red a b).submatrix id f).det = 0 := by
  rw [← exists_vecMul_eq_zero_iff]
  set T := univ.image f
  have hmemT : ∀ j, f j ∈ T := fun j => mem_image_of_mem f (mem_univ j)
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin (m + 1) → ℚ,
      ∀ x, Z x = if Relation.ReflTransGen (adjT a b T) 0 x then 0 else 1 := ⟨_, fun x => rfl⟩
  have hZ0 : Z 0 = 0 := by rw [hZ, if_pos Relation.ReflTransGen.refl]
  have hpair : ∀ e ∈ T, Z (a e) = Z (b e) := by
    intro e he
    have h1 : Relation.ReflTransGen (adjT a b T) 0 (a e) ↔
        Relation.ReflTransGen (adjT a b T) 0 (b e) := by
      constructor
      · intro h
        exact h.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      · intro h
        exact h.tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
    rw [hZ, hZ]
    by_cases h : Relation.ReflTransGen (adjT a b T) 0 (a e)
    · rw [if_pos h, if_pos (h1.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (h1.mpr h'))]
  have hsum : ∀ e ∈ T, ∑ x : Fin (m + 1), Z x * inc a b x e = 0 := by
    intro e he
    have hsplit : ∀ x, Z x * inc a b x e =
        Z x * (if a e = x then 1 else 0) - Z x * (if b e = x then 1 else 0) := fun x => by
      unfold inc; ring
    simp only [hsplit, sum_sub_distrib]
    simp [mul_ite, sum_ite_eq, hpair e he]
  have hne : ∃ i : Fin m, ¬ Relation.ReflTransGen (adjT a b T) 0 i.succ := by
    unfold Conn at hT
    push_neg at hT
    obtain ⟨v, hv⟩ := hT
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hv Relation.ReflTransGen.refl
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hv0
    exact ⟨i, hv⟩
  obtain ⟨i0, hi0⟩ := hne
  refine ⟨fun i => Z i.succ, ?_, ?_⟩
  · intro h
    have h1 : Z i0.succ = 0 := congrFun h i0
    rw [hZ, if_neg hi0] at h1
    norm_num at h1
  · funext j
    have hlap := Fin.sum_univ_succ (fun x : Fin (m + 1) => Z x * inc a b x (f j))
    simp only [hZ0, zero_mul, zero_add] at hlap
    simp only [Matrix.vecMul, dotProduct, submatrix_apply, red, Pi.zero_apply, id_eq]
    rw [← hlap]
    exact hsum (f j) (hmemT j)

lemma exists_leaf {n : ℕ} (a b : Fin (n + 1) → Fin (n + 2)) (hloop : ∀ e, a e ≠ b e)
    (hconn : ∀ x, Relation.ReflTransGen (adjT a b univ) 0 x) :
    ∃ i0 e0 : Fin (n + 1), ∀ e, (a e = i0.succ ∨ b e = i0.succ) ↔ e = e0 := by
  have hpos : ∀ v : Fin (n + 2), 0 < (univ.filter (fun e => a e = v ∨ b e = v)).card := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · have hw : (1 : Fin (n + 2)) ≠ 0 := by simp
      rcases Relation.ReflTransGen.cases_head (hconn 1) with h | ⟨c, hc, -⟩
      · exact absurd h.symm hw
      · obtain ⟨e, -, h⟩ := hc
        refine card_pos.mpr ⟨e, ?_⟩
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · rcases Relation.ReflTransGen.cases_tail (hconn v) with h | ⟨c, -, hc⟩
      · exact absurd h hv
      · obtain ⟨e, -, h⟩ := hc
        refine card_pos.mpr ⟨e, ?_⟩
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hsum : ∑ v : Fin (n + 2), (univ.filter (fun e => a e = v ∨ b e = v)).card
      = 2 * (n + 1) := by
    have h2 : ∀ e : Fin (n + 1),
        ∑ v : Fin (n + 2), (if a e = v ∨ b e = v then 1 else 0) = 2 := by
      intro e
      have hs : univ.filter (fun v : Fin (n + 2) => a e = v ∨ b e = v) = {a e, b e} := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
      have hc := card_filter (fun v : Fin (n + 2) => a e = v ∨ b e = v) univ
      rw [hs, card_pair (hloop e)] at hc
      exact hc.symm
    calc ∑ v : Fin (n + 2), (univ.filter (fun e => a e = v ∨ b e = v)).card
        = ∑ v : Fin (n + 2), ∑ e : Fin (n + 1), (if a e = v ∨ b e = v then 1 else 0) := by
          refine sum_congr rfl (fun v _ => ?_)
          rw [card_filter]
      _ = ∑ e : Fin (n + 1), ∑ v : Fin (n + 2), (if a e = v ∨ b e = v then 1 else 0) :=
          sum_comm
      _ = ∑ _e : Fin (n + 1), (2 : ℕ) := sum_congr rfl (fun e _ => h2 e)
      _ = 2 * (n + 1) := by simp [mul_comm]
  have hex : ∃ i0 : Fin (n + 1),
      (univ.filter (fun e => a e = i0.succ ∨ b e = i0.succ)).card = 1 := by
    by_contra hcon
    push_neg at hcon
    have h2 : ∀ i : Fin (n + 1),
        2 ≤ (univ.filter (fun e => a e = i.succ ∨ b e = i.succ)).card := fun i => by
      have h3 := hpos i.succ
      have h4 := hcon i
      omega
    have h1 : ∑ v : Fin (n + 2), (univ.filter (fun e => a e = v ∨ b e = v)).card = (univ.filter (fun e => a e = 0 ∨ b e = 0)).card + ∑ i : Fin (n + 1), (univ.filter (fun e => a e = i.succ ∨ b e = i.succ)).card := Fin.sum_univ_succ _
    have h3 : ∑ _i : Fin (n + 1), 2 ≤
        ∑ i : Fin (n + 1), (univ.filter (fun e => a e = i.succ ∨ b e = i.succ)).card :=
      sum_le_sum (fun i _ => h2 i)
    have h0 := hpos 0
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3

    omega
  obtain ⟨i0, hi0⟩ := hex
  obtain ⟨e0, he0⟩ := card_eq_one.mp hi0
  refine ⟨i0, e0, fun e => ?_⟩
  have hm : e ∈ univ.filter (fun e => a e = i0.succ ∨ b e = i0.succ) ↔
      e ∈ ({e0} : Finset (Fin (n + 1))) := by
    rw [he0]
  simpa using hm

lemma conn_leaf {n : ℕ} (a b : Fin (n + 1) → Fin (n + 2)) (i0 e0 : Fin (n + 1))
    (hS : ∀ e, (a e = i0.succ ∨ b e = i0.succ) ↔ e = e0)
    (hconn : ∀ x, Relation.ReflTransGen (adjT a b univ) 0 x) :
    ∀ y, Relation.ReflTransGen (adjT (fun c => skipPred i0.succ (a (e0.succAbove c)))
      (fun c => skipPred i0.succ (b (e0.succAbove c))) univ) 0 y := by
  obtain ⟨z, hz⟩ : ∃ z : Fin (n + 2), z = if a e0 = i0.succ then b e0 else a e0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin (n + 2) → Fin (n + 2),
      ∀ x, G x = if x = i0.succ then z else x := ⟨_, fun x => rfl⟩
  have hE0 : a e0 = i0.succ ∨ b e0 = i0.succ := (hS e0).mpr rfl
  have hgE : ∀ x, (a e0 = x ∨ b e0 = x) → G x = z := by
    intro x hx
    rw [hG]
    by_cases hxv : x = i0.succ
    · rw [if_pos hxv]
    · rw [if_neg hxv]
      by_cases ha : a e0 = i0.succ
      · have hb : x = b e0 := by
          rcases hx with h | h
          · exact absurd (h.symm.trans ha) hxv
          · exact h.symm
        rw [hz, if_pos ha, hb]
      · have hb' : b e0 = i0.succ := hE0.resolve_left ha
        have hx' : x = a e0 := by
          rcases hx with h | h
          · exact h.symm
          · exact absurd (h.symm.trans hb') hxv
        rw [hz, if_neg ha, hx']
  have walk : ∀ x, Relation.ReflTransGen (adjT a b univ) 0 x →
      Relation.ReflTransGen (adjT (fun c => skipPred i0.succ (a (e0.succAbove c)))
        (fun c => skipPred i0.succ (b (e0.succAbove c))) univ) 0 (skipPred i0.succ (G x)) := by
    intro x hx
    induction hx with
    | refl =>
      rw [hG, if_neg (Fin.succ_ne_zero i0).symm, skipPred_zero _ (Fin.succ_ne_zero i0)]
    | @tail p x _hp hstep ih =>
      obtain ⟨e, -, hcase⟩ := hstep
      by_cases he : e = e0
      · rw [he] at hcase
        have hGxp : G x = G p := by
          rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hgE x (Or.inr h2), hgE p (Or.inl h1)]
          · rw [hgE x (Or.inl h1), hgE p (Or.inr h2)]
        rw [hGxp]
        exact ih
      · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq he
        have hna : ∀ c, a (e0.succAbove c) ≠ i0.succ ∧ b (e0.succAbove c) ≠ i0.succ :=
          fun c => ⟨fun h => Fin.succAbove_ne e0 c ((hS _).mp (Or.inl h)),
            fun h => Fin.succAbove_ne e0 c ((hS _).mp (Or.inr h))⟩
        have hpx : p ≠ i0.succ ∧ x ≠ i0.succ := by
          rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨fun h => (hna c).1 (h1.trans h), fun h => (hna c).2 (h2.trans h)⟩
          · exact ⟨fun h => (hna c).2 (h2.trans h), fun h => (hna c).1 (h1.trans h)⟩
        obtain ⟨hpv, hxv⟩ := hpx
        have hGp : G p = p := by rw [hG, if_neg hpv]
        have hGx : G x = x := by rw [hG, if_neg hxv]
        have hadj : adjT (fun c => skipPred i0.succ (a (e0.succAbove c)))
            (fun c => skipPred i0.succ (b (e0.succAbove c))) univ
            (skipPred i0.succ (G p)) (skipPred i0.succ (G x)) := by
          rw [hGp, hGx]
          refine ⟨c, mem_univ _, ?_⟩
          rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            exact ⟨by simp only [h1], by simp only [h2]⟩
          · right
            exact ⟨by simp only [h1], by simp only [h2]⟩
        exact ih.tail hadj
  intro y
  have h := walk (i0.succ.succAbove y) (hconn _)
  rwa [hG, if_neg (Fin.succAbove_ne _ _), skipPred_succAbove] at h

theorem det_sq_eq_one : ∀ (n : ℕ) (a b : Fin n → Fin (n + 1)), (∀ e, a e ≠ b e) →
    (∀ x, Relation.ReflTransGen (adjT a b univ) 0 x) → (red a b).det * (red a b).det = 1 := by
  intro n
  induction n with
  | zero =>
    intro a b _ _
    simp [Matrix.det_isEmpty]
  | succ n ih =>
    intro a b hloop hconn
    obtain ⟨i0, e0, hS⟩ := exists_leaf a b hloop hconn
    have hzero : ∀ j, j ≠ e0 → red a b i0 j = 0 := by
      intro j hj
      have h1 : a j ≠ i0.succ := fun h => hj ((hS j).mp (Or.inl h))
      have h2 : b j ≠ i0.succ := fun h => hj ((hS j).mp (Or.inr h))
      simp [red, inc, h1, h2]
    have hLap := det_succ_row (red a b) i0
    rw [Finset.sum_eq_single e0] at hLap
    · have hna : ∀ c, a (e0.succAbove c) ≠ i0.succ ∧ b (e0.succAbove c) ≠ i0.succ :=
        fun c => ⟨fun h => Fin.succAbove_ne e0 c ((hS _).mp (Or.inl h)),
          fun h => Fin.succAbove_ne e0 c ((hS _).mp (Or.inr h))⟩
      obtain ⟨s, hss, hdet⟩ : ∃ s : ℚ, s * s = 1 ∧ (red a b).det =
          s * red a b i0 e0 * ((red a b).submatrix i0.succAbove e0.succAbove).det :=
        ⟨_, by rw [← mul_pow]; norm_num, hLap⟩
      have hinc : red a b i0 e0 * red a b i0 e0 = 1 := by
        have hl := hloop e0
        rcases (hS e0).mpr rfl with h | h
        · have h' : b e0 ≠ i0.succ := fun hb => hl (h.trans hb.symm)
          simp [red, inc, h, h']
        · have h' : a e0 ≠ i0.succ := fun ha => hl (ha.trans h.symm)
          simp [red, inc, h, h']
      have hloop' : ∀ c, skipPred i0.succ (a (e0.succAbove c)) ≠
          skipPred i0.succ (b (e0.succAbove c)) := by
        intro c h
        exact hloop _ (skipPred_inj _ _ _ (hna c).1 (hna c).2 h)
      have hmin : (red a b).submatrix i0.succAbove e0.succAbove =
          red (fun c => skipPred i0.succ (a (e0.succAbove c)))
            (fun c => skipPred i0.succ (b (e0.succAbove c))) := by
        ext r c
        simp only [submatrix_apply, red, inc]
        have key : ∀ x, x ≠ i0.succ →
            (skipPred i0.succ x = r.succ ↔ x = (i0.succAbove r).succ) := by
          intro x hx
          constructor
          · intro h
            have hs := skipPred_spec _ x hx
            rw [h, Fin.succ_succAbove_succ] at hs
            exact hs.symm
          · intro h
            rw [h, ← Fin.succ_succAbove_succ, skipPred_succAbove]
        simp only [key _ (hna c).1, key _ (hna c).2]
      have hD : ((red a b).submatrix i0.succAbove e0.succAbove).det *
          ((red a b).submatrix i0.succAbove e0.succAbove).det = 1 := by
        rw [hmin]
        exact ih _ _ hloop' (conn_leaf a b i0 e0 hS hconn)
      set D := ((red a b).submatrix i0.succAbove e0.succAbove).det
      calc (red a b).det * (red a b).det
          = (s * s) * (red a b i0 e0 * red a b i0 e0) * (D * D) := by rw [hdet]; ring
        _ = 1 := by rw [hss, hinc, hD]; ring
    · intro j _ hj
      rw [hzero j hj]
      simp
    · intro h
      exact absurd (mem_univ _) h

lemma summand {m k : ℕ} (a b : Fin k → Fin (m + 1)) (hloop : ∀ e, a e ≠ b e)
    (f : Fin m → Fin k) :
    ((red a b).submatrix id f).det * ((red a b).submatrix id f).det =
      if Conn a b (univ.image f) then 1 else 0 := by
  split_ifs with hc
  · rw [red_submatrix]
    exact det_sq_eq_one m _ _ (fun j => hloop (f j)) ((conn_image a b f).mp hc)
  · rw [det_zero_of_not_conn a b f hc, zero_mul]

lemma strictMono_eq_of_image {m k : ℕ} {f g : Fin m → Fin k} (hf : StrictMono f)
    (hg : StrictMono g) (h : univ.image f = univ.image g) : f = g := by
  haveI : WellFoundedLT (Fin m) := Finite.to_wellFoundedLT
  have hr : Set.range f = Set.range g := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx : f x ∈ univ.image g := by
        rw [← h]
        exact mem_image_of_mem f (mem_univ x)
      obtain ⟨x', -, hx'⟩ := mem_image.mp hx
      exact ⟨x', hx'⟩
    · rintro ⟨x, rfl⟩
      have hx : g x ∈ univ.image f := by
        rw [h]
        exact mem_image_of_mem g (mem_univ x)
      obtain ⟨x', -, hx'⟩ := mem_image.mp hx
      exact ⟨x', hx'⟩
  exact (StrictMono.range_inj hf hg).1 hr

lemma card_eq {m k : ℕ} (a b : Fin k → Fin (m + 1)) :
    ((univ.filter (fun f : Fin m → Fin k => StrictMono f)).filter
        (fun f => Conn a b (univ.image f))).card =
      (univ.powerset.filter (fun T : Finset (Fin k) => T.card = m ∧ Conn a b T)).card := by
  apply Finset.card_nbij (fun f : Fin m → Fin k => univ.image f)
  · intro f hf
    obtain ⟨hf1, hf2⟩ := mem_filter.mp hf
    have hsm : StrictMono f := (mem_filter.mp hf1).2
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_, hf2⟩
    rw [card_image_of_injective _ hsm.injective, card_univ, Fintype.card_fin]
  · intro f hf g hg hfg
    have hsf : StrictMono f := (mem_filter.mp (mem_filter.mp (mem_coe.mp hf)).1).2
    have hsg : StrictMono g := (mem_filter.mp (mem_filter.mp (mem_coe.mp hg)).1).2
    exact strictMono_eq_of_image hsf hsg hfg
  · intro T hT
    obtain ⟨-, hTc, hTconn⟩ := mem_filter.mp hT
    have himg : univ.image (T.orderEmbOfFin hTc) = T := by
      ext x
      simp only [mem_image, mem_univ, true_and]

      have hm : x ∈ Set.range ⇑(T.orderEmbOfFin hTc) ↔ x ∈ T := by
        rw [range_orderEmbOfFin]; exact Finset.mem_coe
      exact hm
    refine ⟨⇑(T.orderEmbOfFin hTc), ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (T.orderEmbOfFin hTc).strictMono⟩, ?_⟩
      rw [himg]
      exact hTconn
    · exact himg

theorem matrix_tree {m k : ℕ} (a b : Fin k → Fin (m + 1)) (hloop : ∀ e, a e ≠ b e) :
    ((univ.powerset.filter (fun T : Finset (Fin k) => T.card = m ∧ Conn a b T)).card : ℚ) =
      (red a b * (red a b)ᵀ).det := by
  rw [CauchyBinet.cauchy_binet]
  have hT : ∀ f : Fin m → Fin k,
      ((red a b)ᵀ.submatrix f id).det = ((red a b).submatrix id f).det := by
    intro f
    rw [← det_transpose ((red a b).submatrix id f)]
    congr 1
  have hsum : ∑ f ∈ (univ.filter fun f : Fin m → Fin k => StrictMono f),
      ((red a b).submatrix id f).det * ((red a b)ᵀ.submatrix f id).det =
      ∑ f ∈ (univ.filter fun f : Fin m → Fin k => StrictMono f),
        (if Conn a b (univ.image f) then (1 : ℚ) else 0) := by
    refine sum_congr rfl (fun f _ => ?_)
    rw [hT f, summand a b hloop f]
  rw [hsum, sum_boole, card_eq a b]

end MatrixTree
