import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionEquation.OpenIrred
import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedCore

/- SPDX-License-Identifier: Apache-2.0 -/

noncomputable section

namespace Conjectures.CenterManuscripts.ModelProjectionEquation

open MvPolynomial IntermediateField

abbrev AList := List (ℤ × ℕ × ℕ)
abbrev KQ := AlgebraicClosure ℚ
abbrev mpoly := Conjectures.CenterManuscripts.ModelPaddedExistenceCore.poly
abbrev evK := Conjectures.CenterManuscripts.ModelPaddedExistenceCore.ev

def fE (E : Type*) [Field E] (l : AList) : MvPolynomial (Fin 2) E :=
  MvPolynomial.map (Int.castRingHom E) (mpoly l)

lemma fE_map {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂] (a : AList) :
    MvPolynomial.map (algebraMap E₁ E₂) (fE E₁ a) = fE E₂ a := by
  simp only [fE, MvPolynomial.map_map]
  rw [show (algebraMap E₁ E₂).comp (Int.castRingHom E₁) = Int.castRingHom E₂ from
    Subsingleton.elim _ _]

lemma evK_eq_eval_fE (a : AList) (u : KQ × KQ) :
    evK a u = MvPolynomial.eval ![u.1, u.2] (fE KQ a) := by
  change aeval ![u.1, u.2] (mpoly a) = MvPolynomial.eval ![u.1, u.2] (MvPolynomial.map (Int.castRingHom KQ) (mpoly a))
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  congr 1

def pullWith {A : Type*} [CommRing A] (N : ℕ)
    (p d0 d1 d2 : MvPolynomial (Fin 2) A) : MvPolynomial (Fin 2) A :=
  ∑ α ∈ p.support, C (p.coeff α) * d1 ^ (α 0) * d2 ^ (α 1) * d0 ^ (N - (α 0 + α 1))

lemma map_pullWith {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (N : ℕ) (p d0 d1 d2 : MvPolynomial (Fin 2) A) :
    MvPolynomial.map φ (pullWith N p d0 d1 d2) =
      pullWith N (MvPolynomial.map φ p) (MvPolynomial.map φ d0)
        (MvPolynomial.map φ d1) (MvPolynomial.map φ d2) := by
  classical
  unfold pullWith
  rw [map_sum]
  symm
  refine Finset.sum_subset_zero_on_sdiff (MvPolynomial.support_map_subset φ p) ?_ ?_
  · intro α hα
    have hnot : α ∉ (MvPolynomial.map φ p).support := (Finset.mem_sdiff.mp hα).2
    have h0 : φ (p.coeff α) = 0 := by
      rw [← coeff_map]
      exact MvPolynomial.notMem_support_iff.mp hnot
    simp only [map_mul, map_pow, map_C, h0, map_zero, zero_mul]
  · intro α _
    simp only [map_mul, map_pow, map_C, coeff_map]

lemma aeval_pullWith {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    (N : ℕ) (p d0 d1 d2 : MvPolynomial (Fin 2) A) (hp : p.totalDegree ≤ N)
    (u : Fin 2 → E) (hd0 : aeval u d0 ≠ 0) :
    aeval u (pullWith N p d0 d1 d2) =
      (aeval u d0) ^ N * aeval ![aeval u d1 / aeval u d0, aeval u d2 / aeval u d0] p := by
  classical
  unfold pullWith
  conv_rhs => rw [p.as_sum, map_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α 0 + α 1 ≤ N := by
    have h1 := le_totalDegree hα
    have h2 : α.sum (fun _ e => e) = α 0 + α 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  simp only [map_mul, map_pow, aeval_C, aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_pow]
  have hpow : (aeval u d0) ^ N =
      (aeval u d0) ^ (α 0) * (aeval u d0) ^ (α 1) * (aeval u d0) ^ (N - (α 0 + α 1)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]
  field_simp [hd0]

lemma exists_eval_ne_zero_rat {m : ℕ} (p : MvPolynomial (Fin m) ℚ) (hp : p ≠ 0) :
    ∃ w : Fin m → ℚ, MvPolynomial.eval w p ≠ 0 := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have heq : p = C (p.coeff 0) := by
      ext d
      have hd : d = 0 := by ext i; exact Fin.elim0 i
      subst hd
      simp
    intro h0
    apply hp
    rw [heq] at h0 ⊢
    rw [eval_C] at h0
    rw [h0, map_zero]
  | succ m ih =>
    let q : Polynomial (MvPolynomial (Fin m) ℚ) := MvPolynomial.finSuccEquiv ℚ m p
    have hq_ne : q ≠ 0 := by
      intro h0
      exact hp ((MvPolynomial.finSuccEquiv ℚ m).injective (h0.trans (map_zero _).symm))
    have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    obtain ⟨w', hw'⟩ := ih q.leadingCoeff hlc_ne
    let r : Polynomial ℚ := q.map (MvPolynomial.eval w')
    have hr_ne : r ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial ℚ => f.coeff q.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact hw' hc
    have hinf : (Set.univ : Set ℚ).Infinite := Set.infinite_univ
    have hfin : (r.roots.toFinset : Set ℚ).Finite := Finset.finite_toSet _
    obtain ⟨t, _, ht⟩ := (hinf.sdiff hfin).nonempty
    have hrt : r.eval t ≠ 0 := fun h0 =>
      ht (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr_ne).mpr h0)))
    refine ⟨Fin.cons t w', ?_⟩
    have hev : MvPolynomial.eval (Fin.cons t w') p = r.eval t := by
      rw [MvPolynomial.eval_eq_eval_mv_eval']
    rwa [hev]

structure CurveData where
  l : AList
  D : AList
  r : Fin (mpoly l).totalDegree → AList
  hl_absq : Irreducible (fE KQ l)
  hV : {u : KQ × KQ | evK l u = 0 ∧ evK D u ≠ 0}.Nonempty
  h1 : ∃ i : Fin (mpoly l).totalDegree, ∀ u : {u : KQ × KQ | evK l u = 0 ∧ evK D u ≠ 0},
    evK (r i) u.val / evK D u.val = 1
  hx : ∃ i : Fin (mpoly l).totalDegree, ∀ u : {u : KQ × KQ | evK l u = 0 ∧ evK D u ≠ 0},
    evK (r i) u.val / evK D u.val = u.val.1
  hy : ∃ i : Fin (mpoly l).totalDegree, ∀ u : {u : KQ × KQ | evK l u = 0 ∧ evK D u ≠ 0},
    evK (r i) u.val / evK D u.val = u.val.2
  hdim : ∀ k : ℕ, 1 ≤ k →
    Module.finrank KQ (Submodule.span KQ (Set.range (fun j : Fin k → Fin (mpoly l).totalDegree =>
      fun u : {u : KQ × KQ | evK l u = 0 ∧ evK D u ≠ 0} =>
        ∏ i : Fin k, (evK (r (j i)) u.val / evK D u.val)))) = k * (mpoly l).totalDegree

namespace CurveData

variable (cd : CurveData)

abbrev n : ℕ := (mpoly cd.l).totalDegree
abbrev m : ℕ := cd.n + cd.n
abbrev R := MvPolynomial (Fin cd.m) ℚ
abbrev F := FractionRing cd.R
abbrev L := AlgebraicClosure cd.F
abbrev V := {u : KQ × KQ | evK cd.l u = 0 ∧ evK cd.D u ≠ 0}

def sec (i : Fin cd.n) (u : cd.V) : KQ := evK (cd.r i) u.val / evK cd.D u.val

def i0 : Fin cd.n := Classical.choose cd.h1
def ix : Fin cd.n := Classical.choose cd.hx
def iy : Fin cd.n := Classical.choose cd.hy

lemma sec_i0 (u : cd.V) : cd.sec cd.i0 u = 1 := Classical.choose_spec cd.h1 u
lemma sec_ix (u : cd.V) : cd.sec cd.ix u = u.val.1 := Classical.choose_spec cd.hx u
lemma sec_iy (u : cd.V) : cd.sec cd.iy u = u.val.2 := Classical.choose_spec cd.hy u

lemma totalDegree_fE {E : Type*} [Field E] [CharZero E] (a : AList) :
    (fE E a).totalDegree = (mpoly a).totalDegree := by
  have hinj : Function.Injective (Int.castRingHom E) := Int.cast_injective
  simp only [fE, totalDegree, support_map_of_injective (mpoly a) hinj]

lemma n_pos : 1 ≤ cd.n := by
  have hdeg : (fE KQ cd.l).totalDegree = cd.n := totalDegree_fE cd.l
  by_contra h0
  have hdz : (fE KQ cd.l).totalDegree = 0 := by omega
  exact cd.hl_absq.not_isUnit (isUnit_mvPoly_iff_totalDegree_zero.mpr ⟨cd.hl_absq.ne_zero, hdz⟩)

lemma fQ_irred : Irreducible (fE ℚ cd.l) := by
  apply irreducible_of_map_field (E₁ := ℚ) (E₂ := KQ)
  rw [fE_map]
  exact cd.hl_absq

lemma fL_irred : Irreducible (fE cd.L cd.l) := by
  let ι : KQ →ₐ[ℚ] cd.L := IsAlgClosed.lift
  let : Algebra KQ cd.L := ι.toRingHom.toAlgebra
  have hmap : MvPolynomial.map (algebraMap KQ cd.L) (fE KQ cd.l) = fE cd.L cd.l := fE_map cd.l
  rw [← hmap]
  exact irreducible_map_of_isAlgClosed cd.hl_absq

lemma fF_irred : Irreducible (fE cd.F cd.l) := by
  apply irreducible_of_map_field (E₁ := cd.F) (E₂ := cd.L)
  rw [fE_map]
  exact cd.fL_irred

def coordX (E : Type*) [Field E] (hf : Irreducible (fE E cd.l)) : PlaneFunc E (fE E cd.l) :=
  letI := planeCoord_isPrime hf
  algebraMap (PlaneCoord E (fE E cd.l)) (PlaneFunc E (fE E cd.l)) (Ideal.Quotient.mk _ (X 0))

def coordY (E : Type*) [Field E] (hf : Irreducible (fE E cd.l)) : PlaneFunc E (fE E cd.l) :=
  letI := planeCoord_isPrime hf
  algebraMap (PlaneCoord E (fE E cd.l)) (PlaneFunc E (fE E cd.l)) (Ideal.Quotient.mk _ (X 1))

def evalPoly (E : Type*) [Field E] (hf : Irreducible (fE E cd.l)) (p : MvPolynomial (Fin 2) E) :
    PlaneFunc E (fE E cd.l) :=
  letI := planeCoord_isPrime hf
  aeval ![cd.coordX E hf, cd.coordY E hf] p

lemma evalPoly_eq_mk (E : Type*) [Field E] (hf : Irreducible (fE E cd.l))
    (p : MvPolynomial (Fin 2) E) :
    letI := planeCoord_isPrime hf
    cd.evalPoly E hf p =
      algebraMap (PlaneCoord E (fE E cd.l)) (PlaneFunc E (fE E cd.l)) (Ideal.Quotient.mk _ p) := by
  have := planeCoord_isPrime hf
  let j : PlaneCoord E (fE E cd.l) →+* PlaneFunc E (fE E cd.l) := algebraMap _ _
  let π : MvPolynomial (Fin 2) E →+* PlaneCoord E (fE E cd.l) := Ideal.Quotient.mk _
  change aeval ![j (π (X 0)), j (π (X 1))] p = j (π p)
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    rfl
  | add p q hp hq =>
    rw [map_add, hp, hq, π.map_add, j.map_add]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, hp, π.map_mul, j.map_mul]
    fin_cases i <;> rfl

lemma evalPoly_eq_zero_iff (E : Type*) [Field E] (hf : Irreducible (fE E cd.l))
    (p : MvPolynomial (Fin 2) E) :
    cd.evalPoly E hf p = 0 ↔ fE E cd.l ∣ p := by
  have := planeCoord_isPrime hf
  rw [cd.evalPoly_eq_mk]
  constructor
  · intro h0
    have hq0 : Ideal.Quotient.mk (Ideal.span {fE E cd.l}) p = 0 :=
      IsFractionRing.injective (PlaneCoord E (fE E cd.l)) (PlaneFunc E (fE E cd.l))
        (h0.trans (map_zero _).symm)
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
  · intro hd
    have hq0 : Ideal.Quotient.mk (Ideal.span {fE E cd.l}) p = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
    rw [hq0, map_zero]

def evalC (E : Type*) [Field E] (hf : Irreducible (fE E cd.l)) (a : AList) :
    PlaneFunc E (fE E cd.l) :=
  cd.evalPoly E hf (fE E a)

lemma fK_not_dvd_D : ¬ fE KQ cd.l ∣ fE KQ cd.D := by
  obtain ⟨u, hul, huD⟩ := cd.hV
  rintro ⟨q, hq⟩
  apply huD
  rw [evK_eq_eval_fE, hq, map_mul, ← evK_eq_eval_fE, hul, zero_mul]

lemma planeFuncMapEq_evalPoly {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (hf₁ : Irreducible (fE E₁ cd.l)) (hf₂ : Irreducible (fE E₂ cd.l))
    (p : MvPolynomial (Fin 2) E₁) :
    letI := planeCoord_isPrime hf₁
    letI := planeCoord_isPrime hf₂
    planeFuncMapEq hf₁ hf₂ (fE_map cd.l) (cd.evalPoly E₁ hf₁ p) =
      cd.evalPoly E₂ hf₂ (MvPolynomial.map (algebraMap E₁ E₂) p) := by
  have := planeCoord_isPrime hf₁
  have := planeCoord_isPrime hf₂
  rw [cd.evalPoly_eq_mk, cd.evalPoly_eq_mk, planeFuncMapEq_algebraMap, planeCoordMapEq_mk]

lemma evalC_D_ne_zero (E : Type*) [Field E] [Algebra ℚ E] (hf : Irreducible (fE E cd.l)) :
    cd.evalC E hf cd.D ≠ 0 := by
  have hQ : cd.evalC ℚ cd.fQ_irred cd.D ≠ 0 := by
    intro h0
    have hd : fE ℚ cd.l ∣ fE ℚ cd.D := (cd.evalPoly_eq_zero_iff ℚ cd.fQ_irred _).mp h0
    obtain ⟨q, hq⟩ := hd
    apply cd.fK_not_dvd_D
    refine ⟨MvPolynomial.map (algebraMap ℚ KQ) q, ?_⟩
    have h1 := congrArg (MvPolynomial.map (algebraMap ℚ KQ)) hq
    rw [map_mul, fE_map, fE_map] at h1
    exact h1
  have := planeCoord_isPrime cd.fQ_irred
  have := planeCoord_isPrime hf
  intro h0
  apply hQ
  let φ := planeFuncMapEq cd.fQ_irred hf (fE_map cd.l)
  have hmap : φ (cd.evalC ℚ cd.fQ_irred cd.D) = cd.evalC E hf cd.D := by
    simpa [evalC, fE_map] using cd.planeFuncMapEq_evalPoly cd.fQ_irred hf (fE ℚ cd.D)
  exact φ.injective ((hmap.trans h0).trans (map_zero φ).symm)

def sig (E : Type*) [Field E] (hf : Irreducible (fE E cd.l)) (i : Fin cd.n) :
    PlaneFunc E (fE E cd.l) :=
  letI := planeCoord_isPrime hf
  cd.evalC E hf (cd.r i) / cd.evalC E hf cd.D

lemma planeFuncMapEq_sig {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra E₁ E₂]
    (hf₁ : Irreducible (fE E₁ cd.l)) (hf₂ : Irreducible (fE E₂ cd.l)) (i : Fin cd.n) :
    letI := planeCoord_isPrime hf₁
    letI := planeCoord_isPrime hf₂
    planeFuncMapEq hf₁ hf₂ (fE_map cd.l) (cd.sig E₁ hf₁ i) = cd.sig E₂ hf₂ i := by
  have := planeCoord_isPrime hf₁
  have := planeCoord_isPrime hf₂
  unfold sig
  rw [map_div₀]
  congr 1
  · simpa [evalC, fE_map] using cd.planeFuncMapEq_evalPoly hf₁ hf₂ (fE E₁ (cd.r i))
  · simpa [evalC, fE_map] using cd.planeFuncMapEq_evalPoly hf₁ hf₂ (fE E₁ cd.D)

def W (E : Type*) [Field E] (hf : Irreducible (fE E cd.l)) (k : ℕ) :
    letI := planeCoord_isPrime hf
    Submodule E (PlaneFunc E (fE E cd.l)) :=
  letI := planeCoord_isPrime hf
  Submodule.span E (Set.range (fun j : Fin k → Fin cd.n => ∏ t : Fin k, cd.sig E hf (j t)))

lemma same_linear_relations (k : ℕ) (c : (Fin k → Fin cd.n) → KQ) :
    letI := planeCoord_isPrime cd.hl_absq
    (∑ j : Fin k → Fin cd.n, c j • (∏ t : Fin k, cd.sig KQ cd.hl_absq (j t)) = 0) ↔
      (∑ j : Fin k → Fin cd.n, c j • (fun u : cd.V => ∏ t : Fin k, cd.sec (j t) u) = 0) := by
  have := planeCoord_isPrime cd.hl_absq
  let P : MvPolynomial (Fin 2) KQ :=
    ∑ j : Fin k → Fin cd.n, C (c j) * ∏ t : Fin k, fE KQ (cd.r (j t))
  have hD_ne : cd.evalC KQ cd.hl_absq cd.D ≠ 0 := cd.evalC_D_ne_zero KQ cd.hl_absq
  have hlhs : (∑ j : Fin k → Fin cd.n, c j • (∏ t : Fin k, cd.sig KQ cd.hl_absq (j t)) = 0) ↔
      fE KQ cd.l ∣ P := by
    rw [← cd.evalPoly_eq_zero_iff KQ cd.hl_absq P]
    have hmul : cd.evalC KQ cd.hl_absq cd.D ^ k *
        (∑ j : Fin k → Fin cd.n, c j • (∏ t : Fin k, cd.sig KQ cd.hl_absq (j t))) =
        cd.evalPoly KQ cd.hl_absq P := by
      simp only [P, evalPoly, map_sum, map_mul, aeval_C, map_prod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [sig, evalC, evalPoly, Algebra.smul_def, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      have hne : aeval ![cd.coordX KQ cd.hl_absq, cd.coordY KQ cd.hl_absq] (fE KQ cd.D) ^ k ≠ 0 :=
        pow_ne_zero k hD_ne
      field_simp [hne]
    constructor
    · intro h0
      rw [← hmul, h0, mul_zero]
    · intro h0
      rw [← hmul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k hD_ne)
  have hrhs : (∑ j : Fin k → Fin cd.n, c j • (fun u : cd.V => ∏ t : Fin k, cd.sec (j t) u) = 0) ↔
      fE KQ cd.l ∣ P := by
    constructor
    · intro h0
      refine Conjectures.CenterManuscripts.ModelPaddedExistenceCore.dvd_of_vanish_on_open
        cd.hl_absq cd.fK_not_dvd_D ?_
      intro a b hab hDab
      have hu : (a, b) ∈ cd.V :=
        ⟨by rw [evK_eq_eval_fE]; exact hab, by rw [evK_eq_eval_fE]; exact hDab⟩
      have hval := congrFun h0 ⟨(a, b), hu⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
      have hD_u : evK cd.D (a, b) ≠ 0 := hu.2
      have hevP : MvPolynomial.eval ![a, b] P =
          evK cd.D (a, b) ^ k * ∑ j : Fin k → Fin cd.n, c j * ∏ t : Fin k, cd.sec (j t) ⟨(a, b), hu⟩ := by
        simp only [P, map_sum, map_mul, eval_C, map_prod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [sec, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have htr (t : Fin k) : MvPolynomial.eval ![a, b] (fE KQ (cd.r (j t))) = evK (cd.r (j t)) (a, b) :=
          (evK_eq_eval_fE (cd.r (j t)) (a, b)).symm
        simp_rw [htr]
        have hne : evK cd.D (a, b) ^ k ≠ 0 := pow_ne_zero k hD_u
        field_simp [hne]
      rw [hevP, hval, mul_zero]
    · intro hd
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      obtain ⟨q, hq⟩ := hd
      have hevP : MvPolynomial.eval ![u.val.1, u.val.2] P = 0 := by
        rw [hq, map_mul, ← evK_eq_eval_fE, u.2.1, zero_mul]
      have hmul : evK cd.D u.val ^ k * ∑ j : Fin k → Fin cd.n, c j * ∏ t : Fin k, cd.sec (j t) u = 0 := by
        rw [← hevP]
        simp only [P, map_sum, map_mul, eval_C, map_prod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [sec, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have htr (t : Fin k) : MvPolynomial.eval ![u.val.1, u.val.2] (fE KQ (cd.r (j t))) =
            evK (cd.r (j t)) u.val := (evK_eq_eval_fE (cd.r (j t)) u.val).symm
        simp_rw [htr]
        have hne : evK cd.D u.val ^ k ≠ 0 := pow_ne_zero k u.2.2
        field_simp [hne]
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k u.2.2)
  exact hlhs.trans hrhs.symm

lemma finrank_W_K (k : ℕ) (hk : 1 ≤ k) :
    letI := planeCoord_isPrime cd.hl_absq
    Module.finrank KQ (cd.W KQ cd.hl_absq k) = k * cd.n := by
  have := planeCoord_isPrime cd.hl_absq
  let I := Fin k → Fin cd.n
  let f₁ : (I → KQ) →ₗ[KQ] PlaneFunc KQ (fE KQ cd.l) :=
    Fintype.linearCombination KQ (fun j : I => ∏ t : Fin k, cd.sig KQ cd.hl_absq (j t))
  let f₂ : (I → KQ) →ₗ[KQ] (cd.V → KQ) :=
    Fintype.linearCombination KQ (fun j : I => fun u : cd.V => ∏ t : Fin k, cd.sec (j t) u)
  have hker : LinearMap.ker f₁ = LinearMap.ker f₂ := by
    ext c
    simp only [LinearMap.mem_ker, f₁, f₂, Fintype.linearCombination_apply]
    exact cd.same_linear_relations k c
  have h1 := LinearMap.finrank_range_add_finrank_ker f₁
  have h2 := LinearMap.finrank_range_add_finrank_ker f₂
  rw [hker] at h1
  have hr1 : LinearMap.range f₁ = cd.W KQ cd.hl_absq k := by
    exact Fintype.range_linearCombination KQ _
  have hr2 : LinearMap.range f₂ =
      Submodule.span KQ (Set.range (fun j : I => fun u : cd.V => ∏ t : Fin k, cd.sec (j t) u)) :=
    Fintype.range_linearCombination KQ _
  rw [hr1] at h1
  rw [hr2] at h2
  have hdim' : Module.finrank KQ
      (Submodule.span KQ (Set.range (fun j : I => fun u : cd.V => ∏ t : Fin k, cd.sec (j t) u))) =
      k * cd.n := cd.hdim k hk
  rw [hdim'] at h2
  omega

lemma finrank_W (E : Type*) [Field E] [Algebra ℚ E] (hf : Irreducible (fE E cd.l))
    (k : ℕ) (hk : 1 ≤ k) :
    letI := planeCoord_isPrime hf
    Module.finrank E (cd.W E hf k) = k * cd.n := by
  have := planeCoord_isPrime cd.fQ_irred
  have := planeCoord_isPrime cd.hl_absq
  have := planeCoord_isPrime hf
  have hQ : Module.finrank ℚ (cd.W ℚ cd.fQ_irred k) = k * cd.n := by
    have h := finrank_span_map_eq cd.fQ_irred cd.hl_absq (fE_map cd.l)
      (fun j : Fin k → Fin cd.n => ∏ t : Fin k, cd.sig ℚ cd.fQ_irred (j t))
    have hmap (j : Fin k → Fin cd.n) :
        planeFuncMapEq cd.fQ_irred cd.hl_absq (fE_map cd.l) (∏ t : Fin k, cd.sig ℚ cd.fQ_irred (j t)) =
          ∏ t : Fin k, cd.sig KQ cd.hl_absq (j t) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun t _ => cd.planeFuncMapEq_sig cd.fQ_irred cd.hl_absq (j t)
    have hfun : (fun j : Fin k → Fin cd.n =>
        planeFuncMapEq cd.fQ_irred cd.hl_absq (fE_map cd.l) (∏ t : Fin k, cd.sig ℚ cd.fQ_irred (j t))) =
        (fun j : Fin k → Fin cd.n => ∏ t : Fin k, cd.sig KQ cd.hl_absq (j t)) := funext hmap
    rw [hfun] at h
    have hK := cd.finrank_W_K k hk
    change Module.finrank KQ (cd.W KQ cd.hl_absq k) = Module.finrank ℚ (cd.W ℚ cd.fQ_irred k) at h
    omega
  have h := finrank_span_map_eq cd.fQ_irred hf (fE_map cd.l)
    (fun j : Fin k → Fin cd.n => ∏ t : Fin k, cd.sig ℚ cd.fQ_irred (j t))
  have hmap (j : Fin k → Fin cd.n) :
      planeFuncMapEq cd.fQ_irred hf (fE_map cd.l) (∏ t : Fin k, cd.sig ℚ cd.fQ_irred (j t)) =
        ∏ t : Fin k, cd.sig E hf (j t) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun t _ => cd.planeFuncMapEq_sig cd.fQ_irred hf (j t)
  have hfun : (fun j : Fin k → Fin cd.n =>
      planeFuncMapEq cd.fQ_irred hf (fE_map cd.l) (∏ t : Fin k, cd.sig ℚ cd.fQ_irred (j t))) =
      (fun j : Fin k → Fin cd.n => ∏ t : Fin k, cd.sig E hf (j t)) := funext hmap
  rw [hfun] at h
  exact h.trans hQ

lemma sig_i0_K : cd.sig KQ cd.hl_absq cd.i0 = 1 := by
  have := planeCoord_isPrime cd.hl_absq
  have hD := cd.evalC_D_ne_zero KQ cd.hl_absq
  rw [sig, div_eq_one_iff_eq hD, ← sub_eq_zero, evalC, evalC]
  simp only [evalPoly]
  rw [← map_sub]
  change cd.evalPoly KQ cd.hl_absq (fE KQ (cd.r cd.i0) - fE KQ cd.D) = 0
  rw [cd.evalPoly_eq_zero_iff]
  refine Conjectures.CenterManuscripts.ModelPaddedExistenceCore.dvd_of_vanish_on_open
    cd.hl_absq cd.fK_not_dvd_D ?_
  intro a b hab hDab
  have hu : (a, b) ∈ cd.V :=
    ⟨by rw [evK_eq_eval_fE]; exact hab, by rw [evK_eq_eval_fE]; exact hDab⟩
  have h1 := cd.sec_i0 ⟨(a, b), hu⟩
  rw [sec, div_eq_one_iff_eq hu.2] at h1
  rw [map_sub, ← evK_eq_eval_fE (cd.r cd.i0) (a, b), ← evK_eq_eval_fE cd.D (a, b), h1, sub_self]

lemma sig_ix_K : cd.sig KQ cd.hl_absq cd.ix = cd.coordX KQ cd.hl_absq := by
  have := planeCoord_isPrime cd.hl_absq
  have hD := cd.evalC_D_ne_zero KQ cd.hl_absq
  rw [sig, div_eq_iff hD, ← sub_eq_zero]
  have hX : cd.coordX KQ cd.hl_absq = cd.evalPoly KQ cd.hl_absq (X 0) := by simp [evalPoly]
  rw [hX, evalC, evalC]
  simp only [evalPoly]
  rw [← map_mul, ← map_sub]
  change cd.evalPoly KQ cd.hl_absq (fE KQ (cd.r cd.ix) - X 0 * fE KQ cd.D) = 0
  rw [cd.evalPoly_eq_zero_iff]
  refine Conjectures.CenterManuscripts.ModelPaddedExistenceCore.dvd_of_vanish_on_open
    cd.hl_absq cd.fK_not_dvd_D ?_
  intro a b hab hDab
  have hu : (a, b) ∈ cd.V :=
    ⟨by rw [evK_eq_eval_fE]; exact hab, by rw [evK_eq_eval_fE]; exact hDab⟩
  have h1 := cd.sec_ix ⟨(a, b), hu⟩
  rw [sec, div_eq_iff hu.2] at h1
  rw [map_sub, map_mul, eval_X, Matrix.cons_val_zero,
    ← evK_eq_eval_fE (cd.r cd.ix) (a, b), ← evK_eq_eval_fE cd.D (a, b), h1, sub_self]

lemma sig_iy_K : cd.sig KQ cd.hl_absq cd.iy = cd.coordY KQ cd.hl_absq := by
  have := planeCoord_isPrime cd.hl_absq
  have hD := cd.evalC_D_ne_zero KQ cd.hl_absq
  rw [sig, div_eq_iff hD, ← sub_eq_zero]
  have hY : cd.coordY KQ cd.hl_absq = cd.evalPoly KQ cd.hl_absq (X 1) := by simp [evalPoly]
  rw [hY, evalC, evalC]
  simp only [evalPoly]
  rw [← map_mul, ← map_sub]
  change cd.evalPoly KQ cd.hl_absq (fE KQ (cd.r cd.iy) - X 1 * fE KQ cd.D) = 0
  rw [cd.evalPoly_eq_zero_iff]
  refine Conjectures.CenterManuscripts.ModelPaddedExistenceCore.dvd_of_vanish_on_open
    cd.hl_absq cd.fK_not_dvd_D ?_
  intro a b hab hDab
  have hu : (a, b) ∈ cd.V :=
    ⟨by rw [evK_eq_eval_fE]; exact hab, by rw [evK_eq_eval_fE]; exact hDab⟩
  have h1 := cd.sec_iy ⟨(a, b), hu⟩
  rw [sec, div_eq_iff hu.2] at h1
  rw [map_sub, map_mul, eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← evK_eq_eval_fE (cd.r cd.iy) (a, b), ← evK_eq_eval_fE cd.D (a, b), h1, sub_self]

lemma sig_i0 (E : Type*) [Field E] [Algebra ℚ E] (hf : Irreducible (fE E cd.l)) :
    cd.sig E hf cd.i0 = 1 := by
  have := planeCoord_isPrime cd.fQ_irred
  have := planeCoord_isPrime cd.hl_absq
  have := planeCoord_isPrime hf
  have hQ : cd.sig ℚ cd.fQ_irred cd.i0 = 1 := by
    let φ := planeFuncMapEq cd.fQ_irred cd.hl_absq (fE_map cd.l)
    apply φ.injective
    rw [map_one]
    exact (cd.planeFuncMapEq_sig cd.fQ_irred cd.hl_absq cd.i0).trans cd.sig_i0_K
  rw [← cd.planeFuncMapEq_sig cd.fQ_irred hf cd.i0, hQ, map_one]

lemma sig_ix (E : Type*) [Field E] [Algebra ℚ E] (hf : Irreducible (fE E cd.l)) :
    cd.sig E hf cd.ix = cd.coordX E hf := by
  have := planeCoord_isPrime cd.fQ_irred
  have := planeCoord_isPrime cd.hl_absq
  have := planeCoord_isPrime hf
  have hXK : planeFuncMapEq cd.fQ_irred cd.hl_absq (fE_map cd.l) (cd.coordX ℚ cd.fQ_irred) =
      cd.coordX KQ cd.hl_absq := by
    simpa [evalPoly] using cd.planeFuncMapEq_evalPoly cd.fQ_irred cd.hl_absq (X 0)
  have hXE : planeFuncMapEq cd.fQ_irred hf (fE_map cd.l) (cd.coordX ℚ cd.fQ_irred) =
      cd.coordX E hf := by
    simpa [evalPoly] using cd.planeFuncMapEq_evalPoly cd.fQ_irred hf (X 0)
  have hQ : cd.sig ℚ cd.fQ_irred cd.ix = cd.coordX ℚ cd.fQ_irred := by
    let φ := planeFuncMapEq cd.fQ_irred cd.hl_absq (fE_map cd.l)
    apply φ.injective
    exact (cd.planeFuncMapEq_sig cd.fQ_irred cd.hl_absq cd.ix).trans (cd.sig_ix_K.trans hXK.symm)
  rw [← cd.planeFuncMapEq_sig cd.fQ_irred hf cd.ix, hQ]
  exact hXE

lemma sig_iy (E : Type*) [Field E] [Algebra ℚ E] (hf : Irreducible (fE E cd.l)) :
    cd.sig E hf cd.iy = cd.coordY E hf := by
  have := planeCoord_isPrime cd.fQ_irred
  have := planeCoord_isPrime cd.hl_absq
  have := planeCoord_isPrime hf
  have hYK : planeFuncMapEq cd.fQ_irred cd.hl_absq (fE_map cd.l) (cd.coordY ℚ cd.fQ_irred) =
      cd.coordY KQ cd.hl_absq := by
    simpa [evalPoly] using cd.planeFuncMapEq_evalPoly cd.fQ_irred cd.hl_absq (X 1)
  have hYE : planeFuncMapEq cd.fQ_irred hf (fE_map cd.l) (cd.coordY ℚ cd.fQ_irred) =
      cd.coordY E hf := by
    simpa [evalPoly] using cd.planeFuncMapEq_evalPoly cd.fQ_irred hf (X 1)
  have hQ : cd.sig ℚ cd.fQ_irred cd.iy = cd.coordY ℚ cd.fQ_irred := by
    let φ := planeFuncMapEq cd.fQ_irred cd.hl_absq (fE_map cd.l)
    apply φ.injective
    exact (cd.planeFuncMapEq_sig cd.fQ_irred cd.hl_absq cd.iy).trans (cd.sig_iy_K.trans hYK.symm)
  rw [← cd.planeFuncMapEq_sig cd.fQ_irred hf cd.iy, hQ]
  exact hYE

lemma sig_mem_W1 (E : Type*) [Field E] (hf : Irreducible (fE E cd.l)) (i : Fin cd.n) :
    letI := planeCoord_isPrime hf
    cd.sig E hf i ∈ cd.W E hf 1 := by
  have := planeCoord_isPrime hf
  apply Submodule.subset_span
  exact ⟨fun _ => i, by simp⟩

lemma W_mul_mem (E : Type*) [Field E] (hf : Irreducible (fE E cd.l))
    {a b : ℕ} {u v : PlaneFunc E (fE E cd.l)}
    (hu : letI := planeCoord_isPrime hf; u ∈ cd.W E hf a)
    (hv : letI := planeCoord_isPrime hf; v ∈ cd.W E hf b) :
    letI := planeCoord_isPrime hf
    u * v ∈ cd.W E hf (a + b) := by
  have := planeCoord_isPrime hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨j₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j₂, rfl⟩
      apply Submodule.subset_span
      refine ⟨Fin.append j₁ j₂, ?_⟩
      dsimp only
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => by simp [Fin.append_left]
      · refine Finset.prod_congr rfl fun t _ => by simp [Fin.append_right]
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

lemma one_mem_W (E : Type*) [Field E] [Algebra ℚ E] (hf : Irreducible (fE E cd.l))
    (k : ℕ) : letI := planeCoord_isPrime hf; (1 : PlaneFunc E (fE E cd.l)) ∈ cd.W E hf k := by
  have := planeCoord_isPrime hf
  apply Submodule.subset_span
  refine ⟨fun _ => cd.i0, ?_⟩
  simp [cd.sig_i0 E hf]

lemma W_mono (E : Type*) [Field E] [Algebra ℚ E] (hf : Irreducible (fE E cd.l))
    {a b : ℕ} (hab : a ≤ b) :
    letI := planeCoord_isPrime hf
    cd.W E hf a ≤ cd.W E hf b := by
  have := planeCoord_isPrime hf
  intro u hu
  have heq : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  rw [heq, ← mul_one u]
  exact cd.W_mul_mem E hf hu (cd.one_mem_W E hf (b - a))

lemma pow_mem_W (E : Type*) [Field E] [Algebra ℚ E] (hf : Irreducible (fE E cd.l))
    {y : PlaneFunc E (fE E cd.l)} (hy : letI := planeCoord_isPrime hf; y ∈ cd.W E hf 1)
    (j : ℕ) : letI := planeCoord_isPrime hf; y ^ j ∈ cd.W E hf j := by
  have := planeCoord_isPrime hf
  induction j with
  | zero => simpa using cd.one_mem_W E hf 0
  | succ j ih =>
    rw [pow_succ]
    exact cd.W_mul_mem E hf ih hy

lemma evalPoly_mem_W (E : Type*) [Field E] [Algebra ℚ E] (hf : Irreducible (fE E cd.l))
    (p : MvPolynomial (Fin 2) E) :
    letI := planeCoord_isPrime hf
    cd.evalPoly E hf p ∈ cd.W E hf p.totalDegree := by
  have := planeCoord_isPrime hf
  have hsum : cd.evalPoly E hf p =
      ∑ α ∈ p.support, aeval ![cd.coordX E hf, cd.coordY E hf] (monomial α (p.coeff α)) := by
    unfold evalPoly
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [hsum]
  apply Submodule.sum_mem
  intro α hα
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hx1 : cd.coordX E hf ∈ cd.W E hf 1 := by
    rw [← cd.sig_ix E hf]; exact cd.sig_mem_W1 E hf cd.ix
  have hy1 : cd.coordY E hf ∈ cd.W E hf 1 := by
    rw [← cd.sig_iy E hf]; exact cd.sig_mem_W1 E hf cd.iy
  have hprod : cd.coordX E hf ^ (α 0) * cd.coordY E hf ^ (α 1) ∈ cd.W E hf (α 0 + α 1) :=
    cd.W_mul_mem E hf (cd.pow_mem_W E hf hx1 (α 0)) (cd.pow_mem_W E hf hy1 (α 1))
  have hle : α 0 + α 1 ≤ p.totalDegree := by
    have h1 := le_totalDegree hα
    have h2 : α.sum (fun _ e => e) = α 0 + α 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  have hmem : cd.coordX E hf ^ (α 0) * cd.coordY E hf ^ (α 1) ∈ cd.W E hf p.totalDegree :=
    cd.W_mono E hf hle hprod
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ (p.coeff α) hmem

lemma not_linearIndependent_succ_n (E : Type*) [Field E] [Algebra ℚ E]
    (hf : Irreducible (fE E cd.l)) {y : PlaneFunc E (fE E cd.l)}
    (hyW : letI := planeCoord_isPrime hf; y ∈ cd.W E hf 1)
    (hyT : letI := planeCoord_isPrime hf; Transcendental E y)
    (v : Fin (cd.n + 1) → PlaneFunc E (fE E cd.l)) :
    letI := planeCoord_isPrime hf
    ¬ LinearIndependent E⟮y⟯ v := by
  classical
  have := planeCoord_isPrime hf
  intro hli
  have hrep (r : Fin (cd.n + 1)) :
      ∃ a b : MvPolynomial (Fin 2) E, cd.evalPoly E hf b ≠ 0 ∧
        cd.evalPoly E hf b * v r = cd.evalPoly E hf a := by
    obtain ⟨⟨a', b'⟩, hab'⟩ := IsLocalization.surj (nonZeroDivisors (PlaneCoord E (fE E cd.l))) (v r)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
    obtain ⟨b, hb_eq⟩ := Ideal.Quotient.mk_surjective b'.1
    have hb0 : cd.evalPoly E hf b ≠ 0 := by
      rw [cd.evalPoly_eq_mk, hb_eq]
      intro h0
      have hne : b'.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b'.2
      exact hne (IsFractionRing.injective (PlaneCoord E (fE E cd.l)) (PlaneFunc E (fE E cd.l))
        (h0.trans (map_zero _).symm))
    refine ⟨a, b, hb0, ?_⟩
    rw [cd.evalPoly_eq_mk, cd.evalPoly_eq_mk, hb_eq, mul_comm]
    exact hab'
  choose a b hb_ne hba using hrep
  let qPoly : MvPolynomial (Fin 2) E := ∏ r : Fin (cd.n + 1), b r
  let q : PlaneFunc E (fE E cd.l) := cd.evalPoly E hf qPoly
  have hq_ne : q ≠ 0 := by
    simp only [q, qPoly, evalPoly, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun r _ => hb_ne r
  let numPoly (r : Fin (cd.n + 1)) : MvPolynomial (Fin 2) E :=
    (∏ s ∈ Finset.univ.erase r, b s) * a r
  have hqv (r : Fin (cd.n + 1)) : q * v r = cd.evalPoly E hf (numPoly r) := by
    simp only [q, qPoly, numPoly, evalPoly, map_mul, map_prod]
    rw [← Finset.prod_erase_mul Finset.univ (fun s => aeval ![cd.coordX E hf, cd.coordY E hf] (b s))
      (Finset.mem_univ r), mul_assoc]
    congr 1
    exact hba r
  let M : ℕ := max 1 (Finset.univ.sup fun r : Fin (cd.n + 1) => (numPoly r).totalDegree)
  have hqv_mem (r : Fin (cd.n + 1)) : q * v r ∈ cd.W E hf M := by
    rw [hqv r]
    refine cd.W_mono E hf ?_ (cd.evalPoly_mem_W E hf (numPoly r))
    exact le_trans
      (Finset.le_sup (f := fun r : Fin (cd.n + 1) => (numPoly r).totalDegree) (Finset.mem_univ r))
      (le_max_right 1 _)
  let k : ℕ := M * cd.n + 1
  have hk_pos : 1 ≤ k := by omega
  let u : Fin (cd.n + 1) × Fin k → cd.W E hf (M + k) := fun p =>
    ⟨(q * v p.1) * y ^ p.2.1,
      cd.W_mul_mem E hf (hqv_mem p.1) (cd.W_mono E hf (Nat.le_of_lt p.2.2) (cd.pow_mem_W E hf hyW p.2.1))⟩
  have hu_li : LinearIndependent E u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hc' : ∑ x : Fin (cd.n + 1) × Fin k, c x • ((q * v x.1) * y ^ x.2.1) = 0 := by
      have hval := congrArg Subtype.val hc
      simpa [u, Submodule.coe_sum, Submodule.coe_smul] using hval
    rw [Fintype.sum_prod_type] at hc'
    have hfactor : q * ∑ r : Fin (cd.n + 1),
        (∑ j : Fin k, algebraMap E (PlaneFunc E (fE E cd.l)) (c (r, j)) * y ^ j.1) * v r = 0 := by
      rw [← hc', Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]
      ring
    have hsum0 : ∑ r : Fin (cd.n + 1),
        (∑ j : Fin k, algebraMap E (PlaneFunc E (fE E cd.l)) (c (r, j)) * y ^ j.1) * v r = 0 :=
      (mul_eq_zero.mp hfactor).resolve_left hq_ne
    have hmem_Ey (r : Fin (cd.n + 1)) :
        (∑ j : Fin k, algebraMap E (PlaneFunc E (fE E cd.l)) (c (r, j)) * y ^ j.1) ∈ E⟮y⟯ := by
      refine sum_mem fun j _ => mul_mem (IntermediateField.algebraMap_mem E⟮y⟯ (c (r, j)))
        (pow_mem (mem_adjoin_simple_self E y) j.1)
    let coeffEy : Fin (cd.n + 1) → E⟮y⟯ := fun r => ⟨_, hmem_Ey r⟩
    have hsumEy : ∑ r : Fin (cd.n + 1), coeffEy r • v r = 0 := hsum0
    have hcoeff0 : coeffEy p.1 = 0 := (Fintype.linearIndependent_iff.mp hli) coeffEy hsumEy p.1
    have hval0 : ∑ j : Fin k, algebraMap E (PlaneFunc E (fE E cd.l)) (c (p.1, j)) * y ^ j.1 = 0 :=
      congrArg Subtype.val hcoeff0
    let polyP : Polynomial E := ∑ j : Fin k, Polynomial.monomial j.1 (c (p.1, j))
    have haeval0 : Polynomial.aeval y polyP = 0 := by
      simp only [polyP, map_sum, Polynomial.aeval_monomial]
      exact hval0
    have hpoly0 : polyP = 0 := by
      by_contra hne
      exact hyT ⟨polyP, hne, haeval0⟩
    have hcj := congrArg (fun f : Polynomial E => f.coeff p.2.1) hpoly0
    unfold polyP at hcj
    rw [← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_zero] at hcj
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial] at hcj
    rw [Finset.sum_eq_single p.2] at hcj
    · simpa using hcj
    · intro j _ hne
      have hne' : j.1 ≠ p.2.1 := fun h => hne (Fin.ext h)
      exact Finsupp.single_eq_of_ne hne'.symm
    · intro hna
      exact (hna (Finset.mem_univ _)).elim
  have : Module.Finite E (cd.W E hf (M + k)) :=
    Module.Finite.span_of_finite E (Set.finite_range _)
  have hcard_le : Fintype.card (Fin (cd.n + 1) × Fin k) ≤ Module.finrank E (cd.W E hf (M + k)) :=
    hu_li.fintype_card_le_finrank
  rw [cd.finrank_W E hf (M + k) (by omega), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard_le
  have hgt : (M + k) * cd.n < (cd.n + 1) * k := by
    dsimp only [k]
    nlinarith
  omega

theorem finrank_le_n (E : Type*) [Field E] [Algebra ℚ E]
    (hf : Irreducible (fE E cd.l)) {y : PlaneFunc E (fE E cd.l)}
    (hyW : letI := planeCoord_isPrime hf; y ∈ cd.W E hf 1)
    (hyT : letI := planeCoord_isPrime hf; Transcendental E y) :
    letI := planeCoord_isPrime hf
    FiniteDimensional E⟮y⟯ (PlaneFunc E (fE E cd.l)) ∧
      Module.finrank E⟮y⟯ (PlaneFunc E (fE E cd.l)) ≤ cd.n := by
  classical
  have := planeCoord_isPrime hf
  let B := Module.Basis.ofVectorSpace E⟮y⟯ (PlaneFunc E (fE E cd.l))
  let ι := Module.Basis.ofVectorSpaceIndex E⟮y⟯ (PlaneFunc E (fE E cd.l))
  have hfin_ι : Finite ι := by
    by_contra hinf
    have : Infinite ι := not_finite_iff_infinite.mp hinf
    let f : Fin (cd.n + 1) ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
    have hli : LinearIndependent E⟮y⟯ (B ∘ f) := B.linearIndependent.comp f f.injective
    exact cd.not_linearIndependent_succ_n E hf hyW hyT (B ∘ f) hli
  let : Fintype ι := Fintype.ofFinite ι
  have hfd : FiniteDimensional E⟮y⟯ (PlaneFunc E (fE E cd.l)) := Module.Finite.of_basis B
  refine ⟨hfd, ?_⟩
  rw [Module.finrank_eq_card_basis B]
  by_contra hgt
  have hle : Fintype.card (Fin (cd.n + 1)) ≤ Fintype.card ι := by
    rw [Fintype.card_fin]
    change ¬ Fintype.card ι ≤ cd.n at hgt
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  have hli : LinearIndependent E⟮y⟯ (B ∘ f) := B.linearIndependent.comp f f.injective
  exact cd.not_linearIndependent_succ_n E hf hyW hyT (B ∘ f) hli

def Ynum : MvPolynomial (Fin 2) cd.R :=
  ∑ i : Fin cd.n, C (X (Fin.castAdd cd.n i)) * MvPolynomial.map (Int.castRingHom cd.R) (mpoly (cd.r i))

def Znum : MvPolynomial (Fin 2) cd.R :=
  ∑ i : Fin cd.n, C (X (Fin.natAdd cd.n i)) * MvPolynomial.map (Int.castRingHom cd.R) (mpoly (cd.r i))

def DR : MvPolynomial (Fin 2) cd.R :=
  MvPolynomial.map (Int.castRingHom cd.R) (mpoly cd.D)

def fR : MvPolynomial (Fin 2) cd.R :=
  MvPolynomial.map (Int.castRingHom cd.R) (mpoly cd.l)

def genY : PlaneFunc cd.F (fE cd.F cd.l) :=
  letI := planeCoord_isPrime cd.fF_irred
  ∑ i : Fin cd.n, algebraMap cd.F _ (algebraMap cd.R cd.F (X (Fin.castAdd cd.n i))) * cd.sig cd.F cd.fF_irred i

def genZ : PlaneFunc cd.F (fE cd.F cd.l) :=
  letI := planeCoord_isPrime cd.fF_irred
  ∑ i : Fin cd.n, algebraMap cd.F _ (algebraMap cd.R cd.F (X (Fin.natAdd cd.n i))) * cd.sig cd.F cd.fF_irred i

lemma genY_mem_W1 : letI := planeCoord_isPrime cd.fF_irred; cd.genY ∈ cd.W cd.F cd.fF_irred 1 := by
  have := planeCoord_isPrime cd.fF_irred
  apply Submodule.sum_mem
  intro i _
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (cd.sig_mem_W1 cd.F cd.fF_irred i)

lemma genZ_mem_W1 : letI := planeCoord_isPrime cd.fF_irred; cd.genZ ∈ cd.W cd.F cd.fF_irred 1 := by
  have := planeCoord_isPrime cd.fF_irred
  apply Submodule.sum_mem
  intro i _
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (cd.sig_mem_W1 cd.F cd.fF_irred i)

lemma DR_map_F : MvPolynomial.map (algebraMap cd.R cd.F) cd.DR = fE cd.F cd.D := by
  simp only [DR, fE, MvPolynomial.map_map]
  rw [show (algebraMap cd.R cd.F).comp (Int.castRingHom cd.R) = Int.castRingHom cd.F from
    Subsingleton.elim _ _]

lemma fR_map_F : MvPolynomial.map (algebraMap cd.R cd.F) cd.fR = fE cd.F cd.l := by
  simp only [fR, fE, MvPolynomial.map_map]
  rw [show (algebraMap cd.R cd.F).comp (Int.castRingHom cd.R) = Int.castRingHom cd.F from
    Subsingleton.elim _ _]

lemma genY_eq_div :
    letI := planeCoord_isPrime cd.fF_irred
    cd.genY = cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.Ynum) /
      cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR) := by
  have := planeCoord_isPrime cd.fF_irred
  have hY : MvPolynomial.map (algebraMap cd.R cd.F) cd.Ynum =
      ∑ i : Fin cd.n, C (algebraMap cd.R cd.F (X (Fin.castAdd cd.n i))) * fE cd.F (cd.r i) := by
    simp only [Ynum, map_sum, map_mul, map_C, MvPolynomial.map_map, fE]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (algebraMap cd.R cd.F).comp (Int.castRingHom cd.R) = Int.castRingHom cd.F from
      Subsingleton.elim _ _]
  rw [cd.DR_map_F, hY, evalPoly, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_C, sig, evalC, evalC, evalPoly, evalPoly, mul_div_assoc]

lemma genZ_eq_div :
    letI := planeCoord_isPrime cd.fF_irred
    cd.genZ = cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.Znum) /
      cd.evalPoly cd.F cd.fF_irred (MvPolynomial.map (algebraMap cd.R cd.F) cd.DR) := by
  have := planeCoord_isPrime cd.fF_irred
  have hZ : MvPolynomial.map (algebraMap cd.R cd.F) cd.Znum =
      ∑ i : Fin cd.n, C (algebraMap cd.R cd.F (X (Fin.natAdd cd.n i))) * fE cd.F (cd.r i) := by
    simp only [Znum, map_sum, map_mul, map_C, MvPolynomial.map_map, fE]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (algebraMap cd.R cd.F).comp (Int.castRingHom cd.R) = Int.castRingHom cd.F from
      Subsingleton.elim _ _]
  rw [cd.DR_map_F, hZ, evalPoly, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_C, sig, evalC, evalC, evalPoly, evalPoly, mul_div_assoc]

end CurveData

end Conjectures.CenterManuscripts.ModelProjectionEquation
