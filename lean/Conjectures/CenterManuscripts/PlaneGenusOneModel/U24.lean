import Mathlib
import Conjectures.CenterManuscripts.PlaneHighDecision.ModelMap
import Conjectures.CenterManuscripts.PlaneHighDecision.Cover
import Conjectures.CenterManuscripts.PlaneGenusZeroOpen
import Conjectures.CenterManuscripts.EliminationQuotient
import Conjectures.CenterManuscripts.EliminationIntegralWitness
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U00
import Conjectures.CenterManuscripts.MordellWeilIndex

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent_Base.
-/
noncomputable section

namespace Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open Conjectures.CenterManuscripts.PlaneHighAux
open scoped Polynomial.Bivariate nonZeroDivisors

abbrev Code := List (ℤ × ℕ × ℕ)
abbrev K := AlgebraicClosure ℚ

def poly (l : Code) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

def Z (l : Code) : Set (ℚ × ℚ) :=
  {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (poly l) = 0}

def q (l : Code) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) (poly l)

def absq (l : Code) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom K) (poly l))

def high (l : Code) : Prop :=
  absq l ∧
  ∀ E : WeierstrassCurve K, ∀ [_h : E.IsElliptic],
    ∀ x y : E.toAffine.FunctionField,
      MvPolynomial.aeval ![x, y] (poly l) = 0 →
        IsAlgebraic K x ∧ IsAlgebraic K y

def par (l : Code) : Prop :=
  ∃ x y : RatFunc K, MvPolynomial.aeval ![x, y] (poly l) = 0 ∧
    ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)

def one (l : Code) : Prop := absq l ∧ ¬ high l ∧ ¬ par l

def bad (l : Code) (u : ℚ × ℚ) : Prop :=
  u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (poly l)) = 0

abbrev shortCurve {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

section ShortCurveBasics

variable {F : Type*} [Field F]

lemma shortCurve_delta (a b : F) :
    (shortCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma isElliptic_shortCurve_iff [CharZero F] (a b : F) :
    (shortCurve a b).IsElliptic ↔ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  constructor
  · intro h hz
    have hΔ : (shortCurve a b).Δ = 0 := by rw [shortCurve_delta, hz, mul_zero]
    exact (shortCurve a b).isUnit_Δ.ne_zero hΔ
  · intro h
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    rw [shortCurve_delta]
    exact mul_ne_zero (by norm_num) h

lemma shortCurve_equation_iff (a b x y : F) :
    (shortCurve a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  simp only [WeierstrassCurve.Affine.equation_iff, zero_mul, add_zero]

lemma shortCurve_nonsingular_iff [CharZero F] {a b : F} [(shortCurve a b).IsElliptic] (x y : F) :
    (shortCurve a b).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 + a * x + b :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular (W := (shortCurve a b).toAffine)).symm.trans
    (shortCurve_equation_iff a b x y)

lemma shortCurve_grad_ne_zero [CharZero F] {a b : F} [(shortCurve a b).IsElliptic]
    {x y : F} (h : (shortCurve a b).toAffine.Nonsingular x y) :
    2 * y ≠ 0 ∨ 3 * x ^ 2 + a ≠ 0 := by
  have hns := h.2
  simp only [WeierstrassCurve.Affine.polynomialX, WeierstrassCurve.Affine.polynomialY,
    evalEval, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    zero_mul, mul_zero, add_zero] at hns
  rcases hns with hx | hy
  · right
    intro h0
    apply hx
    linear_combination -h0
  · left
    exact hy

lemma shortCurve_negY (a b x y : F) :
    (shortCurve a b).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY]

lemma shortCurve_addX (a b x₁ x₂ m : F) :
    (shortCurve a b).toAffine.addX x₁ x₂ m = m ^ 2 - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX]

lemma shortCurve_addY (a b x₁ x₂ y₁ m : F) :
    (shortCurve a b).toAffine.addY x₁ x₂ y₁ m =
      -(m * ((m ^ 2 - x₁ - x₂) - x₁) + y₁) := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    shortCurve_negY, shortCurve_addX]

lemma shortCurve_slope_of_X_ne [DecidableEq F] (a b : F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ ≠ x₂) :
    (shortCurve a b).toAffine.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]

lemma shortCurve_slope_of_Y_ne [DecidableEq F] (a b : F) {x₁ x₂ y₁ y₂ : F}
    (hx : x₁ = x₂) (hy : y₁ ≠ -y₂) :
    (shortCurve a b).toAffine.slope x₁ x₂ y₁ y₂ = (3 * x₁ ^ 2 + a) / (2 * y₁) := by
  have hy' : y₁ ≠ (shortCurve a b).toAffine.negY x₂ y₂ := by rwa [shortCurve_negY]
  rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hy', shortCurve_negY]
  ring

lemma shortCurve_V_sq (a b : F) :
    V (shortCurve a b).toAffine ^ 2 =
      U (shortCurve a b).toAffine ^ 3 +
        algebraMap F (shortCurve a b).toAffine.FunctionField a * U (shortCurve a b).toAffine +
        algebraMap F (shortCurve a b).toAffine.FunctionField b := by
  have h := pair_rel (shortCurve a b).toAffine
  simp only [map_add, map_mul, map_pow, map_zero, aeval_X, aeval_C,
    zero_mul, add_zero, sub_zero] at h
  exact h

lemma shortCurve_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) :
    (shortCurve a b).map f = shortCurve (f a) (f b) := by
  simp [WeierstrassCurve.map]

lemma shortCurve_baseChange_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (a b : R) :
    (shortCurve a b).baseChange S = shortCurve (algebraMap R S a) (algebraMap R S b) :=
  shortCurve_map (algebraMap R S) a b

lemma shortCurve_poly_bezout (a b : F) :
    (-C (27 : F) * X ^ 3 - C (27 * a) * X + C (27 * b)) * (X ^ 3 + C a * X + C b) +
      (C (3 : F) * X ^ 2 + C (4 * a)) * (C (3 : F) * X ^ 2 + C a) ^ 2 =
        C (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

lemma shortCurve_cubic_squarefree [CharZero F] {a b : F} [(shortCurve a b).IsElliptic]
    {d : F[X]} (hd : d ^ 2 ∣ X ^ 3 + C a * X + C b) : IsUnit d := by
  obtain ⟨r, hr⟩ := hd
  have hderiv : d ∣ C (3 : F) * X ^ 2 + C a := by
    have h1 := congrArg Polynomial.derivative hr
    have h2 : Polynomial.derivative (X ^ 3 + C a * X + C b) = C (3 : F) * X ^ 2 + C a := by
      simp [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_C]
    rw [h2, derivative_mul, derivative_pow] at h1
    refine ⟨C (2 : F) * derivative d * r + d * derivative r, ?_⟩
    rw [h1]
    have hpow : d ^ (2 - 1) = d := by simp
    have h2c : C ((2 : ℕ) : F) = C (2 : F) := by norm_num
    rw [hpow, h2c]
    ring
  have h1 : d ∣ X ^ 3 + C a * X + C b := dvd_trans (dvd_pow_self d (by decide)) ⟨r, hr⟩
  have h2 : d ∣ (C (3 : F) * X ^ 2 + C a) ^ 2 := dvd_trans hderiv (dvd_pow_self _ (by decide))
  have h3 : d ∣ C (4 * a ^ 3 + 27 * b ^ 2) := by
    rw [← shortCurve_poly_bezout a b]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  have hne : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := (isElliptic_shortCurve_iff a b).mp inferInstance
  exact isUnit_of_dvd_unit h3 ((isUnit_iff_ne_zero.mpr hne).map C)

def shortCurveCoordHom {E₁ E₂ : Affine F} (x y : E₂.FunctionField)
    (he : E₁.polynomial.eval₂ (aeval (R := F) x).toRingHom y = 0) :
    E₁.CoordinateRing →ₐ[F] E₂.FunctionField :=
  AdjoinRoot.liftAlgHom E₁.polynomial (aeval x) y he

lemma shortCurveCoordHom_injective {E₁ E₂ : Affine F} (x y : E₂.FunctionField)
    (hx : Transcendental F x)
    (he : E₁.polynomial.eval₂ (aeval (R := F) x).toRingHom y = 0) :
    Function.Injective (shortCurveCoordHom (E₁ := E₁) (E₂ := E₂) x y he) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  by_contra hn
  obtain ⟨d, hd, r, hr⟩ := clear_denom E₁ b hn
  have hpoly : shortCurveCoordHom (E₁ := E₁) (E₂ := E₂) x y he
      (algebraMap F[X] E₁.CoordinateRing d) = aeval x d :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  exact hx ⟨d, hd, by rw [← hpoly, hr, map_mul, hb, zero_mul]⟩

def shortCurveHom {E₁ E₂ : Affine F} (x y : E₂.FunctionField) (hx : Transcendental F x)
    (he : E₁.polynomial.eval₂ (aeval (R := F) x).toRingHom y = 0) :
    E₁.FunctionField →ₐ[F] E₂.FunctionField :=
  IsFractionRing.liftAlgHom (shortCurveCoordHom_injective x y hx he)

lemma shortCurveHom_U {E₁ E₂ : Affine F} (x y : E₂.FunctionField) (hx : Transcendental F x)
    (he : E₁.polynomial.eval₂ (aeval (R := F) x).toRingHom y = 0) :
    shortCurveHom (E₁ := E₁) (E₂ := E₂) x y hx he (U E₁) = x := by
  have h := IsFractionRing.lift_algebraMap (K := E₁.FunctionField)
    (g := (shortCurveCoordHom (E₁ := E₁) (E₂ := E₂) x y he).toRingHom)
    (shortCurveCoordHom_injective x y hx he) (algebraMap F[X] E₁.CoordinateRing X)
  exact h.trans ((AdjoinRoot.liftAlgHom_of E₁.polynomial (aeval x) y he X).trans (aeval_X _))

lemma shortCurveHom_V {E₁ E₂ : Affine F} (x y : E₂.FunctionField) (hx : Transcendental F x)
    (he : E₁.polynomial.eval₂ (aeval (R := F) x).toRingHom y = 0) :
    shortCurveHom (E₁ := E₁) (E₂ := E₂) x y hx he (V E₁) = y := by
  have h := IsFractionRing.lift_algebraMap (K := E₁.FunctionField)
    (g := (shortCurveCoordHom (E₁ := E₁) (E₂ := E₂) x y he).toRingHom)
    (shortCurveCoordHom_injective x y hx he) (AdjoinRoot.root E₁.polynomial)
  exact h.trans (AdjoinRoot.liftAlgHom_root E₁.polynomial (aeval x) y he)

lemma shortCurve_eval₂_eq_zero {M : Type*} [CommRing M] [Algebra F M] (a b : F) {x y : M}
    (h : y ^ 2 = x ^ 3 + algebraMap F M a * x + algebraMap F M b) :
    (shortCurve a b).toAffine.polynomial.eval₂ (aeval (R := F) x).toRingHom y = 0 := by
  simp only [Affine.polynomial, eval₂_sub, eval₂_add, eval₂_pow, eval₂_mul,
    eval₂_C, eval₂_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, map_mul,
    map_pow, aeval_X, aeval_C, map_zero, zero_mul, add_zero, sub_eq_zero]
  exact h

lemma ellFunc_algHom_ext {E : Affine F} {M : Type*} [Field M] [Algebra F M]
    (f g : E.FunctionField →ₐ[F] M) (hU : f (U E) = g (U E)) (hV : f (V E) = g (V E)) :
    f = g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext E.CoordinateRing⁰
  apply RingHom.ext
  intro x
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq x
  change f (algebraMap E.CoordinateRing E.FunctionField _) =
    g (algebraMap E.CoordinateRing E.FunctionField _)
  rw [eval_pair, map_add, map_mul, map_add, map_mul,
    ← aeval_algHom_apply f, ← aeval_algHom_apply f,
    ← aeval_algHom_apply g, ← aeval_algHom_apply g, hU, hV]

def negAut (a b : F) :
    (shortCurve a b).toAffine.FunctionField ≃ₐ[F] (shortCurve a b).toAffine.FunctionField := by
  let E := (shortCurve a b).toAffine
  have he := shortCurve_eval₂_eq_zero a b (x := U E) (y := -V E) (by
    rw [neg_sq]; exact shortCurve_V_sq a b)
  let f := shortCurveHom (E₁ := E) (E₂ := E) (U E) (-V E) (trU E) he
  have hcomp : f.comp f = AlgHom.id F E.FunctionField := by
    apply ellFunc_algHom_ext
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, f, shortCurveHom_U]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, f, shortCurveHom_V, map_neg, neg_neg]
  exact AlgEquiv.ofAlgHom f f hcomp hcomp

lemma negAut_U (a b : F) : negAut a b (U (shortCurve a b).toAffine) = U (shortCurve a b).toAffine :=
  shortCurveHom_U (E₁ := (shortCurve a b).toAffine) (E₂ := (shortCurve a b).toAffine)
    (U (shortCurve a b).toAffine) (-V (shortCurve a b).toAffine) (trU _) _

lemma negAut_V (a b : F) : negAut a b (V (shortCurve a b).toAffine) = -V (shortCurve a b).toAffine :=
  shortCurveHom_V (E₁ := (shortCurve a b).toAffine) (E₂ := (shortCurve a b).toAffine)
    (U (shortCurve a b).toAffine) (-V (shortCurve a b).toAffine) (trU _) _

lemma negAut_aeval (a b : F) (p : F[X]) :
    negAut a b (aeval (U (shortCurve a b).toAffine) p) = aeval (U (shortCurve a b).toAffine) p := by
  rw [← aeval_algHom_apply, negAut_U]

lemma integral_in_chart_of_div [CharZero F] {a b : F} {p d : F[X]} (hd : d ≠ 0)
    (hi : IsIntegral (chart F (U (shortCurve a b).toAffine))
      (aeval (U (shortCurve a b).toAffine) p / aeval (U (shortCurve a b).toAffine) d)) :
    d ∣ p := by
  let E := (shortCurve a b).toAffine
  let e : F[X] ≃+* chart F (U E) := chartEquiv (U E) (trU E)
  have hmap : ∀ r : F[X], (e r : E.FunctionField) = aeval (U E) r := fun _ => rfl
  let j : F[X] →+* E.FunctionField := (aeval (R := F) (U E)).toRingHom
  have hj : Function.Injective j := transcendental_iff_injective.mp (trU E)
  let R := RatFunc F
  let k : R →+* E.FunctionField := IsFractionRing.lift hj
  have hk : Function.Injective k := k.injective
  have hcomp : (algebraMap (chart F (U E)) E.FunctionField).comp e.toRingHom =
      k.comp (algebraMap F[X] R) := by
    apply RingHom.ext
    intro r
    change (e r : E.FunctionField) = k (algebraMap F[X] R r)
    rw [hmap, IsFractionRing.lift_algebraMap]
    rfl
  have hi2 : IsIntegral F[X] (algebraMap F[X] R p / algebraMap F[X] R d) := by
    have hval : k (algebraMap F[X] R p / algebraMap F[X] R d) =
        aeval (U E) p / aeval (U E) d := by
      rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    obtain ⟨f, hf, hfe⟩ := hi
    refine ⟨f.map e.symm.toRingHom, hf.map _, ?_⟩
    apply hk
    rw [map_zero, Polynomial.hom_eval₂, hval]
    have hcomp2 : (k.comp (algebraMap F[X] R)).comp e.symm.toRingHom =
        algebraMap (chart F (U E)) E.FunctionField := by
      rw [← hcomp, RingHom.comp_assoc]
      ext x
      simp
    rw [Polynomial.eval₂_map, hcomp2]
    exact hfe
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi2
  have hd0 : algebraMap F[X] R d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] R)).mpr hd
  have hmul : algebraMap F[X] R (r * d) = algebraMap F[X] R p := by
    rw [map_mul, hr, div_mul_cancel₀ _ hd0]
  exact ⟨r, (IsFractionRing.injective F[X] R hmul).symm.trans (mul_comm r d)⟩

theorem regular_iff_coord [CharZero F] {a b : F} [(shortCurve a b).IsElliptic]
    (z : (shortCurve a b).toAffine.FunctionField) :
    regular F (U (shortCurve a b).toAffine) z ↔
      ∃ p q : F[X], z = aeval (U (shortCurve a b).toAffine) p +
        aeval (U (shortCurve a b).toAffine) q * V (shortCurve a b).toAffine := by
  classical
  let E := (shortCurve a b).toAffine
  constructor
  · intro hz
    have hiz : IsIntegral (chart F (U E)) z := (regular_iff F (U E) z).mp hz
    obtain ⟨p, q, d, hd, rfl⟩ := represent E z
    have hdn : aeval (U E) d ≠ 0 := fun h => trU E ⟨d, hd, h⟩
    have hconj : regular F (U E) (negAut a b ((aeval (U E) p + aeval (U E) q * V E) / aeval (U E) d)) := by
      have h := regular_map (negAut a b).toAlgHom hz
      change regular F (negAut a b (U E)) (negAut a b _) at h
      rwa [negAut_U] at h
    have hiz' : IsIntegral (chart F (U E))
        ((aeval (U E) p - aeval (U E) q * V E) / aeval (U E) d) := by
      have h := (regular_iff F (U E) _).mp hconj
      rw [map_div₀, map_add, map_mul, negAut_aeval, negAut_aeval, negAut_aeval, negAut_V,
        mul_neg, ← sub_eq_add_neg] at h
      exact h
    have hsum : IsIntegral (chart F (U E)) (aeval (U E) (2 * p) / aeval (U E) d) := by
      have h := hiz.add hiz'
      convert h using 1
      rw [map_mul, map_ofNat]
      field_simp [hdn]
      ring
    obtain ⟨p₀, hp₀⟩ := integral_in_chart_of_div hd hsum
    have hp_div : d ∣ p := by
      refine ⟨C (2 : F)⁻¹ * p₀, ?_⟩
      have h2 : (2 : F[X]) = C (2 : F) := (map_ofNat C 2).symm
      have h3 : C (2 : F)⁻¹ * (2 * p) = p := by
        rw [h2, ← mul_assoc, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1, one_mul]
      rw [← h3, hp₀]
      ring
    obtain ⟨p₁, rfl⟩ := hp_div
    have hrem : IsIntegral (chart F (U E)) ((aeval (U E) q * V E) / aeval (U E) d) := by
      have hp1_int : IsIntegral (chart F (U E)) (aeval (U E) p₁) :=
        isIntegral_algebraMap (x := (⟨_, chart_eval (U E) p₁⟩ : chart F (U E)))
      have hsub := hiz.sub hp1_int
      convert hsub using 1
      rw [map_mul]
      field_simp [hdn]
      ring
    have hsq : IsIntegral (chart F (U E))
        (aeval (U E) (q ^ 2 * (X ^ 3 + C a * X + C b)) / aeval (U E) (d ^ 2)) := by
      have h := hrem.mul hrem
      convert h using 1
      simp only [map_mul, map_pow, map_add, aeval_X, aeval_C]
      have hv := shortCurve_V_sq a b
      rw [div_mul_div_comm, mul_mul_mul_comm, ← sq, ← sq, ← sq, hv]
    obtain ⟨w, hw⟩ := integral_in_chart_of_div (pow_ne_zero 2 hd) hsq
    set g := EuclideanDomain.gcd q d with hg_def
    have hg0 : g ≠ 0 := fun h => hd (by
      have hgd : g ∣ d := EuclideanDomain.gcd_dvd_right q d
      rw [h, zero_dvd_iff] at hgd
      exact hgd)
    obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_left q d
    obtain ⟨d₁, hd₁⟩ := EuclideanDomain.gcd_dvd_right q d
    have hcop : IsCoprime q₁ d₁ := by
      let a0 := EuclideanDomain.gcdA q d
      let b0 := EuclideanDomain.gcdB q d
      have h1 : g = q * a0 + d * b0 := EuclideanDomain.gcd_eq_gcd_ab q d
      have h1' : g = g * q₁ * a0 + g * d₁ * b0 := by
        calc
          g = q * a0 + d * b0 := h1
          _ = (g * q₁) * a0 + (g * d₁) * b0 := by rw [← hq₁, ← hd₁]
      have h2 : g * (q₁ * a0 + d₁ * b0) = g * 1 := by linear_combination h1'.symm
      have h3 := mul_left_cancel₀ hg0 h2
      exact ⟨a0, b0, by linear_combination h3⟩
    have hdvd1 : d₁ ^ 2 ∣ q₁ ^ 2 * (X ^ 3 + C a * X + C b) := by
      refine ⟨w, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 hg0)
      calc
        g ^ 2 * (q₁ ^ 2 * (X ^ 3 + C a * X + C b))
            = (g * q₁) ^ 2 * (X ^ 3 + C a * X + C b) := by ring
        _ = q ^ 2 * (X ^ 3 + C a * X + C b) := by rw [← hq₁]
        _ = d ^ 2 * w := hw
        _ = (g * d₁) ^ 2 * w := by rw [← hd₁]
        _ = g ^ 2 * (d₁ ^ 2 * w) := by ring
    have hdvd2 : d₁ ^ 2 ∣ X ^ 3 + C a * X + C b :=
      (hcop.symm.pow_left.pow_right).dvd_of_dvd_mul_left hdvd1
    have hu : IsUnit d₁ := shortCurve_cubic_squarefree hdvd2
    obtain ⟨u, hu'⟩ := hu
    refine ⟨p₁, q₁ * (u⁻¹ : F[X]ˣ), ?_⟩
    have hgn : aeval (U E) g ≠ 0 := fun h => trU E ⟨g, hg0, h⟩
    have hun : aeval (U E) (u : F[X]) ≠ 0 := fun h => trU E ⟨u, u.ne_zero, h⟩
    have huinv : aeval (U E) ((u⁻¹ : F[X]ˣ) : F[X]) * aeval (U E) (u : F[X]) = 1 := by
      rw [← map_mul]
      change aeval (U E) ((u⁻¹ * u : F[X]ˣ) : F[X]) = 1
      rw [inv_mul_cancel, Units.val_one, map_one]
    have hq_val : aeval (U E) q = aeval (U E) g * aeval (U E) q₁ := by
      conv_lhs => rw [hq₁, map_mul]
    have hd_val : aeval (U E) d = aeval (U E) g * aeval (U E) (u : F[X]) := by
      conv_lhs => rw [hd₁, ← hu', map_mul]
    rw [map_mul, hq_val, hd_val, map_mul]
    field_simp [hgn, hun]
    linear_combination aeval (U E) q₁ * V E * huinv.symm
  · rintro ⟨p, q, rfl⟩
    intro W hK hu
    have hv : V E ∈ W := by
      apply SimplePole.square_mem W
      rw [shortCurve_V_sq]
      exact W.add_mem _ _ (W.add_mem _ _ (W.toSubring.pow_mem hu 3)
        (W.mul_mem _ _ (hK a) hu)) (hK b)
    exact W.add_mem _ _ (regular_eval (U E) p W hK hu)
      (W.mul_mem _ _ (regular_eval (U E) q W hK hu) hv)

theorem coordRing_range_iff_regular [CharZero F] {a b : F} [(shortCurve a b).IsElliptic]
    (z : (shortCurve a b).toAffine.FunctionField) :
    z ∈ (algebraMap (shortCurve a b).toAffine.CoordinateRing
      (shortCurve a b).toAffine.FunctionField).range ↔
        regular F (U (shortCurve a b).toAffine) z := by
  let E := (shortCurve a b).toAffine
  rw [regular_iff_coord]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq x
    exact ⟨p, q, eval_pair E p q⟩
  · rintro ⟨p, q, rfl⟩
    exact ⟨p • (1 : E.CoordinateRing) + q • CoordinateRing.mk E Y, eval_pair E p q⟩

theorem coordRing_isDedekindDomain [CharZero F] {a b : F} [(shortCurve a b).IsElliptic] :
    IsDedekindDomain (shortCurve a b).toAffine.CoordinateRing := by
  let E := (shortCurve a b).toAffine
  rw [isDedekindDomain_iff E.CoordinateRing E.FunctionField]
  have hfin : Module.Finite F[X] E.CoordinateRing :=
    Module.Finite.of_basis (CoordinateRing.basis E)
  have hint : Algebra.IsIntegral F[X] E.CoordinateRing := Algebra.IsIntegral.of_finite F[X] _
  have hnoeth : IsNoetherianRing E.CoordinateRing :=
    isNoetherianRing_of_surjective F[X][Y] E.CoordinateRing (CoordinateRing.mk E)
      Ideal.Quotient.mk_surjective
  have hdim : Ring.DimensionLEOne E.CoordinateRing :=
    Ring.DimensionLEOne.of_isIntegral F[X] E.CoordinateRing
  refine ⟨inferInstance, hnoeth, hdim, ?_⟩
  intro x hx
  have hpx : IsIntegral F[X] x := isIntegral_trans (R := F[X]) (A := E.CoordinateRing) x hx
  have hchart : IsIntegral (chart F (U E)) x := by
    let e : F[X] ≃+* chart F (U E) := chartEquiv (U E) (trU E)
    have hcomp : (algebraMap (chart F (U E)) E.FunctionField).comp e.toRingHom =
        algebraMap F[X] E.FunctionField := by
      apply RingHom.ext
      intro p
      change aeval (U E) p = algebraMap E.CoordinateRing E.FunctionField (algebraMap F[X] E.CoordinateRing p)
      rw [evalU]
      rfl
    obtain ⟨P, hPm, hPx⟩ := hpx
    refine ⟨P.map e.toRingHom, hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact hPx
  exact (coordRing_range_iff_regular x).mpr ((regular_iff F (U E) x).mpr hchart)

lemma overInfinity_eq {M : Type*} [Field M] [Algebra F M] (C : CubicData F M)
    {W₁ W₂ : ValuationSubring M} (h₁ : C.overInfinity W₁) (h₂ : C.overInfinity W₂) :
    W₁ = W₂ := by
  ext z
  obtain ⟨p, q, d, hd, rfl⟩ := C.repr z
  rw [C.mem_criterion W₁ h₁ p q d hd, C.mem_criterion W₂ h₂ p q d hd]

lemma exists_overInfinity [CharZero F] (a b : F) :
    ∃ W : ValuationSubring (shortCurve a b).toAffine.FunctionField,
      (cubicModel (shortCurve a b).toAffine).overInfinity W := by
  let E := (shortCurve a b).toAffine
  have hnt : ¬ regular F (0 : E.FunctionField) (U E) := by
    intro hr
    have hi : IsIntegral (Algebra.adjoin F ({(0 : E.FunctionField)} : Set E.FunctionField)) (U E) :=
      (regular_adjoin F 0 (U E)).mp hr
    have halg : Algebra.IsIntegral F (Algebra.adjoin F ({(0 : E.FunctionField)} : Set E.FunctionField)) := by
      refine ⟨fun y => ?_⟩
      have hy : (y : E.FunctionField) ∈ (⊥ : Subalgebra F E.FunctionField) :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Subalgebra.zero_mem _)) y.2
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hy
      have hye : y = algebraMap F _ c := Subtype.ext hc.symm
      rw [hye]
      exact isIntegral_algebraMap
    exact trU E (isIntegral_trans (R := F)
      (A := Algebra.adjoin F ({(0 : E.FunctionField)} : Set E.FunctionField)) (U E) hi).isAlgebraic
  unfold regular at hnt
  push Not at hnt
  obtain ⟨W, hK, _, hu⟩ := hnt
  exact ⟨W, hK, hu⟩

end ShortCurveBasics

section PointMapAndDeriv

variable {F : Type*} [Field F]

def pointMap {R S : Type*} [Field R] [Field S] [CharZero R] [CharZero S]
    [DecidableEq R] [DecidableEq S]
    (f : R →+* S) (a b : R) [(shortCurve a b).IsElliptic]
    [(shortCurve (f a) (f b)).IsElliptic] :
    (shortCurve a b).toAffine.Point →+ (shortCurve (f a) (f b)).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h =>
      .some (f x) (f y) ((shortCurve_nonsingular_iff (f x) (f y)).mpr (by
        have he := (shortCurve_nonsingular_iff x y).mp h
        simpa only [map_pow, map_add, map_mul] using congrArg f he))
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · have he₁ := (shortCurve_nonsingular_iff x₁ y₁).mp h₁
      have he₂ := (shortCurve_nonsingular_iff x₂ y₂).mp h₂
      have hf₁ : (shortCurve (f a) (f b)).toAffine.Nonsingular (f x₁) (f y₁) :=
        (shortCurve_nonsingular_iff (f x₁) (f y₁)).mpr (by
          simpa only [map_pow, map_add, map_mul] using congrArg f he₁)
      have hf₂ : (shortCurve (f a) (f b)).toAffine.Nonsingular (f x₂) (f y₂) :=
        (shortCurve_nonsingular_iff (f x₂) (f y₂)).mpr (by
          simpa only [map_pow, map_add, map_mul] using congrArg f he₂)
      by_cases hxy : x₁ = x₂ ∧ y₁ = (shortCurve a b).toAffine.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        have hfx : f x₁ = f x₂ := congrArg f hxy.1
        have hfy : f y₁ = (shortCurve (f a) (f b)).toAffine.negY (f x₂) (f y₂) := by
          rw [shortCurve_negY] at hxy ⊢
          rw [hxy.2, map_neg]
        exact (WeierstrassCurve.Affine.Point.add_of_Y_eq hfx hfy).symm
      · have hfxy : ¬(f x₁ = f x₂ ∧ f y₁ = (shortCurve (f a) (f b)).toAffine.negY (f x₂) (f y₂)) := by
          rintro ⟨hx, hy⟩
          apply hxy
          refine ⟨f.injective hx, ?_⟩
          rw [shortCurve_negY] at hy ⊢
          exact f.injective (by rw [hy, map_neg])
        rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.add_some hfxy]
        have hslope : f ((shortCurve a b).toAffine.slope x₁ x₂ y₁ y₂) =
            (shortCurve (f a) (f b)).toAffine.slope (f x₁) (f x₂) (f y₁) (f y₂) := by
          by_cases hx : x₁ = x₂
          · have hy : y₁ ≠ -y₂ := by
              intro h; exact hxy ⟨hx, by rw [shortCurve_negY]; exact h⟩
            have hfy : f y₁ ≠ -(f y₂) := fun h => hy (f.injective (by rw [h, map_neg]))
            rw [shortCurve_slope_of_Y_ne a b hx hy,
              shortCurve_slope_of_Y_ne (f a) (f b) (congrArg f hx) hfy]
            simp only [map_div₀, map_add, map_mul, map_pow, map_ofNat]
          · have hfx : f x₁ ≠ f x₂ := fun h => hx (f.injective h)
            rw [shortCurve_slope_of_X_ne a b hx, shortCurve_slope_of_X_ne (f a) (f b) hfx]
            simp only [map_div₀, map_sub]
        have haddX : f ((shortCurve a b).toAffine.addX x₁ x₂
            ((shortCurve a b).toAffine.slope x₁ x₂ y₁ y₂)) =
            (shortCurve (f a) (f b)).toAffine.addX (f x₁) (f x₂)
              ((shortCurve (f a) (f b)).toAffine.slope (f x₁) (f x₂) (f y₁) (f y₂)) := by
          rw [shortCurve_addX, shortCurve_addX, ← hslope]
          simp only [map_sub, map_pow]
        have haddY : f ((shortCurve a b).toAffine.addY x₁ x₂ y₁
            ((shortCurve a b).toAffine.slope x₁ x₂ y₁ y₂)) =
            (shortCurve (f a) (f b)).toAffine.addY (f x₁) (f x₂) (f y₁)
              ((shortCurve (f a) (f b)).toAffine.slope (f x₁) (f x₂) (f y₁) (f y₂)) := by
          rw [shortCurve_addY, shortCurve_addY, ← hslope]
          simp only [map_neg, map_add, map_mul, map_sub, map_pow]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨haddX, haddY⟩

lemma pointMap_zero {R S : Type*} [Field R] [Field S] [CharZero R] [CharZero S]
    [DecidableEq R] [DecidableEq S]
    (f : R →+* S) (a b : R) [(shortCurve a b).IsElliptic] [(shortCurve (f a) (f b)).IsElliptic] :
    pointMap f a b 0 = 0 := rfl

lemma pointMap_some {R S : Type*} [Field R] [Field S] [CharZero R] [CharZero S]
    [DecidableEq R] [DecidableEq S]
    (f : R →+* S) (a b : R) [(shortCurve a b).IsElliptic] [(shortCurve (f a) (f b)).IsElliptic]
    {x y : R} (h : (shortCurve a b).toAffine.Nonsingular x y) :
    pointMap f a b (.some x y h) = .some (f x) (f y) ((shortCurve_nonsingular_iff (f x) (f y)).mpr (by
      have he := (shortCurve_nonsingular_iff x y).mp h
      simpa only [map_pow, map_add, map_mul] using congrArg f he)) := rfl

lemma pointMap_injective {R S : Type*} [Field R] [Field S] [CharZero R] [CharZero S]
    [DecidableEq R] [DecidableEq S]
    (f : R →+* S) (a b : R) [(shortCurve a b).IsElliptic] [(shortCurve (f a) (f b)).IsElliptic] :
    Function.Injective (pointMap f a b) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [pointMap] at h
  · simp [pointMap] at h
  · rw [pointMap_some, pointMap_some, WeierstrassCurve.Affine.Point.some.injEq] at h
    exact WeierstrassCurve.Affine.Point.some.injEq .. |>.mpr ⟨f.injective h.1, f.injective h.2⟩

lemma pointMap_id {R : Type*} [Field R] [CharZero R] [DecidableEq R]
    (a b : R) [(shortCurve a b).IsElliptic] (P : (shortCurve a b).toAffine.Point) :
    pointMap (RingHom.id R) a b P = P := by
  cases P <;> rfl

lemma pointMap_comp {R S T : Type*} [Field R] [Field S] [Field T]
    [CharZero R] [CharZero S] [CharZero T] [DecidableEq R] [DecidableEq S] [DecidableEq T]
    (f : R →+* S) (g : S →+* T) (a b : R)
    [(shortCurve a b).IsElliptic] [(shortCurve (f a) (f b)).IsElliptic]
    [(shortCurve (g (f a)) (g (f b))).IsElliptic]
    (P : (shortCurve a b).toAffine.Point) :
    pointMap g (f a) (f b) (pointMap f a b P) = pointMap (g.comp f) a b P := by
  cases P <;> rfl

lemma isElliptic_map_shortCurve {R S : Type*} [Field R] [Field S] [CharZero R] [CharZero S]
    (f : R →+* S) {a b : R} [(shortCurve a b).IsElliptic] :
    (shortCurve (f a) (f b)).IsElliptic := by
  rw [isElliptic_shortCurve_iff]
  have h := (isElliptic_shortCurve_iff a b).mp inferInstance
  intro hz
  apply h
  apply f.injective
  simpa only [map_add, map_mul, map_pow, map_ofNat, map_zero] using hz

def pointMapAlg {R M₁ M₂ : Type*} [Field R] [Field M₁] [Field M₂]
    [CharZero R] [CharZero M₁] [CharZero M₂] [DecidableEq M₁] [DecidableEq M₂]
    [Algebra R M₁] [Algebra R M₂]
    (f : M₁ →ₐ[R] M₂) (a b : R) [(shortCurve a b).IsElliptic] :
    (shortCurve (algebraMap R M₁ a) (algebraMap R M₁ b)).toAffine.Point →+
      (shortCurve (algebraMap R M₂ a) (algebraMap R M₂ b)).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h =>
      have : (shortCurve (algebraMap R M₁ a) (algebraMap R M₁ b)).IsElliptic :=
        isElliptic_map_shortCurve (algebraMap R M₁)
      have : (shortCurve (algebraMap R M₂ a) (algebraMap R M₂ b)).IsElliptic :=
        isElliptic_map_shortCurve (algebraMap R M₂)
      .some (f x) (f y) ((shortCurve_nonsingular_iff (f x) (f y)).mpr (by
        have he := (shortCurve_nonsingular_iff x y).mp h
        have h1 := congrArg f he
        simp only [map_pow, map_add, map_mul, AlgHom.commutes] at h1
        exact h1))
  map_zero' := rfl
  map_add' := by
    have : (shortCurve (algebraMap R M₁ a) (algebraMap R M₁ b)).IsElliptic :=
      isElliptic_map_shortCurve (algebraMap R M₁)
    have : (shortCurve (algebraMap R M₂ a) (algebraMap R M₂ b)).IsElliptic :=
      isElliptic_map_shortCurve (algebraMap R M₂)
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = (shortCurve (algebraMap R M₁ a) (algebraMap R M₁ b)).toAffine.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        have hfx : f x₁ = f x₂ := congrArg f hxy.1
        have hfy : f y₁ = (shortCurve (algebraMap R M₂ a) (algebraMap R M₂ b)).toAffine.negY (f x₂) (f y₂) := by
          rw [shortCurve_negY] at hxy ⊢
          rw [hxy.2, map_neg]
        exact (WeierstrassCurve.Affine.Point.add_of_Y_eq hfx hfy).symm
      · have hfxy : ¬(f x₁ = f x₂ ∧
            f y₁ = (shortCurve (algebraMap R M₂ a) (algebraMap R M₂ b)).toAffine.negY (f x₂) (f y₂)) := by
          rintro ⟨hx, hy⟩
          apply hxy
          refine ⟨f.injective hx, ?_⟩
          rw [shortCurve_negY] at hy ⊢
          exact f.injective (by rw [map_neg]; exact hy)
        rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.add_some hfxy]
        have hslope : f ((shortCurve (algebraMap R M₁ a) (algebraMap R M₁ b)).toAffine.slope x₁ x₂ y₁ y₂) =
            (shortCurve (algebraMap R M₂ a) (algebraMap R M₂ b)).toAffine.slope (f x₁) (f x₂) (f y₁) (f y₂) := by
          by_cases hx : x₁ = x₂
          · have hy : y₁ ≠ -y₂ := fun h => hxy ⟨hx, by rw [shortCurve_negY]; exact h⟩
            have hfy : f y₁ ≠ -(f y₂) := fun h => hy (f.injective (by rw [map_neg]; exact h))
            rw [shortCurve_slope_of_Y_ne _ _ hx hy,
              shortCurve_slope_of_Y_ne _ _ (congrArg f hx) hfy]
            simp only [map_div₀, map_add, map_mul, map_pow, map_ofNat, AlgHom.commutes]
          · have hfx : f x₁ ≠ f x₂ := fun h => hx (f.injective h)
            rw [shortCurve_slope_of_X_ne _ _ hx, shortCurve_slope_of_X_ne _ _ hfx]
            simp only [map_div₀, map_sub]
        have haddX : f ((shortCurve (algebraMap R M₁ a) (algebraMap R M₁ b)).toAffine.addX x₁ x₂
            ((shortCurve (algebraMap R M₁ a) (algebraMap R M₁ b)).toAffine.slope x₁ x₂ y₁ y₂)) =
            (shortCurve (algebraMap R M₂ a) (algebraMap R M₂ b)).toAffine.addX (f x₁) (f x₂)
              ((shortCurve (algebraMap R M₂ a) (algebraMap R M₂ b)).toAffine.slope (f x₁) (f x₂) (f y₁) (f y₂)) := by
          rw [shortCurve_addX, shortCurve_addX, ← hslope]
          simp only [map_sub, map_pow]
        have haddY : f ((shortCurve (algebraMap R M₁ a) (algebraMap R M₁ b)).toAffine.addY x₁ x₂ y₁
            ((shortCurve (algebraMap R M₁ a) (algebraMap R M₁ b)).toAffine.slope x₁ x₂ y₁ y₂)) =
            (shortCurve (algebraMap R M₂ a) (algebraMap R M₂ b)).toAffine.addY (f x₁) (f x₂) (f y₁)
              ((shortCurve (algebraMap R M₂ a) (algebraMap R M₂ b)).toAffine.slope (f x₁) (f x₂) (f y₁) (f y₂)) := by
          rw [shortCurve_addY, shortCurve_addY, ← hslope]
          simp only [map_neg, map_add, map_mul, map_sub, map_pow]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨haddX, haddY⟩

lemma pointMapAlg_some {R M₁ M₂ : Type*} [Field R] [Field M₁] [Field M₂]
    [CharZero R] [CharZero M₁] [CharZero M₂] [DecidableEq M₁] [DecidableEq M₂]
    [Algebra R M₁] [Algebra R M₂]
    (f : M₁ →ₐ[R] M₂) (a b : R) [(shortCurve a b).IsElliptic]
    {x y : M₁} (h : (shortCurve (algebraMap R M₁ a) (algebraMap R M₁ b)).toAffine.Nonsingular x y) :
    have : (shortCurve (algebraMap R M₁ a) (algebraMap R M₁ b)).IsElliptic :=
      isElliptic_map_shortCurve (algebraMap R M₁)
    have : (shortCurve (algebraMap R M₂ a) (algebraMap R M₂ b)).IsElliptic :=
      isElliptic_map_shortCurve (algebraMap R M₂)
    pointMapAlg f a b (.some x y h) = .some (f x) (f y) ((shortCurve_nonsingular_iff (f x) (f y)).mpr (by
      have he := (shortCurve_nonsingular_iff x y).mp h
      have h1 := congrArg f he
      simp only [map_pow, map_add, map_mul, AlgHom.commutes] at h1
      exact h1)) := rfl

lemma pointMapAlg_comp {R M₁ M₂ M₃ : Type*} [Field R] [Field M₁] [Field M₂] [Field M₃]
    [CharZero R] [CharZero M₁] [CharZero M₂] [CharZero M₃]
    [DecidableEq M₁] [DecidableEq M₂] [DecidableEq M₃]
    [Algebra R M₁] [Algebra R M₂] [Algebra R M₃]
    (f : M₁ →ₐ[R] M₂) (g : M₂ →ₐ[R] M₃) (a b : R) [(shortCurve a b).IsElliptic]
    (P : (shortCurve (algebraMap R M₁ a) (algebraMap R M₁ b)).toAffine.Point) :
    pointMapAlg g a b (pointMapAlg f a b P) = pointMapAlg (g.comp f) a b P := by
  cases P <;> rfl

lemma pointMapAlg_id {R M₁ : Type*} [Field R] [Field M₁] [CharZero R] [CharZero M₁]
    [DecidableEq M₁] [Algebra R M₁] (a b : R) [(shortCurve a b).IsElliptic]
    (P : (shortCurve (algebraMap R M₁ a) (algebraMap R M₁ b)).toAffine.Point) :
    pointMapAlg (AlgHom.id R M₁) a b P = P := by
  cases P <;> rfl

lemma pointMapAlg_const {R M₁ M₂ : Type*} [Field R] [Field M₁] [Field M₂]
    [CharZero R] [CharZero M₁] [CharZero M₂] [DecidableEq R] [DecidableEq M₁] [DecidableEq M₂]
    [Algebra R M₁] [Algebra R M₂]
    (f : M₁ →ₐ[R] M₂) (a b : R) [(shortCurve a b).IsElliptic]
    [(shortCurve (algebraMap R M₁ a) (algebraMap R M₁ b)).IsElliptic]
    [(shortCurve (algebraMap R M₂ a) (algebraMap R M₂ b)).IsElliptic]
    (t : (shortCurve a b).toAffine.Point) :
    pointMapAlg f a b (pointMap (algebraMap R M₁) a b t) = pointMap (algebraMap R M₂) a b t := by
  cases t with
  | zero => rfl
  | some x y h =>
    rw [pointMap_some, pointMapAlg_some, pointMap_some]
    exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨f.commutes x, f.commutes y⟩

def genPoint [CharZero F] (a b : F) [(shortCurve a b).IsElliptic] :
    let M := (shortCurve a b).toAffine.FunctionField
    (shortCurve (algebraMap F M a) (algebraMap F M b)).toAffine.Point := by
  let E := (shortCurve a b).toAffine
  let M := E.FunctionField
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  have : (shortCurve (algebraMap F M a) (algebraMap F M b)).IsElliptic :=
    isElliptic_map_shortCurve (algebraMap F M)
  exact .some (U E) (V E) ((shortCurve_nonsingular_iff (U E) (V E)).mpr (shortCurve_V_sq a b))

def constPoint [CharZero F] [DecidableEq F] (a b : F) [(shortCurve a b).IsElliptic]
    [DecidableEq (shortCurve a b).toAffine.FunctionField] :
    let M := (shortCurve a b).toAffine.FunctionField
    (shortCurve a b).toAffine.Point →+
      (shortCurve (algebraMap F M a) (algebraMap F M b)).toAffine.Point := by
  let M := (shortCurve a b).toAffine.FunctionField
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  have : (shortCurve (algebraMap F M a) (algebraMap F M b)).IsElliptic :=
    isElliptic_map_shortCurve (algebraMap F M)
  exact pointMap (algebraMap F M) a b

section InvDeriv

open TrivSqZeroExt

def jetX (a b : F) :
    TrivSqZeroExt (shortCurve a b).toAffine.FunctionField (shortCurve a b).toAffine.FunctionField :=
  inl (U (shortCurve a b).toAffine) + inr (2 * V (shortCurve a b).toAffine)

def jetY (a b : F) :
    TrivSqZeroExt (shortCurve a b).toAffine.FunctionField (shortCurve a b).toAffine.FunctionField :=
  inl (V (shortCurve a b).toAffine) +
    inr (3 * U (shortCurve a b).toAffine ^ 2 +
      algebraMap F (shortCurve a b).toAffine.FunctionField a)

lemma jet_eq_zero (a b : F) :
    (shortCurve a b).toAffine.polynomial.eval₂ (aeval (R := F) (jetX a b)).toRingHom (jetY a b) = 0 := by
  have halg (c : F) :
      algebraMap F (TrivSqZeroExt (shortCurve a b).toAffine.FunctionField
        (shortCurve a b).toAffine.FunctionField) c =
        inl (algebraMap F (shortCurve a b).toAffine.FunctionField c) := by
    rw [IsScalarTower.algebraMap_apply F (shortCurve a b).toAffine.FunctionField
      (TrivSqZeroExt (shortCurve a b).toAffine.FunctionField
        (shortCurve a b).toAffine.FunctionField), algebraMap_eq_inl]
  apply shortCurve_eval₂_eq_zero a b
  apply TrivSqZeroExt.ext
  · simp only [jetX, jetY, halg, pow_succ, pow_zero, one_mul, fst_add, fst_mul, fst_inl, fst_inr, add_zero]
    have hv := shortCurve_V_sq a b
    linear_combination hv
  · simp only [jetX, jetY, halg, pow_succ, pow_zero, one_mul, snd_add, snd_mul, fst_add, fst_mul,
      fst_inl, fst_inr, snd_inl, snd_inr, add_zero, zero_add, op_smul_eq_mul, smul_eq_mul]
    ring

def jetCoord (a b : F) :
    (shortCurve a b).toAffine.CoordinateRing →ₐ[F]
      TrivSqZeroExt (shortCurve a b).toAffine.FunctionField (shortCurve a b).toAffine.FunctionField :=
  AdjoinRoot.liftAlgHom (shortCurve a b).toAffine.polynomial (aeval (jetX a b)) (jetY a b)
    (jet_eq_zero a b)

lemma jetCoord_of (a b : F) (p : F[X]) :
    jetCoord a b (algebraMap F[X] (shortCurve a b).toAffine.CoordinateRing p) =
      aeval (jetX a b) p :=
  AdjoinRoot.liftAlgHom_of (shortCurve a b).toAffine.polynomial (aeval (jetX a b)) (jetY a b)
    (jet_eq_zero a b) p

lemma jetCoord_root (a b : F) :
    jetCoord a b (AdjoinRoot.root (shortCurve a b).toAffine.polynomial) = jetY a b :=
  AdjoinRoot.liftAlgHom_root (shortCurve a b).toAffine.polynomial (aeval (jetX a b)) (jetY a b)
    (jet_eq_zero a b)

lemma jetCoord_fst (a b : F) (x : (shortCurve a b).toAffine.CoordinateRing) :
    (jetCoord a b x).fst = algebraMap (shortCurve a b).toAffine.CoordinateRing
      (shortCurve a b).toAffine.FunctionField x := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq x
  have hfst : ∀ r : F[X],
      (jetCoord a b (algebraMap F[X] (shortCurve a b).toAffine.CoordinateRing r)).fst =
        aeval (U (shortCurve a b).toAffine) r := by
    intro r
    rw [jetCoord_of]
    change (fstHom F (shortCurve a b).toAffine.FunctionField
      (shortCurve a b).toAffine.FunctionField) (aeval (R := F) (jetX a b) r) =
        aeval (U (shortCurve a b).toAffine) r
    rw [← aeval_algHom_apply]
    have hx : (fstHom F (shortCurve a b).toAffine.FunctionField
        (shortCurve a b).toAffine.FunctionField) (jetX a b) = U (shortCurve a b).toAffine := by
      simp [jetX]
    rw [hx]
  rw [eval_pair]
  have hsmul : p • (1 : (shortCurve a b).toAffine.CoordinateRing) +
      q • CoordinateRing.mk (shortCurve a b).toAffine Y =
      algebraMap F[X] (shortCurve a b).toAffine.CoordinateRing p +
        algebraMap F[X] (shortCurve a b).toAffine.CoordinateRing q *
          AdjoinRoot.root (shortCurve a b).toAffine.polynomial := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    rfl
  rw [hsmul, map_add, map_mul, fst_add, fst_mul, hfst p, hfst q, jetCoord_root]
  simp [jetY]

def jetHom (a b : F) :
    (shortCurve a b).toAffine.FunctionField →+*
      TrivSqZeroExt (shortCurve a b).toAffine.FunctionField (shortCurve a b).toAffine.FunctionField := by
  let E := (shortCurve a b).toAffine
  refine IsLocalization.lift (M := E.CoordinateRing⁰) (g := (jetCoord a b).toRingHom) ?_
  intro x
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
  change (jetCoord a b x.1).fst ≠ 0
  rw [jetCoord_fst]
  exact (map_ne_zero_iff _ (IsFractionRing.injective E.CoordinateRing E.FunctionField)).mpr
    (nonZeroDivisors.ne_zero x.2)

lemma jetHom_algebraMap (a b : F) (x : (shortCurve a b).toAffine.CoordinateRing) :
    jetHom a b (algebraMap (shortCurve a b).toAffine.CoordinateRing
      (shortCurve a b).toAffine.FunctionField x) = jetCoord a b x :=
  IsLocalization.lift_eq _ x

lemma jetHom_fst (a b : F) (z : (shortCurve a b).toAffine.FunctionField) :
    (jetHom a b z).fst = z := by
  let E := (shortCurve a b).toAffine
  let M := E.FunctionField
  have h : (fstHom M M M).toRingHom.comp (jetHom a b) = RingHom.id M := by
    apply IsLocalization.ringHom_ext E.CoordinateRing⁰
    apply RingHom.ext
    intro x
    change (jetHom a b (algebraMap E.CoordinateRing M x)).fst = algebraMap E.CoordinateRing M x
    rw [jetHom_algebraMap, jetCoord_fst]
  exact DFunLike.congr_fun h z

def invDeriv (a b : F) (z : (shortCurve a b).toAffine.FunctionField) :
    (shortCurve a b).toAffine.FunctionField :=
  (jetHom a b z).snd

lemma invDeriv_add (a b : F) (x y : (shortCurve a b).toAffine.FunctionField) :
    invDeriv a b (x + y) = invDeriv a b x + invDeriv a b y := by
  rw [invDeriv, (jetHom a b).map_add x y, snd_add]
  rfl

lemma invDeriv_mul (a b : F) (x y : (shortCurve a b).toAffine.FunctionField) :
    invDeriv a b (x * y) = x * invDeriv a b y + invDeriv a b x * y := by
  rw [invDeriv, (jetHom a b).map_mul x y, snd_mul, jetHom_fst, jetHom_fst]
  rfl

lemma invDeriv_algebraMap (a b : F) (c : F) :
    invDeriv a b (algebraMap F (shortCurve a b).toAffine.FunctionField c) = 0 := by
  let E := (shortCurve a b).toAffine
  have h : algebraMap F E.FunctionField c =
      algebraMap E.CoordinateRing E.FunctionField (algebraMap F E.CoordinateRing c) := rfl
  rw [invDeriv, h, jetHom_algebraMap, AlgHom.commutes]
  rfl

lemma invDeriv_U (a b : F) :
    invDeriv a b (U (shortCurve a b).toAffine) = 2 * V (shortCurve a b).toAffine := by
  change (jetHom a b (algebraMap (shortCurve a b).toAffine.CoordinateRing
    (shortCurve a b).toAffine.FunctionField
    (algebraMap F[X] (shortCurve a b).toAffine.CoordinateRing X))).snd =
      2 * V (shortCurve a b).toAffine
  rw [jetHom_algebraMap, jetCoord_of, aeval_X]
  simp [jetX]

lemma invDeriv_V (a b : F) :
    invDeriv a b (V (shortCurve a b).toAffine) =
      3 * U (shortCurve a b).toAffine ^ 2 +
        algebraMap F (shortCurve a b).toAffine.FunctionField a := by
  change (jetHom a b (algebraMap (shortCurve a b).toAffine.CoordinateRing
    (shortCurve a b).toAffine.FunctionField
    (AdjoinRoot.root (shortCurve a b).toAffine.polynomial))).snd = _
  rw [jetHom_algebraMap, jetCoord_root]
  simp [jetY]

end InvDeriv

section GeneralDeriv

variable {M : Type*} [Field M] [Algebra F M]

structure FieldDeriv (F M : Type*) [Field F] [Field M] [Algebra F M] where
  toFun : M → M
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul' : ∀ x y, toFun (x * y) = x * toFun y + toFun x * y
  map_const' : ∀ c : F, toFun (algebraMap F M c) = 0

lemma FieldDeriv.map_zero (D : FieldDeriv F M) : D.toFun 0 = 0 := by
  have h := D.map_const' 0
  rw [RingHom.map_zero] at h
  exact h

lemma FieldDeriv.map_one (D : FieldDeriv F M) : D.toFun 1 = 0 := by
  have h := D.map_const' 1
  rw [RingHom.map_one] at h
  exact h

lemma FieldDeriv.map_neg (D : FieldDeriv F M) (x : M) : D.toFun (-x) = -D.toFun x := by
  have h := D.map_add' x (-x)
  rw [add_neg_cancel, D.map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma FieldDeriv.map_sub (D : FieldDeriv F M) (x y : M) : D.toFun (x - y) = D.toFun x - D.toFun y := by
  rw [sub_eq_add_neg, D.map_add', D.map_neg, sub_eq_add_neg]

lemma FieldDeriv.deriv_natCast (D : FieldDeriv F M) (n : ℕ) : D.toFun (n : M) = 0 := by
  have h := D.map_const' (n : F)
  rw [map_natCast] at h
  exact h

lemma FieldDeriv.deriv_ofNat (D : FieldDeriv F M) (n : ℕ) [n.AtLeastTwo] :
    D.toFun (OfNat.ofNat n : M) = 0 := by
  have h := D.map_const' (OfNat.ofNat n : F)
  rw [map_ofNat] at h
  exact h

lemma FieldDeriv.map_pow (D : FieldDeriv F M) (x : M) (n : ℕ) :
    D.toFun (x ^ n) = (n : M) * x ^ (n - 1) * D.toFun x := by
  induction n with
  | zero => simp [D.map_one]
  | succ n ih =>
    rw [pow_succ, D.map_mul', ih]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ x k]
      ring

lemma FieldDeriv.map_inv (D : FieldDeriv F M) {x : M} (hx : x ≠ 0) :
    D.toFun x⁻¹ = -D.toFun x / x ^ 2 := by
  have h := D.map_mul' x x⁻¹
  rw [mul_inv_cancel₀ hx, D.map_one] at h
  rw [eq_div_iff (pow_ne_zero 2 hx)]
  have h2 : x * (x * D.toFun x⁻¹ + D.toFun x * x⁻¹) = 0 := by rw [← h, mul_zero]
  linear_combination h2 - D.toFun x * (mul_inv_cancel₀ hx)

lemma FieldDeriv.map_div (D : FieldDeriv F M) (x : M) {y : M} (hy : y ≠ 0) :
    D.toFun (x / y) = (D.toFun x * y - x * D.toFun y) / y ^ 2 := by
  rw [div_eq_mul_inv, D.map_mul', D.map_inv hy]
  field_simp [hy]
  ring

lemma FieldDeriv.map_aeval (D : FieldDeriv F M) (x : M) (p : F[X]) :
    D.toFun (aeval x p) = aeval x p.derivative * D.toFun x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, D.map_add', derivative_add, map_add, add_mul, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul_X_pow]
    simp only [map_mul, aeval_C, aeval_X_pow]
    rw [D.map_mul', D.map_const', zero_mul, add_zero, D.map_pow, map_natCast]
    ring

lemma FieldDeriv.eq_of_ellFunc {a b : F}
    (D₁ D₂ : FieldDeriv F (shortCurve a b).toAffine.FunctionField)
    (hU : D₁.toFun (U (shortCurve a b).toAffine) = D₂.toFun (U (shortCurve a b).toAffine))
    (hV : D₁.toFun (V (shortCurve a b).toAffine) = D₂.toFun (V (shortCurve a b).toAffine))
    (z : (shortCurve a b).toAffine.FunctionField) :
    D₁.toFun z = D₂.toFun z := by
  let E := (shortCurve a b).toAffine
  obtain ⟨p, q, d, hd, rfl⟩ := represent E z
  have hdn : aeval (U E) d ≠ 0 := fun h => trU E ⟨d, hd, h⟩
  rw [D₁.map_div _ hdn, D₂.map_div _ hdn, D₁.map_add', D₂.map_add',
    D₁.map_mul', D₂.map_mul', D₁.map_aeval, D₂.map_aeval,
    D₁.map_aeval, D₂.map_aeval, D₁.map_aeval, D₂.map_aeval, hU, hV]

lemma FieldDeriv.eq_zero_of_isAlgebraic [CharZero F] (D : FieldDeriv F M) {x : M}
    (hx : IsAlgebraic F x) : D.toFun x = 0 := by
  have hi : IsIntegral F x := hx.isIntegral
  have hsep : (minpoly F x).Separable := (minpoly.irreducible hi).separable
  have hne : aeval x (minpoly F x).derivative ≠ 0 := by
    intro h0
    have hdvd : minpoly F x ∣ (minpoly F x).derivative := minpoly.dvd F x h0
    have hcop : IsCoprime (minpoly F x) (minpoly F x).derivative := hsep
    have hu : IsUnit (minpoly F x) := hcop.isUnit_of_dvd' dvd_rfl hdvd
    exact (minpoly.irreducible hi).not_isUnit hu
  have he : D.toFun (aeval x (minpoly F x)) = 0 := by
    rw [minpoly.aeval, D.map_zero]
  rw [D.map_aeval] at he
  exact (mul_eq_zero.mp he).resolve_left hne

def invFieldDeriv (a b : F) :
    FieldDeriv F (shortCurve a b).toAffine.FunctionField where
  toFun := invDeriv a b
  map_add' := invDeriv_add a b
  map_mul' := invDeriv_mul a b
  map_const' := invDeriv_algebraMap a b

def HasDeriv [CharZero F] {a b : F} [(shortCurve a b).IsElliptic]
    (D : FieldDeriv F M) (c : F) :
    (shortCurve (algebraMap F M a) (algebraMap F M b)).toAffine.Point → Prop
  | .zero => c = 0
  | .some x y _ =>
      D.toFun x = algebraMap F M c * (2 * y) ∧
      D.toFun y = algebraMap F M c * (3 * x ^ 2 + algebraMap F M a)

lemma hasDeriv_zero [CharZero F] {a b : F} [(shortCurve a b).IsElliptic]
    (D : FieldDeriv F M) : HasDeriv (a := a) (b := b) D 0 0 := rfl

lemma hasDeriv_const [CharZero F] [CharZero M] [DecidableEq F] [DecidableEq M]
    {a b : F} [(shortCurve a b).IsElliptic]
    [(shortCurve (algebraMap F M a) (algebraMap F M b)).IsElliptic]
    (D : FieldDeriv F M) (P : (shortCurve a b).toAffine.Point) :
    HasDeriv (a := a) (b := b) D 0 (pointMap (algebraMap F M) a b P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [pointMap_some]
    exact ⟨by rw [D.map_const', RingHom.map_zero, zero_mul],
      by rw [D.map_const', RingHom.map_zero, zero_mul]⟩

lemma hasDeriv_gen [CharZero F] {a b : F} [(shortCurve a b).IsElliptic] :
    HasDeriv (a := a) (b := b) (invFieldDeriv a b) 1 (genPoint a b) := by
  refine ⟨?_, ?_⟩
  · simp only [invFieldDeriv, map_one, one_mul]
    exact invDeriv_U a b
  · simp only [invFieldDeriv, map_one, one_mul]
    exact invDeriv_V a b

lemma hasDeriv_neg [CharZero F] {a b : F} [(shortCurve a b).IsElliptic]
    (D : FieldDeriv F M) {c : F}
    {P : (shortCurve (algebraMap F M a) (algebraMap F M b)).toAffine.Point}
    (h : HasDeriv (a := a) (b := b) D c P) :
    HasDeriv (a := a) (b := b) D (-c) (-P) := by
  cases P with
  | zero =>
    change -c = 0
    rw [show c = 0 from h, neg_zero]
  | some x y hp =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [HasDeriv, shortCurve_negY] at h ⊢
    refine ⟨?_, ?_⟩
    · rw [h.1, map_neg]; ring
    · rw [D.map_neg, h.2, map_neg]; ring

lemma hasDeriv_unique [CharZero F] {a b : F} [(shortCurve a b).IsElliptic]
    (D : FieldDeriv F M) {c₁ c₂ : F}
    {P : (shortCurve (algebraMap F M a) (algebraMap F M b)).toAffine.Point}
    (h₁ : HasDeriv (a := a) (b := b) D c₁ P) (h₂ : HasDeriv (a := a) (b := b) D c₂ P) :
    c₁ = c₂ := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  have : (shortCurve (algebraMap F M a) (algebraMap F M b)).IsElliptic :=
    isElliptic_map_shortCurve (algebraMap F M)
  cases P with
  | zero => exact h₁.trans h₂.symm
  | some x y hp =>
    apply (algebraMap F M).injective
    rcases shortCurve_grad_ne_zero hp with hy | hx
    · exact mul_right_cancel₀ hy (h₁.1.symm.trans h₂.1)
    · exact mul_right_cancel₀ hx (h₁.2.symm.trans h₂.2)

lemma hasDeriv_add_distinct_aux {R : Type*} [Field R] [CharZero R]
    (a b x₁ y₁ x₂ y₂ c₁ c₂ : R)
    (he₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b) (he₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b)
    (hx : x₁ - x₂ ≠ 0) :
    let dx₁ := c₁ * (2 * y₁)
    let dy₁ := c₁ * (3 * x₁ ^ 2 + a)
    let dx₂ := c₂ * (2 * y₂)
    let dy₂ := c₂ * (3 * x₂ ^ 2 + a)
    let m := (y₁ - y₂) / (x₁ - x₂)
    let dm := ((dy₁ - dy₂) * (x₁ - x₂) - (y₁ - y₂) * (dx₁ - dx₂)) / (x₁ - x₂) ^ 2
    let x₃ := m ^ 2 - x₁ - x₂
    let dx₃ := 2 * m * dm - dx₁ - dx₂
    let y₃ := -(m * (x₃ - x₁) + y₁)
    let dy₃ := -(dm * (x₃ - x₁) + m * (dx₃ - dx₁) + dy₁)
    dx₃ = (c₁ + c₂) * (2 * y₃) ∧ dy₃ = (c₁ + c₂) * (3 * x₃ ^ 2 + a) := by
  dsimp only
  constructor <;> (field_simp [hx]; grind)

lemma hasDeriv_add_double_aux {R : Type*} [Field R] [CharZero R]
    (a x₁ y₁ c₁ : R) (hy : y₁ ≠ 0) :
    let dx₁ := c₁ * (2 * y₁)
    let dy₁ := c₁ * (3 * x₁ ^ 2 + a)
    let m := (3 * x₁ ^ 2 + a) / (2 * y₁)
    let dm := (6 * x₁ * dx₁ * (2 * y₁) - (3 * x₁ ^ 2 + a) * (2 * dy₁)) / (2 * y₁) ^ 2
    let x₃ := m ^ 2 - x₁ - x₁
    let dx₃ := 2 * m * dm - dx₁ - dx₁
    let y₃ := -(m * (x₃ - x₁) + y₁)
    let dy₃ := -(dm * (x₃ - x₁) + m * (dx₃ - dx₁) + dy₁)
    dx₃ = (c₁ + c₁) * (2 * y₃) ∧ dy₃ = (c₁ + c₁) * (3 * x₃ ^ 2 + a) := by
  dsimp only
  constructor <;> (field_simp [hy]; ring)

lemma hasDeriv_add [CharZero F] [DecidableEq M] {a b : F} [(shortCurve a b).IsElliptic]
    (D : FieldDeriv F M) {c₁ c₂ : F}
    {P₁ P₂ : (shortCurve (algebraMap F M a) (algebraMap F M b)).toAffine.Point}
    (h₁ : HasDeriv (a := a) (b := b) D c₁ P₁) (h₂ : HasDeriv (a := a) (b := b) D c₂ P₂) :
    HasDeriv (a := a) (b := b) D (c₁ + c₂) (P₁ + P₂) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  have : (shortCurve (algebraMap F M a) (algebraMap F M b)).IsElliptic :=
    isElliptic_map_shortCurve (algebraMap F M)
  rcases P₁ with _ | ⟨x₁, y₁, hp₁⟩
  · change c₁ = 0 at h₁
    rw [h₁, zero_add]
    simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_add] using h₂
  rcases P₂ with _ | ⟨x₂, y₂, hp₂⟩
  · change c₂ = 0 at h₂
    rw [h₂, add_zero]
    simpa only [← WeierstrassCurve.Affine.Point.zero_def, add_zero] using h₁
  have he₁ := (shortCurve_nonsingular_iff x₁ y₁).mp hp₁
  have he₂ := (shortCurve_nonsingular_iff x₂ y₂).mp hp₂
  by_cases hxy : x₁ = x₂ ∧ y₁ = (shortCurve (algebraMap F M a) (algebraMap F M b)).toAffine.negY x₂ y₂
  · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    change c₁ + c₂ = 0
    have hPeq : (WeierstrassCurve.Affine.Point.some x₁ y₁ hp₁ :
        (shortCurve (algebraMap F M a) (algebraMap F M b)).toAffine.Point) =
        -(WeierstrassCurve.Affine.Point.some x₂ y₂ hp₂) := by
      rw [WeierstrassCurve.Affine.Point.neg_some]
      exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hxy.1, hxy.2⟩
    have hc : c₁ = -c₂ := hasDeriv_unique D h₁ (hPeq ▸ hasDeriv_neg D h₂)
    rw [hc, neg_add_cancel]
  · rw [WeierstrassCurve.Affine.Point.add_some hxy]
    simp only [HasDeriv, map_add]
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ -y₂ := fun h => hxy ⟨hx, by rw [shortCurve_negY]; exact h⟩
      have hy_eq : y₁ = y₂ := by
        subst hx
        have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination he₁ - he₂
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right (fun h => hy (eq_neg_of_add_eq_zero_left h)))
      subst hx hy_eq
      have hy0 : y₁ ≠ 0 := fun h => hy (by simp [h])
      have h2y0 : 2 * y₁ ≠ 0 := mul_ne_zero two_ne_zero hy0
      have hc : c₁ = c₂ := hasDeriv_unique D h₁ h₂
      subst hc
      let A := algebraMap F M a
      let B := algebraMap F M b
      rw [shortCurve_slope_of_Y_ne A B rfl hy, shortCurve_addX A B, shortCurve_addY A B]
      let m := (3 * x₁ ^ 2 + A) / (2 * y₁)
      have hdm : D.toFun m = (6 * x₁ * D.toFun x₁ * (2 * y₁) - (3 * x₁ ^ 2 + A) * (2 * D.toFun y₁)) /
          (2 * y₁) ^ 2 := by
        rw [D.map_div _ h2y0, D.map_add', D.map_mul', D.deriv_ofNat, zero_mul, add_zero,
          D.map_pow, D.map_const', add_zero, D.map_mul', D.deriv_ofNat, zero_mul, add_zero]
        ring
      have hdx3 : D.toFun (m ^ 2 - x₁ - x₁) = 2 * m * D.toFun m - D.toFun x₁ - D.toFun x₁ := by
        rw [D.map_sub, D.map_sub, D.map_pow]
        ring
      have hdy3 : D.toFun (-(m * (m ^ 2 - x₁ - x₁ - x₁) + y₁)) =
          -(D.toFun m * (m ^ 2 - x₁ - x₁ - x₁) + m * (D.toFun (m ^ 2 - x₁ - x₁) - D.toFun x₁) +
            D.toFun y₁) := by
        rw [D.map_neg, D.map_add', D.map_mul', D.map_sub]
        ring
      change D.toFun (m ^ 2 - x₁ - x₁) = _ ∧ D.toFun (-(m * (m ^ 2 - x₁ - x₁ - x₁) + y₁)) = _
      rw [hdy3, hdx3, hdm, h₁.1, h₁.2]
      exact hasDeriv_add_double_aux A x₁ y₁ (algebraMap F M c₁) hy0
    · have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      let A := algebraMap F M a
      let B := algebraMap F M b
      rw [shortCurve_slope_of_X_ne A B hx, shortCurve_addX A B, shortCurve_addY A B]
      let m := (y₁ - y₂) / (x₁ - x₂)
      have hdm : D.toFun m =
          ((D.toFun y₁ - D.toFun y₂) * (x₁ - x₂) - (y₁ - y₂) * (D.toFun x₁ - D.toFun x₂)) /
            (x₁ - x₂) ^ 2 := by
        rw [D.map_div _ hdx, D.map_sub, D.map_sub]
      have hdx3 : D.toFun (m ^ 2 - x₁ - x₂) = 2 * m * D.toFun m - D.toFun x₁ - D.toFun x₂ := by
        rw [D.map_sub, D.map_sub, D.map_pow]
        ring
      have hdy3 : D.toFun (-(m * (m ^ 2 - x₁ - x₂ - x₁) + y₁)) =
          -(D.toFun m * (m ^ 2 - x₁ - x₂ - x₁) + m * (D.toFun (m ^ 2 - x₁ - x₂) - D.toFun x₁) +
            D.toFun y₁) := by
        rw [D.map_neg, D.map_add', D.map_mul', D.map_sub]
        ring
      change D.toFun (m ^ 2 - x₁ - x₂) = _ ∧ D.toFun (-(m * (m ^ 2 - x₁ - x₂ - x₁) + y₁)) = _
      rw [hdy3, hdx3, hdm, h₁.1, h₁.2, h₂.1, h₂.2]
      exact hasDeriv_add_distinct_aux A B x₁ y₁ x₂ y₂
        (algebraMap F M c₁) (algebraMap F M c₂) he₁ he₂ hdx

lemma hasDeriv_nsmul [CharZero F] [DecidableEq M] {a b : F} [(shortCurve a b).IsElliptic]
    (D : FieldDeriv F M) {c : F}
    {P : (shortCurve (algebraMap F M a) (algebraMap F M b)).toAffine.Point}
    (h : HasDeriv (a := a) (b := b) D c P) (n : ℕ) :
    HasDeriv (a := a) (b := b) D ((n : F) * c) (n • P) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, zero_smul] using hasDeriv_zero (a := a) (b := b) D
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact hasDeriv_add D ih h

lemma hasDeriv_ne_zero_is_some [CharZero F] {a b : F} [(shortCurve a b).IsElliptic]
    (D : FieldDeriv F M) {c : F} (hc : c ≠ 0)
    {P : (shortCurve (algebraMap F M a) (algebraMap F M b)).toAffine.Point}
    (h : HasDeriv (a := a) (b := b) D c P) :
    ∃ x y hp, P = .some x y hp ∧ Transcendental F x := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  have : (shortCurve (algebraMap F M a) (algebraMap F M b)).IsElliptic :=
    isElliptic_map_shortCurve (algebraMap F M)
  cases P with
  | zero => exact (hc h).elim
  | some x y hp =>
    refine ⟨x, y, hp, rfl, ?_⟩
    intro halg
    have hdx : D.toFun x = 0 := D.eq_zero_of_isAlgebraic halg
    have hyalg : IsAlgebraic F y := by
      have he := (shortCurve_nonsingular_iff x y).mp hp
      have hrhs : IsAlgebraic F (x ^ 3 + algebraMap F M a * x + algebraMap F M b) :=
        ((halg.pow 3).add ((isAlgebraic_algebraMap a).mul halg)).add (isAlgebraic_algebraMap b)
      have hsq : IsAlgebraic F (y ^ 2) := he.symm ▸ hrhs
      obtain ⟨p, hp0, hpe⟩ := hsq
      refine ⟨p.comp (X ^ 2), ?_, ?_⟩
      · intro hcomp0
        have hdeg := congrArg Polynomial.natDegree hcomp0
        rw [natDegree_comp, natDegree_X_pow, natDegree_zero] at hdeg
        have hpdeg : p.natDegree = 0 := by omega
        have hpc := eq_C_of_natDegree_eq_zero hpdeg
        rw [hpc, C_comp] at hcomp0
        exact hp0 (hpc.trans hcomp0)
      · rw [aeval_comp, map_pow, aeval_X]
        exact hpe
    have hdy : D.toFun y = 0 := D.eq_zero_of_isAlgebraic hyalg
    have hcM : algebraMap F M c ≠ 0 := (map_ne_zero_iff _ (algebraMap F M).injective).mpr hc
    rcases shortCurve_grad_ne_zero hp with hy | hx
    · exact hy ((mul_eq_zero.mp (h.1.symm.trans hdx)).resolve_left hcM)
    · exact hx ((mul_eq_zero.mp (h.2.symm.trans hdy)).resolve_left hcM)

end GeneralDeriv

section Translations

variable [CharZero F]

lemma translatePoint_exists (a b : F) [(shortCurve a b).IsElliptic] [DecidableEq F]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    (t : (shortCurve a b).toAffine.Point) :
    ∃ (x y : (shortCurve a b).toAffine.FunctionField)
      (hp : (shortCurve (algebraMap F (shortCurve a b).toAffine.FunctionField a)
        (algebraMap F (shortCurve a b).toAffine.FunctionField b)).toAffine.Nonsingular x y),
      genPoint a b + constPoint a b t = .some x y hp ∧ Transcendental F x := by
  let E := (shortCurve a b).toAffine
  let M := E.FunctionField
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  have : (shortCurve (algebraMap F M a) (algebraMap F M b)).IsElliptic :=
    isElliptic_map_shortCurve (algebraMap F M)
  have h1 : HasDeriv (a := a) (b := b) (invFieldDeriv a b) 1 (genPoint a b) := hasDeriv_gen
  have h2 : HasDeriv (a := a) (b := b) (invFieldDeriv a b) 0 (constPoint a b t) :=
    hasDeriv_const (invFieldDeriv a b) t
  have hsum := hasDeriv_add (invFieldDeriv a b) h1 h2
  rw [add_zero] at hsum
  exact hasDeriv_ne_zero_is_some (invFieldDeriv a b) one_ne_zero hsum

def translateHom (a b : F) [(shortCurve a b).IsElliptic] [DecidableEq F]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    (t : (shortCurve a b).toAffine.Point) :
    (shortCurve a b).toAffine.FunctionField →ₐ[F] (shortCurve a b).toAffine.FunctionField := by
  let E := (shortCurve a b).toAffine
  let M := E.FunctionField
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  have : (shortCurve (algebraMap F M a) (algebraMap F M b)).IsElliptic :=
    isElliptic_map_shortCurve (algebraMap F M)
  let h := translatePoint_exists a b t
  let x := h.choose
  let y := h.choose_spec.choose
  let hp := h.choose_spec.choose_spec.choose
  have hspec := h.choose_spec.choose_spec.choose_spec
  have he := shortCurve_eval₂_eq_zero a b ((shortCurve_nonsingular_iff x y).mp hp)
  exact shortCurveHom (E₁ := E) (E₂ := E) x y hspec.2 he

lemma translateHom_gen (a b : F) [(shortCurve a b).IsElliptic] [DecidableEq F]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    [CharZero (shortCurve a b).toAffine.FunctionField]
    (t : (shortCurve a b).toAffine.Point) :
    pointMapAlg (translateHom a b t) a b (genPoint a b) = genPoint a b + constPoint a b t := by
  let h := translatePoint_exists a b t
  have hspec := h.choose_spec.choose_spec.choose_spec
  rw [hspec.1]
  unfold genPoint
  rw [pointMapAlg_some]
  refine (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨?_, ?_⟩
  · exact shortCurveHom_U _ _ hspec.2 _
  · exact shortCurveHom_V _ _ hspec.2 _

lemma translateHom_zero (a b : F) [(shortCurve a b).IsElliptic] [DecidableEq F]
    [DecidableEq (shortCurve a b).toAffine.FunctionField] :
    translateHom a b 0 = AlgHom.id F (shortCurve a b).toAffine.FunctionField := by
  have : CharZero (shortCurve a b).toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  have h := translateHom_gen a b 0
  rw [map_zero, add_zero] at h
  unfold genPoint at h
  rw [pointMapAlg_some, WeierstrassCurve.Affine.Point.some.injEq] at h
  exact ellFunc_algHom_ext _ _ h.1 h.2

lemma translateHom_comp (a b : F) [(shortCurve a b).IsElliptic] [DecidableEq F]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    (t₁ t₂ : (shortCurve a b).toAffine.Point) :
    (translateHom a b t₂).comp (translateHom a b t₁) = translateHom a b (t₁ + t₂) := by
  have : CharZero (shortCurve a b).toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  have : (shortCurve (algebraMap F (shortCurve a b).toAffine.FunctionField a)
      (algebraMap F (shortCurve a b).toAffine.FunctionField b)).IsElliptic :=
    isElliptic_map_shortCurve (algebraMap F _)
  have h : pointMapAlg ((translateHom a b t₂).comp (translateHom a b t₁)) a b (genPoint a b) =
      pointMapAlg (translateHom a b (t₁ + t₂)) a b (genPoint a b) := by
    rw [← pointMapAlg_comp, translateHom_gen, map_add, translateHom_gen,
      translateHom_gen, map_add]
    have hc : pointMapAlg (translateHom a b t₂) a b (constPoint a b t₁) = constPoint a b t₁ :=
      pointMapAlg_const (translateHom a b t₂) a b t₁
    rw [hc]
    abel
  unfold genPoint at h
  rw [pointMapAlg_some, pointMapAlg_some, WeierstrassCurve.Affine.Point.some.injEq] at h
  exact ellFunc_algHom_ext _ _ h.1 h.2

def translateAut (a b : F) [(shortCurve a b).IsElliptic] [DecidableEq F]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    (t : (shortCurve a b).toAffine.Point) :
    (shortCurve a b).toAffine.FunctionField ≃ₐ[F] (shortCurve a b).toAffine.FunctionField :=
  AlgEquiv.ofAlgHom (translateHom a b t) (translateHom a b (-t))
    (by rw [translateHom_comp, neg_add_cancel, translateHom_zero])
    (by rw [translateHom_comp, add_neg_cancel, translateHom_zero])

lemma translateAut_toAlgHom (a b : F) [(shortCurve a b).IsElliptic] [DecidableEq F]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    (t : (shortCurve a b).toAffine.Point) :
    (translateAut a b t).toAlgHom = translateHom a b t := rfl

lemma translateAut_symm (a b : F) [(shortCurve a b).IsElliptic] [DecidableEq F]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    (t : (shortCurve a b).toAffine.Point) :
    (translateAut a b t).symm = translateAut a b (-t) := by
  ext z
  rfl

lemma translateAut_zero (a b : F) [(shortCurve a b).IsElliptic] [DecidableEq F]
    [DecidableEq (shortCurve a b).toAffine.FunctionField] :
    translateAut a b 0 = AlgEquiv.refl := by
  ext z
  exact DFunLike.congr_fun (translateHom_zero a b) z

lemma translateAut_apply_apply (a b : F) [(shortCurve a b).IsElliptic] [DecidableEq F]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    (t₁ t₂ : (shortCurve a b).toAffine.Point)
    (z : (shortCurve a b).toAffine.FunctionField) :
    translateAut a b t₂ (translateAut a b t₁ z) = translateAut a b (t₁ + t₂) z :=
  DFunLike.congr_fun (translateHom_comp a b t₁ t₂) z

lemma translateAut_gen (a b : F) [(shortCurve a b).IsElliptic] [DecidableEq F]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    [CharZero (shortCurve a b).toAffine.FunctionField]
    (t : (shortCurve a b).toAffine.Point) :
    pointMapAlg (translateAut a b t).toAlgHom a b (genPoint a b) =
      genPoint a b + constPoint a b t :=
  translateHom_gen a b t

lemma translateAut_injective (a b : F) [(shortCurve a b).IsElliptic] [DecidableEq F]
    [DecidableEq (shortCurve a b).toAffine.FunctionField] :
    Function.Injective (translateAut a b) := by
  have : CharZero (shortCurve a b).toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  have : (shortCurve (algebraMap F (shortCurve a b).toAffine.FunctionField a)
      (algebraMap F (shortCurve a b).toAffine.FunctionField b)).IsElliptic :=
    isElliptic_map_shortCurve (algebraMap F _)
  intro t₁ t₂ h
  have hgen : genPoint a b + constPoint a b t₁ = genPoint a b + constPoint a b t₂ := by
    rw [← translateAut_gen a b t₁, ← translateAut_gen a b t₂, h]
  exact pointMap_injective (algebraMap F _) a b (add_left_cancel hgen)

lemma translateAut_invDeriv (a b : F) [(shortCurve a b).IsElliptic] [DecidableEq F]
    [DecidableEq (shortCurve a b).toAffine.FunctionField]
    (t : (shortCurve a b).toAffine.Point) (z : (shortCurve a b).toAffine.FunctionField) :
    invDeriv a b (translateAut a b t z) = translateAut a b t (invDeriv a b z) := by
  have : CharZero (shortCurve a b).toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  have : (shortCurve (algebraMap F (shortCurve a b).toAffine.FunctionField a)
      (algebraMap F (shortCurve a b).toAffine.FunctionField b)).IsElliptic :=
    isElliptic_map_shortCurve (algebraMap F _)
  let τ := translateAut a b t
  let D₁ : FieldDeriv F (shortCurve a b).toAffine.FunctionField :=
    { toFun := fun x => τ.symm (invDeriv a b (τ x))
      map_add' := fun x y => by rw [map_add, invDeriv_add, map_add]
      map_mul' := fun x y => by
        rw [map_mul, invDeriv_mul, map_add, map_mul, map_mul, τ.symm_apply_apply, τ.symm_apply_apply]
      map_const' := fun c => by rw [AlgEquiv.commutes, invDeriv_algebraMap, map_zero] }
  have h1 : HasDeriv (a := a) (b := b) (invFieldDeriv a b) 1 (genPoint a b + constPoint a b t) := by
    have h2 : HasDeriv (a := a) (b := b) (invFieldDeriv a b) 0 (constPoint a b t) :=
      hasDeriv_const (invFieldDeriv a b) t
    simpa only [add_zero] using hasDeriv_add (invFieldDeriv a b) hasDeriv_gen h2
  rw [← translateAut_gen a b t] at h1
  unfold genPoint at h1
  rw [pointMapAlg_some] at h1
  have hU : D₁.toFun (U (shortCurve a b).toAffine) =
      (invFieldDeriv a b).toFun (U (shortCurve a b).toAffine) := by
    change τ.symm (invDeriv a b (τ (U (shortCurve a b).toAffine))) =
      invDeriv a b (U (shortCurve a b).toAffine)
    have h1U : invDeriv a b (τ (U (shortCurve a b).toAffine)) =
        2 * τ (V (shortCurve a b).toAffine) := by
      have hu := h1.1
      simp only [invFieldDeriv, map_one, one_mul] at hu
      exact hu
    rw [h1U, map_mul, map_ofNat, τ.symm_apply_apply, invDeriv_U]
  have hV : D₁.toFun (V (shortCurve a b).toAffine) =
      (invFieldDeriv a b).toFun (V (shortCurve a b).toAffine) := by
    change τ.symm (invDeriv a b (τ (V (shortCurve a b).toAffine))) =
      invDeriv a b (V (shortCurve a b).toAffine)
    have h1V : invDeriv a b (τ (V (shortCurve a b).toAffine)) =
        3 * τ (U (shortCurve a b).toAffine) ^ 2 + algebraMap F _ a := by
      have hv := h1.2
      simp only [invFieldDeriv, map_one, one_mul] at hv
      exact hv
    rw [h1V, map_add, map_mul, map_pow, map_ofNat, τ.symm_apply_apply, AlgEquiv.commutes, invDeriv_V]
  have heq := FieldDeriv.eq_of_ellFunc D₁ (invFieldDeriv a b) hU hV z
  exact τ.symm_apply_eq.mp heq

end Translations

end PointMapAndDeriv
end Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent
