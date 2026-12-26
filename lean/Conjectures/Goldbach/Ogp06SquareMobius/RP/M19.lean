import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Smooth.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T35
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M01

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M19.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
-- Reopen Mathlib names before entering the local namespace.
open WeierstrassCurve
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Gamma0.Geometric.Family
section
noncomputable section
open Polynomial
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
def tnf {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R := ⟨a, b, b, 0, 0⟩
theorem tnf_Δ {R : Type*} [CommRing R] (a b : R) :
    (tnf a b).Δ = b ^ 3 * (36 * a * b - 8 * a ^ 2 * b + a ^ 3 - a ^ 4 - 27 * b - 16 * b ^ 2) := by
  simp [tnf, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring
theorem tnf_nonsingular_zero {K : Type*} [Field K] (a b : K) (h : (tnf a b).Δ ≠ 0) :
    (tnf a b).toAffine.Nonsingular 0 0 := by
  have hb : b ≠ 0 := by
    rintro rfl
    apply h
    rw [tnf_Δ]; simp
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨by simp [WeierstrassCurve.Affine.equation_iff, tnf], Or.inr ?_⟩
  simpa [tnf, WeierstrassCurve.Affine.polynomialY] using hb
def tnfOrigin {K : Type*} [Field K] (a b : K) (h : (tnf a b).Δ ≠ 0) : (tnf a b).toAffine.Point :=
  .some 0 0 (tnf_nonsingular_zero a b h)
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Geometric.Count.Transport
section
section
namespace RamanujanPeterssonGeneral
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] [DecidableEq K]
def vcX (C : VariableChange K) (x' : K) : K := (C.u : K) ^ 2 * x' + C.r
def vcY (C : VariableChange K) (x' y' : K) : K :=
  (C.u : K) ^ 3 * y' + (C.u : K) ^ 2 * C.s * x' + C.t
def vcXInv (C : VariableChange K) (X : K) : K := ((C.u⁻¹ : Kˣ) : K) ^ 2 * (X - C.r)
def vcYInv (C : VariableChange K) (X Y : K) : K :=
  ((C.u⁻¹ : Kˣ) : K) ^ 3 * (Y - C.t - (C.u : K) ^ 2 * C.s * vcXInv C X)
theorem vcX_vcXInv {C : VariableChange K} (X : K) : vcX C (vcXInv C X) = X := by
  have hu : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := C.u.mul_inv
  simp only [vcX, vcXInv]
  linear_combination (((C.u : K) * ((C.u⁻¹ : Kˣ) : K) + 1) * (X - C.r)) * hu
theorem vcY_vcYInv {C : VariableChange K} (X Y : K) :
    vcY C (vcXInv C X) (vcYInv C X Y) = Y := by
  have hu : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := C.u.mul_inv
  simp only [vcY, vcYInv]
  set a := (C.u : K) * ((C.u⁻¹ : Kˣ) : K)
  linear_combination ((a ^ 2 + a + 1) * (Y - C.t - (C.u : K) ^ 2 * C.s * vcXInv C X)) * hu
theorem nonsingular_variableChange_iff {C : VariableChange K} {W : WeierstrassCurve K}
    (x' y' : K) :
    (C • W).toAffine.Nonsingular x' y' ↔ W.toAffine.Nonsingular (vcX C x') (vcY C x' y') :=
  (variableChange_nonsingular W C x' y').symm
noncomputable def vcAddEquiv (C : VariableChange K) (W : WeierstrassCurve K) :
    W.toAffine.Point ≃+ (C • W).toAffine.Point :=
  (Point.addEquivVariableChange W C).symm
theorem addEquivVariableChange_some' (C : VariableChange K) (W : WeierstrassCurve K) (x' y' : K)
    (h : (C • W).toAffine.Nonsingular x' y') :
    Point.addEquivVariableChange W C (Point.some x' y' h) =
      Point.some (vcX C x') (vcY C x' y') ((nonsingular_variableChange_iff x' y').mp h) := by
  rw [Point.coe_addEquivVariableChange, Point.equivVariableChange_some]
  rfl
def OrdAt (W : WeierstrassCurve K) (N : ℕ) (x y : K) : Prop :=
  ∃ h : W.toAffine.Nonsingular x y, addOrderOf (Point.some x y h) = N
def MulAt (W : WeierstrassCurve K) (M : ℕ) (x y u v : K) : Prop :=
  ∃ (h : W.toAffine.Nonsingular x y) (h' : W.toAffine.Nonsingular u v),
    M • Point.some x y h = Point.some u v h'
theorem ordAt_smul (C : VariableChange K) (W : WeierstrassCurve K) (N : ℕ) (x' y' : K) :
    OrdAt (C • W) N x' y' ↔ OrdAt W N (vcX C x') (vcY C x' y') := by
  constructor
  · rintro ⟨h, ho⟩
    refine ⟨(nonsingular_variableChange_iff x' y').mp h, ?_⟩
    rw [← ho, ← addOrderOf_injective (Point.addEquivVariableChange W C).toAddMonoidHom
      (Point.addEquivVariableChange W C).injective (Point.some x' y' h)]
    exact congrArg addOrderOf (addEquivVariableChange_some' C W x' y' h).symm
  · rintro ⟨h, ho⟩
    have h' := (nonsingular_variableChange_iff x' y').mpr h
    refine ⟨h', ?_⟩
    rw [← ho, ← addOrderOf_injective (Point.addEquivVariableChange W C).toAddMonoidHom
      (Point.addEquivVariableChange W C).injective (Point.some x' y' h')]
    exact congrArg addOrderOf (by show Point.addEquivVariableChange W C _ = _; exact addEquivVariableChange_some' C W x' y' h')
theorem mulAt_smul (C : VariableChange K) (W : WeierstrassCurve K) (M : ℕ) (x' y' u v : K) :
    MulAt (C • W) M x' y' u v ↔
      MulAt W M (vcX C x') (vcY C x' y') (vcX C u) (vcY C u v) := by
  constructor
  · rintro ⟨h, h', hm⟩
    refine ⟨(nonsingular_variableChange_iff x' y').mp h,
      (nonsingular_variableChange_iff u v).mp h', ?_⟩
    have := congrArg (Point.addEquivVariableChange W C) hm
    rw [map_nsmul, addEquivVariableChange_some', addEquivVariableChange_some'] at this
    exact this
  · rintro ⟨h, h', hm⟩
    have g := (nonsingular_variableChange_iff x' y').mpr h
    have g' := (nonsingular_variableChange_iff u v).mpr h'
    refine ⟨g, g', (Point.addEquivVariableChange W C).injective ?_⟩
    rw [map_nsmul, addEquivVariableChange_some', addEquivVariableChange_some']
    exact hm
end RamanujanPeterssonGeneral
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm
section
section
namespace WeierstrassCurve
variable {R : Type*} [CommRing R]
def tateNormalForm (a b : R) : WeierstrassCurve R where
  a₁ := a
  a₂ := b
  a₃ := b
  a₄ := 0
  a₆ := 0
variable (a b : R)
@[simp] theorem tateNormalForm_a₁ : (tateNormalForm a b).a₁ = a := (rfl)
@[simp] theorem tateNormalForm_a₂ : (tateNormalForm a b).a₂ = b := (rfl)
@[simp] theorem tateNormalForm_a₃ : (tateNormalForm a b).a₃ = b := (rfl)
@[simp] theorem tateNormalForm_a₄ : (tateNormalForm a b).a₄ = 0 := (rfl)
@[simp] theorem tateNormalForm_a₆ : (tateNormalForm a b).a₆ = 0 := (rfl)
@[simp]
theorem tateNormalForm_b₂ : (tateNormalForm a b).b₂ = a ^ 2 + 4 * b := by
  simp [b₂, sq]
@[simp]
theorem tateNormalForm_b₄ : (tateNormalForm a b).b₄ = a * b := by
  simp [b₄]
@[simp]
theorem tateNormalForm_b₆ : (tateNormalForm a b).b₆ = b ^ 2 := by
  simp [b₆, sq]
@[simp]
theorem tateNormalForm_b₈ : (tateNormalForm a b).b₈ = b ^ 3 := by
  simp only [b₈, tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃, tateNormalForm_a₄,
    tateNormalForm_a₆]
  ring
theorem tateNormalForm_Δ :
    (tateNormalForm a b).Δ =
      b ^ 3 * (a ^ 3 - a ^ 4 - 8 * a ^ 2 * b + 36 * a * b - 16 * b ^ 2 - 27 * b) := by
  rw [Δ, tateNormalForm_b₂, tateNormalForm_b₄, tateNormalForm_b₆, tateNormalForm_b₈]
  ring
theorem isUnit_of_isUnit_tateNormalForm_Δ {a b : R} (h : IsUnit (tateNormalForm a b).Δ) :
    IsUnit b := by
  rw [tateNormalForm_Δ] at h
  exact (isUnit_pow_iff three_ne_zero).mp (isUnit_of_mul_isUnit_left h)
theorem equation_tateNormalForm_zero : (tateNormalForm a b).toAffine.Equation 0 0 :=
  Affine.equation_zero.mpr (tateNormalForm_a₆ a b)
@[simp]
theorem map_tateNormalForm {A : Type*} [CommRing A] (φ : R →+* A) :
    (tateNormalForm a b).map φ = tateNormalForm (φ a) (φ b) := by
  ext <;> simp
variable (W : WeierstrassCurve R)
@[simp]
theorem evalEval_ψ₂_tateNormalForm_zero : (tateNormalForm a b).ψ₂.evalEval 0 0 = b := by
  simp [ψ₂]
@[simp]
theorem eval_Ψ₃_tateNormalForm_zero : (tateNormalForm a b).Ψ₃.eval 0 = b ^ 3 := by
  simp [eval_Ψ₃]
variable {W} {x y : R}
variable (hψ₂ : IsUnit (W.ψ₂.evalEval x y)) (hΨ₃ : IsUnit (W.Ψ₃.eval x))
noncomputable def toTateNormalForm : VariableChange R where
  u := (hΨ₃.unit * hψ₂.unit⁻¹ ^ 3)⁻¹
  r := x
  s := (W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) * ↑hψ₂.unit⁻¹
  t := y
@[simp]
theorem toTateNormalForm_u : (toTateNormalForm hψ₂ hΨ₃).u = (hΨ₃.unit * hψ₂.unit⁻¹ ^ 3)⁻¹ :=
  (rfl)
@[simp] theorem toTateNormalForm_r : (toTateNormalForm hψ₂ hΨ₃).r = x := (rfl)
@[simp]
theorem toTateNormalForm_s : (toTateNormalForm hψ₂ hΨ₃).s =
    (W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) * ↑hψ₂.unit⁻¹ :=
  (rfl)
@[simp] theorem toTateNormalForm_t : (toTateNormalForm hψ₂ hΨ₃).t = y := (rfl)
theorem toTateNormalForm_smul (h : W.toAffine.Equation x y) :
    toTateNormalForm hψ₂ hΨ₃ • W =
      tateNormalForm (W.Ψ₃.eval x * ↑hψ₂.unit⁻¹ ^ 3 * (W.a₁ + 2 * (toTateNormalForm hψ₂ hΨ₃).s))
        (W.Ψ₃.eval x ^ 3 * ↑hψ₂.unit⁻¹ ^ 8) := by
  have hψ : (2 * y + W.a₁ * x + W.a₃) * ↑hψ₂.unit⁻¹ = 1 := by
    rw [← Affine.evalEval_polynomialY, ← ψ₂]
    exact hψ₂.mul_val_inv
  have hs : (toTateNormalForm hψ₂ hΨ₃).s * (2 * y + W.a₁ * x + W.a₃) =
      W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2 := by
    rw [toTateNormalForm_s]
    linear_combination (W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) * hψ
  have hm := a₂_mul_ψ₂_sq_eq_eval_Ψ₃ h hs
  have hu : (↑(toTateNormalForm hψ₂ hΨ₃).u⁻¹ : R) = W.Ψ₃.eval x * ↑hψ₂.unit⁻¹ ^ 3 := by
    simp
  rw [Affine.equation_iff] at h
  ext
  · rw [variableChange_a₁, hu, tateNormalForm_a₁]
  ·
    rw [variableChange_a₂, hu, tateNormalForm_a₂, toTateNormalForm_r]
    linear_combination (-W.Ψ₃.eval x ^ 2 * ↑hψ₂.unit⁻¹ ^ 6 *
      (W.a₂ - (toTateNormalForm hψ₂ hΨ₃).s * W.a₁ + 3 * x - (toTateNormalForm hψ₂ hΨ₃).s ^ 2) *
      (1 + (2 * y + W.a₁ * x + W.a₃) * ↑hψ₂.unit⁻¹)) * hψ +
      W.Ψ₃.eval x ^ 2 * ↑hψ₂.unit⁻¹ ^ 8 * hm
  · rw [variableChange_a₃, hu, tateNormalForm_a₃, toTateNormalForm_r, toTateNormalForm_t]
    linear_combination W.Ψ₃.eval x ^ 3 * ↑hψ₂.unit⁻¹ ^ 8 * hψ
  · rw [variableChange_a₄, hu, tateNormalForm_a₄, toTateNormalForm_r, toTateNormalForm_t]
    linear_combination -(W.Ψ₃.eval x * ↑hψ₂.unit⁻¹ ^ 3) ^ 4 * hs
  · rw [variableChange_a₆, hu, tateNormalForm_a₆, toTateNormalForm_r, toTateNormalForm_t]
    linear_combination -(W.Ψ₃.eval x * ↑hψ₂.unit⁻¹ ^ 3) ^ 6 * h
theorem eq_toTateNormalForm {C : VariableChange R} (hr : C.r = x) (ht : C.t = y) {a b : R}
    (hC : C • W = tateNormalForm a b) : C = toTateNormalForm hψ₂ hΨ₃ := by
  have h₂ : (C • W).a₂ = (C • W).a₃ := by simp [hC]
  have h₄ : (C • W).a₄ = 0 := by simp [hC]
  have h₆ : (C • W).a₆ = 0 := by simp [hC]
  have hw : IsUnit (↑C.u⁻¹ : R) := Units.isUnit _
  rw [variableChange_a₂, variableChange_a₃, hr, ht] at h₂
  rw [variableChange_a₄, hr, ht, (hw.pow 4).mul_right_eq_zero] at h₄
  rw [variableChange_a₆, hr, ht, (hw.pow 6).mul_right_eq_zero] at h₆
  have h : W.toAffine.Equation x y := by
    rw [Affine.equation_iff]
    linear_combination -h₆
  have hs : C.s * (2 * y + W.a₁ * x + W.a₃) = W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2 := by
    linear_combination -h₄
  have hψ : (2 * y + W.a₁ * x + W.a₃) * ↑hψ₂.unit⁻¹ = 1 := by
    rw [← Affine.evalEval_polynomialY, ← ψ₂]
    exact hψ₂.mul_val_inv
  have hmw : W.a₂ - C.s * W.a₁ + 3 * x - C.s ^ 2 = ↑C.u⁻¹ * (2 * y + W.a₁ * x + W.a₃) :=
    (hw.pow 2).mul_left_cancel (by linear_combination h₂)
  have hΨ : W.Ψ₃.eval x = ↑C.u⁻¹ * (2 * y + W.a₁ * x + W.a₃) ^ 3 := by
    rw [← a₂_mul_ψ₂_sq_eq_eval_Ψ₃ h hs, hmw]
    ring
  ext : 1
  ·
    rw [toTateNormalForm_u, eq_inv_iff_mul_eq_one, Units.ext_iff]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one]
    linear_combination (2 * y + W.a₁ * x + W.a₃) ^ 3 * ↑hψ₂.unit⁻¹ ^ 3 * C.u.inv_mul +
      ↑C.u * ↑hψ₂.unit⁻¹ ^ 3 * hΨ + ((2 * y + W.a₁ * x + W.a₃) ^ 2 * ↑hψ₂.unit⁻¹ ^ 2 +
        (2 * y + W.a₁ * x + W.a₃) * ↑hψ₂.unit⁻¹ + 1) * hψ
  · rw [toTateNormalForm_r, hr]
  · rw [toTateNormalForm_s, ← hs]
    linear_combination -C.s * hψ
  · rw [toTateNormalForm_t, ht]
include hψ₂ hΨ₃ in
theorem existsUnique_variableChange_tateNormalForm (h : W.toAffine.Equation x y) :
    ∃! C : VariableChange R, C.r = x ∧ C.t = y ∧ ∃ a b : R, C • W = tateNormalForm a b :=
  ⟨toTateNormalForm hψ₂ hΨ₃,
    ⟨toTateNormalForm_r .., toTateNormalForm_t .., _, _, toTateNormalForm_smul hψ₂ hΨ₃ h⟩,
    fun _ ⟨hr, ht, _, _, hC⟩ ↦ eq_toTateNormalForm hψ₂ hΨ₃ hr ht hC⟩
theorem exists_variableChange_tateNormalForm_iff [W.IsElliptic] :
    (∃ C : VariableChange R, C.r = x ∧ C.t = y ∧ ∃ a b : R, C • W = tateNormalForm a b) ↔
      W.toAffine.Equation x y ∧ IsUnit (W.ψ₂.evalEval x y) ∧ IsUnit (W.Ψ₃.eval x) := by
  refine ⟨fun ⟨C, hr, ht, a, b, hC⟩ ↦ ?_, fun ⟨h, hψ₂, hΨ₃⟩ ↦
    (existsUnique_variableChange_tateNormalForm hψ₂ hΨ₃ h).exists⟩
  have hb : IsUnit b := isUnit_of_isUnit_tateNormalForm_Δ (hC ▸ (C • W).isUnit_Δ)
  have h₃ : (C • W).a₃ = b := by simp [hC]
  have h₆ : (C • W).a₆ = 0 := by simp [hC]
  have h₈ : (C • W).b₈ = b ^ 3 := by simp [hC]
  have hw : IsUnit (↑C.u⁻¹ : R) := Units.isUnit _
  rw [variableChange_a₃, hr, ht] at h₃
  rw [variableChange_a₆, hr, ht, (hw.pow 6).mul_right_eq_zero] at h₆
  rw [variableChange_b₈_eq_eval_Ψ₃, hr] at h₈
  refine ⟨?_, ?_, isUnit_of_mul_isUnit_right (h₈ ▸ hb.pow 3)⟩
  · rw [Affine.equation_iff]
    linear_combination -h₆
  ·
    rw [ψ₂, Affine.evalEval_polynomialY]
    convert isUnit_of_mul_isUnit_right (h₃ ▸ hb) using 1
    ring
theorem toTateNormalForm_map {A : Type*} [CommRing A] (φ : R →+* A) :
    (toTateNormalForm hψ₂ hΨ₃).map φ =
      toTateNormalForm (W := W.map φ) (x := φ x) (y := φ y)
        (by rw [map_ψ₂, Polynomial.map_mapRingHom_evalEval]; exact hψ₂.map φ)
        (by rw [map_Ψ₃, Polynomial.eval_map_apply]; exact hΨ₃.map φ) := by
  generalize_proofs hψ₂' hΨ₃'
  have e₂ : Units.map φ hψ₂.unit = hψ₂'.unit :=
    Units.ext <| by simp [map_ψ₂, Polynomial.map_mapRingHom_evalEval]
  have e₃ : Units.map φ hΨ₃.unit = hΨ₃'.unit := Units.ext <| by simp [map_Ψ₃]
  ext : 1
  · simp only [VariableChange.map, toTateNormalForm_u, map_inv, map_mul, map_pow, e₂, e₃]
  · rfl
  · simp only [VariableChange.map, toTateNormalForm_s, ← e₂, Units.coe_map_inv,
      map_add, map_sub, map_mul, map_pow, map_ofNat, map_a₁, map_a₂, map_a₄]
    try rfl
  · rfl
namespace UniversalTate
open MvPolynomial (X)
noncomputable abbrev polyCurve : WeierstrassCurve (MvPolynomial (Fin 2) ℤ) :=
  tateNormalForm (X 0) (X 1)
abbrev Ring : Type := Localization.Away polyCurve.Δ
instance : Algebra.Smooth ℤ Ring :=
  haveI : Algebra.Smooth ℤ (MvPolynomial (Fin 2) ℤ) := ⟨inferInstance, inferInstance⟩
  haveI : Algebra.Smooth (MvPolynomial (Fin 2) ℤ) Ring :=
    Algebra.Smooth.of_isLocalization_Away polyCurve.Δ
  Algebra.Smooth.comp ℤ (MvPolynomial (Fin 2) ℤ) Ring
noncomputable abbrev curve : WeierstrassCurve Ring :=
  polyCurve.baseChange Ring
instance : curve.IsElliptic where
  isUnit := by
    simpa only [baseChange, map_Δ] using IsLocalization.Away.algebraMap_isUnit polyCurve.Δ
theorem Ring.ringHom_ext {S : Type*} [Semiring S] {f g : Ring →+* S}
    (h₀ : f (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 0)) =
      g (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 0)))
    (h₁ : f (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 1)) =
      g (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 1))) : f = g :=
  IsLocalization.ringHom_ext (.powers polyCurve.Δ) <|
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) <| Fin.forall_fin_two.mpr
      ⟨by simpa only [RingHom.comp_apply] using h₀, by simpa only [RingHom.comp_apply] using h₁⟩
variable {a b}
theorem map_polyCurve (a b : R) :
    polyCurve.map (MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b]) = tateNormalForm a b := by
  simp [polyCurve]
noncomputable def lift (h : IsUnit (tateNormalForm a b).Δ) : Ring →+* R :=
  IsLocalization.Away.lift polyCurve.Δ
    (g := MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b]) <| by
    rwa [← map_Δ, map_polyCurve]
theorem lift_comp_algebraMap (h : IsUnit (tateNormalForm a b).Δ) :
    (lift h).comp (algebraMap (MvPolynomial (Fin 2) ℤ) Ring) =
      MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b] :=
  IsLocalization.Away.lift_comp ..
theorem lift_algebraMap (h : IsUnit (tateNormalForm a b).Δ) (p : MvPolynomial (Fin 2) ℤ) :
    lift h (algebraMap (MvPolynomial (Fin 2) ℤ) Ring p) =
      MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b] p :=
  IsLocalization.Away.lift_eq ..
@[simp]
theorem lift_algebraMap_X_zero (h : IsUnit (tateNormalForm a b).Δ) :
    lift h (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 0)) = a := by
  simp [lift]
@[simp]
theorem lift_algebraMap_X_one (h : IsUnit (tateNormalForm a b).Δ) :
    lift h (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 1)) = b := by
  simp [lift]
@[simp]
theorem map_lift (h : IsUnit (tateNormalForm a b).Δ) : curve.map (lift h) = tateNormalForm a b := by
  simp [baseChange]
theorem comp_lift {S : Type*} [CommRing S] (φ : R →+* S) (h : IsUnit (tateNormalForm a b).Δ) :
    φ.comp (lift h) = lift (a := φ a) (b := φ b)
      (by rw [← map_tateNormalForm, map_Δ]; exact h.map φ) := by
  apply Ring.ringHom_ext <;> simp
theorem eq_lift (h : IsUnit (tateNormalForm a b).Δ) {f : Ring →+* R}
    (hf : curve.map f = tateNormalForm a b) : f = lift h := by
  have h₁ := congr_arg a₁ hf
  have h₃ := congr_arg a₃ hf
  simp only [baseChange, map_map, map_a₁, map_a₃, tateNormalForm_a₁, tateNormalForm_a₃] at h₁ h₃
  apply Ring.ringHom_ext
  · simpa using h₁
  · simpa using h₃
universe u
noncomputable def curveULift : WeierstrassCurve (ULift.{u} Ring) :=
  tateNormalForm (.up (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 0)))
    (.up (algebraMap (MvPolynomial (Fin 2) ℤ) Ring (X 1)))
theorem curveULift_eq :
    curveULift.{u} = curve.map (ULift.ringEquiv.symm : Ring ≃+* ULift.{u} Ring).toRingHom := by
  simp only [curve, polyCurve, baseChange, map_tateNormalForm]
  rfl
theorem curveULift_eq_tateNormalForm :
    curveULift.{u} = tateNormalForm curveULift.a₁ curveULift.a₃ :=
  (rfl)
@[simp]
theorem curveULift_a₁ : curveULift.{u}.a₁ = .up curve.a₁ :=
  (rfl)
@[simp]
theorem curveULift_a₃ : curveULift.{u}.a₃ = .up curve.a₃ :=
  (rfl)
theorem equation_curveULift_zero : curveULift.{u}.toAffine.Equation 0 0 := by
  rw [curveULift_eq_tateNormalForm]
  exact equation_tateNormalForm_zero _ _
@[simp]
theorem map_curveULift {S : Type*} [CommRing S] (φ : ULift.{u} Ring →+* S) :
    curveULift.map φ = tateNormalForm (φ curveULift.a₁) (φ curveULift.a₃) := by
  simp [curveULift]
instance : curveULift.{u}.IsElliptic := by
  rw [curveULift_eq]
  infer_instance
end UniversalTate
end WeierstrassCurve
end
end

-- RamanujanPetersson.Gamma0.Geometric.Count.Units
section
section
namespace RamanujanPeterssonGeneral
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] [DecidableEq K]
theorem ψ₂_ne_zero_of_ordAt (W : WeierstrassCurve K) {n : ℕ} (hn : 2 < n) {x y : K}
    (h : OrdAt W n x y) : W.ψ₂.evalEval x y ≠ 0 := by
  obtain ⟨hns, ho⟩ := h
  intro h0
  have := (addOrderOf_eq_two_iff_evalEval_ψ₂_eq_zero W hns).mpr h0
  omega
theorem Ψ₃_ne_zero_of_ordAt (W : WeierstrassCurve K) {n : ℕ} (hn : 3 < n) {x y : K}
    (h : OrdAt W n x y) : W.Ψ₃.eval x ≠ 0 := by
  obtain ⟨hns, ho⟩ := h
  intro h0
  have h1 : (W.ΨSq 3).eval x = 0 := by
    rw [ΨSq_three]; simp [h0]
  have h2 := (eval_ΨSq_eq_zero_iff_zsmul_eq_zero W hns 3).mp h1
  have h3 : (3 : ℕ) • Point.some x y hns = 0 := by
    have := (zsmul_fromAffine_eq_zero_iff (E := W) (P := Point.some x y hns) (n := 3)).mp
    exact this (by exact_mod_cast h2)
  have := addOrderOf_dvd_of_nsmul_eq_zero h3
  rw [ho] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega
theorem isUnit_of_ordAt (W : WeierstrassCurve K) {n : ℕ} (hn : 3 < n) {x y : K}
    (h : OrdAt W n x y) :
    IsUnit (W.ψ₂.evalEval x y) ∧ IsUnit (W.Ψ₃.eval x) :=
  ⟨(ψ₂_ne_zero_of_ordAt W (by omega) h).isUnit, (Ψ₃_ne_zero_of_ordAt W hn h).isUnit⟩
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Geometric.Count.Bij
section
section
namespace RamanujanPeterssonGeneral
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] [DecidableEq K]
theorem tnf_eq_tateNormalForm (a b : K) : tnf a b = tateNormalForm a b := by
  ext <;> simp [tnf]
theorem ordAt_inv_smul (C : VariableChange K) (V : WeierstrassCurve K) (N : ℕ) (x y : K) :
    OrdAt V N x y ↔ OrdAt (C⁻¹ • V) N (vcX C x) (vcY C x y) := by
  rw [← ordAt_smul, smul_inv_smul]
theorem mulAt_inv_smul (C : VariableChange K) (V : WeierstrassCurve K) (M : ℕ) (x y u v : K) :
    MulAt V M x y u v ↔ MulAt (C⁻¹ • V) M (vcX C x) (vcY C x y) (vcX C u) (vcY C u v) := by
  rw [← mulAt_smul, smul_inv_smul]
theorem mulAt_unique {W : WeierstrassCurve K} {M : ℕ} {x y u v u' v' : K}
    (h : MulAt W M x y u v) (h' : MulAt W M x y u' v') : u = u' ∧ v = v' := by
  obtain ⟨a, b, e⟩ := h
  obtain ⟨a', b', e'⟩ := h'
  have := e.symm.trans e'
  simpa using this
theorem ordAt_of_mulAt {W : WeierstrassCurve K} {N₀ M : ℕ} (hM : M ≠ 0) {x y u v : K}
    (h : OrdAt W (N₀ * M) x y) (hm : MulAt W M x y u v) : OrdAt W N₀ u v := by
  obtain ⟨hns, ho⟩ := h
  obtain ⟨_, hns', e⟩ := hm
  refine ⟨hns', ?_⟩
  rw [← e, addOrderOf_nsmul_of_dvd hM (by rw [ho]; exact Dvd.intro_left _ rfl), ho]
  exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hM)
theorem exists_mulAt {W : WeierstrassCurve K} {N₀ M : ℕ} (hM : M ≠ 0) (h1 : 1 < N₀) {x y : K}
    (h : OrdAt W (N₀ * M) x y) : ∃ u v, MulAt W M x y u v := by
  obtain ⟨hns, ho⟩ := h
  cases hQ : M • Point.some x y hns with
  | zero =>
    have h0 := addOrderOf_nsmul_of_dvd (x := Point.some x y hns) hM
      (by rw [ho]; exact Dvd.intro_left _ rfl)
    rw [hQ, ← Point.zero_def, addOrderOf_zero, ho, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hM)] at h0
    omega
  | some u v hq => exact ⟨u, v, hns, hq, hQ⟩
variable {T : Type*}
def Dom (E : T → WeierstrassCurve K) (N M : ℕ) (d : VariableChange K × T × K × K) : Prop :=
  OrdAt (E d.2.1) N d.2.2.1 d.2.2.2 ∧ MulAt (E d.2.1) M d.2.2.1 d.2.2.2 0 0
def Tgt (N : ℕ) (z : WeierstrassCurve K × K × K) : Prop :=
  z.1.Δ ≠ 0 ∧ OrdAt z.1 N z.2.1 z.2.2
def Phi (E : T → WeierstrassCurve K) (d : VariableChange K × T × K × K) :
    WeierstrassCurve K × K × K :=
  (d.1⁻¹ • E d.2.1, vcX d.1 d.2.2.1, vcY d.1 d.2.2.1 d.2.2.2)
theorem Phi_tgt (E : T → WeierstrassCurve K) (hΔ : ∀ t, (E t).Δ ≠ 0) (N M : ℕ)
    {d : VariableChange K × T × K × K} (hd : Dom E N M d) : Tgt N (Phi E d) := by
  refine ⟨?_, (ordAt_inv_smul d.1 _ N _ _).mp hd.1⟩
  show (d.1⁻¹ • E d.2.1).Δ ≠ 0
  rw [variableChange_Δ]
  exact mul_ne_zero (pow_ne_zero _ (by simp)) (hΔ _)
variable {N₀ M N : ℕ}
theorem Phi_inj (E : T → WeierstrassCurve K) (hE : ∀ t, ∃ a b, E t = tnf a b)
    (hinj : ∀ t t', E t = E t' → OrdAt (E t) N₀ 0 0 → t = t')
    (h3 : 3 < N₀) (hM : M ≠ 0) (hN : N = N₀ * M)
    {d d' : VariableChange K × T × K × K} (hd : Dom E N M d) (hd' : Dom E N M d')
    (h : Phi E d = Phi E d') : d = d' := by
  obtain ⟨C, t, x, y⟩ := d
  obtain ⟨C', t', x', y'⟩ := d'
  simp only [Phi, Prod.mk.injEq] at h
  obtain ⟨hW, hx, hy⟩ := h
  obtain ⟨ho, hm⟩ := hd
  obtain ⟨ho', hm'⟩ := hd'
  simp only at ho hm ho' hm'
  subst hN
  have hm1 := (mulAt_inv_smul C _ M _ _ _ _).mp hm
  have hm2 := (mulAt_inv_smul C' _ M _ _ _ _).mp hm'
  rw [← hW, ← hx, ← hy] at hm2
  have hr0 : vcX C 0 = C.r := by simp [vcX]
  have ht0 : vcY C 0 0 = C.t := by simp [vcY]
  have hr0' : vcX C' 0 = C'.r := by simp [vcX]
  have ht0' : vcY C' 0 0 = C'.t := by simp [vcY]
  rw [hr0, ht0] at hm1
  rw [hr0', ht0'] at hm2
  obtain ⟨hrr, htt⟩ := mulAt_unique hm1 hm2
  have ho1 := (ordAt_inv_smul C _ _ _ _).mp ho
  have hQ : OrdAt (C⁻¹ • E t) N₀ C.r C.t := ordAt_of_mulAt hM ho1 hm1
  obtain ⟨hψ₂, hΨ₃⟩ := isUnit_of_ordAt _ h3 hQ
  obtain ⟨a, b, hab⟩ := hE t
  obtain ⟨a', b', hab'⟩ := hE t'
  have hC : C • (C⁻¹ • E t) = tateNormalForm a b := by rw [smul_inv_smul, hab, tnf_eq_tateNormalForm]
  have hC' : C' • (C⁻¹ • E t) = tateNormalForm a' b' := by
    rw [hW, smul_inv_smul, hab', tnf_eq_tateNormalForm]
  have e1 := eq_toTateNormalForm hψ₂ hΨ₃ rfl rfl hC
  have e2 := eq_toTateNormalForm hψ₂ hΨ₃ hrr.symm htt.symm hC'
  have hCC : C = C' := e1.trans e2.symm
  subst hCC
  have hEt : E t = E t' := by
    rw [← smul_inv_smul C (E t), hW, smul_inv_smul]
  have ht : t = t' := by
    refine hinj t t' hEt ?_
    exact (ordAt_inv_smul C (E t) N₀ 0 0).mpr (by rw [hr0, ht0]; exact hQ)
  subst ht
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hx2 : x = x' := by
    simp only [vcX] at hx
    have : (C.u : K) ^ 2 * (x - x') = 0 := by linear_combination hx
    have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hu)
    exact sub_eq_zero.mp this
  subst hx2
  have hy2 : y = y' := by
    simp only [vcY] at hy
    have : (C.u : K) ^ 3 * (y - y') = 0 := by linear_combination hy
    have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hu)
    exact sub_eq_zero.mp this
  subst hy2
  rfl
theorem Phi_surj (E : T → WeierstrassCurve K) (hE : ∀ t, ∃ a b, E t = tnf a b)
    (hsurj : ∀ a b, (tnf a b).Δ ≠ 0 → OrdAt (tnf a b) N₀ 0 0 → ∃ t, E t = tnf a b)
    (h3 : 3 < N₀) (hM : M ≠ 0) (hN : N = N₀ * M)
    {z : WeierstrassCurve K × K × K} (hz : Tgt N z) : ∃ d, Dom E N M d ∧ Phi E d = z := by
  obtain ⟨W, X, Y⟩ := z
  obtain ⟨hΔ, ho⟩ := hz
  simp only at hΔ ho
  subst hN
  obtain ⟨xq, yq, hm⟩ := exists_mulAt hM (by omega) ho
  have hQ := ordAt_of_mulAt hM ho hm
  obtain ⟨hψ₂, hΨ₃⟩ := isUnit_of_ordAt _ h3 hQ
  have hns : W.toAffine.Nonsingular xq yq := hQ.1
  set C := toTateNormalForm hψ₂ hΨ₃ with hCdef
  have hC := toTateNormalForm_smul hψ₂ hΨ₃ hns.1
  rw [← hCdef] at hC
  set a := W.Ψ₃.eval xq * ↑hψ₂.unit⁻¹ ^ 3 * (W.a₁ + 2 * C.s)
  set b := W.Ψ₃.eval xq ^ 3 * ↑hψ₂.unit⁻¹ ^ 8
  have hCt : C • W = tnf a b := by rw [tnf_eq_tateNormalForm]; exact hC
  have hr : C.r = xq := toTateNormalForm_r hψ₂ hΨ₃
  have ht : C.t = yq := toTateNormalForm_t hψ₂ hΨ₃
  have hΔ' : (tnf a b).Δ ≠ 0 := by
    have : (tnf a b) = C • W := hCt.symm
    rw [this, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) hΔ
  have hQ0 : OrdAt (tnf a b) N₀ 0 0 := by
    have : tnf a b = C • W := hCt.symm
    rw [this, ordAt_smul]
    have h1 : vcX C 0 = xq := by simp [vcX, hr]
    have h2 : vcY C 0 0 = yq := by simp [vcY, ht]
    rw [h1, h2]; exact hQ
  obtain ⟨t, hEt⟩ := hsurj a b hΔ' hQ0
  have hEt' : E t = C • W := by rw [hEt]; exact hCt.symm
  have hX : vcX C (vcXInv C X) = X := vcX_vcXInv X
  have hY : vcY C (vcXInv C X) (vcYInv C X Y) = Y := vcY_vcYInv X Y
  refine ⟨(C, t, vcXInv C X, vcYInv C X Y), ⟨?_, ?_⟩, ?_⟩
  · show OrdAt (E t) (N₀ * M) _ _
    rw [hEt', ordAt_smul, hX, hY]; exact ho
  · show MulAt (E t) M _ _ 0 0
    rw [hEt', mulAt_smul, hX, hY]
    have h1 : vcX C 0 = xq := by simp [vcX, hr]
    have h2 : vcY C 0 0 = yq := by simp [vcY, ht]
    rw [h1, h2]; exact hm
  · simp only [Phi, hEt', inv_smul_smul, hX, hY]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Geometric.Count.Sum
section
section
namespace RamanujanPeterssonGeneral
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson
variable {K : Type*} [Field K] [DecidableEq K]
def coeffsOfCurve (W : WeierstrassCurve K) : Fin 5 → K := ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]
theorem weierstrassOfCoeffs_coeffsOfCurve (W : WeierstrassCurve K) :
    weierstrassOfCoeffs (coeffsOfCurve W) = W := by
  cases W; rfl
theorem coeffsOfCurve_weierstrassOfCoeffs (a : Fin 5 → K) :
    coeffsOfCurve (weierstrassOfCoeffs a) = a := by
  funext i; fin_cases i <;> rfl
def variableChangeEquiv : VariableChange K ≃ Kˣ × K × K × K where
  toFun C := (C.u, C.r, C.s, C.t)
  invFun z := ⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩
  left_inv C := by cases C; rfl
  right_inv z := rfl
noncomputable instance [Fintype K] : Fintype (VariableChange K) :=
  Fintype.ofEquiv _ variableChangeEquiv.symm
theorem card_variableChange [Fintype K] :
    Fintype.card (VariableChange K) = variableChangeCard (Fintype.card K) := by
  rw [Fintype.card_congr variableChangeEquiv]
  simp [variableChangeCard, Fintype.card_prod, Fintype.card_units, pow_succ, mul_assoc]
theorem natCard_point_pred (W : WeierstrassCurve K) (Pr : W.toAffine.Point → Prop)
    (hPr : ∀ P, Pr P → P ≠ 0) :
    Nat.card {P : W.toAffine.Point // Pr P} =
      Nat.card {xy : K × K // ∃ h : W.toAffine.Nonsingular xy.1 xy.2, Pr (Point.some xy.1 xy.2 h)} := by
  symm
  refine Nat.card_eq_of_bijective
    (fun xy => ⟨Point.some xy.1.1 xy.1.2 xy.2.choose, xy.2.choose_spec⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨x, y⟩, h⟩ ⟨⟨x', y'⟩, h'⟩ e
    simp only [Subtype.mk.injEq, Point.some.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl
  · rintro ⟨P, hP⟩
    cases P with
    | zero => exact absurd rfl (hPr _ hP)
    | some x y h => exact ⟨⟨(x, y), h, hP⟩, rfl⟩
variable {T : Type*} {N₀ M N : ℕ}
open Classical in
theorem sum_coords [Fintype K] [Fintype T] (E : T → WeierstrassCurve K)
    (hΔ : ∀ t, (E t).Δ ≠ 0) (hE : ∀ t, ∃ a b, E t = tnf a b)
    (hinj : ∀ t t', E t = E t' → OrdAt (E t) N₀ 0 0 → t = t')
    (hsurj : ∀ a b, (tnf a b).Δ ≠ 0 → OrdAt (tnf a b) N₀ 0 0 → ∃ t, E t = tnf a b)
    (h3 : 3 < N₀) (hM : M ≠ 0) (hN : N = N₀ * M)
    (G : WeierstrassCurve K → ℤ)
    (hG : ∀ (C : VariableChange K) (W : WeierstrassCurve K), W.Δ ≠ 0 → G (C • W) = G W) :
    ∑ a : Fin 5 → K, (if (weierstrassOfCoeffs a).Δ ≠ 0 then G (weierstrassOfCoeffs a) *
        ((Finset.univ.filter fun xy : K × K => OrdAt (weierstrassOfCoeffs a) N xy.1 xy.2).card : ℤ)
      else 0) =
    (Fintype.card (VariableChange K) : ℤ) * ∑ t : T, G (E t) *
      ((Finset.univ.filter fun xy : K × K =>
        OrdAt (E t) N xy.1 xy.2 ∧ MulAt (E t) M xy.1 xy.2 0 0).card : ℤ) := by
  set S := (Finset.univ : Finset (VariableChange K × T × K × K)).filter (fun d => Dom E N M d)
    with hS
  set S' := (Finset.univ : Finset ((Fin 5 → K) × K × K)).filter
    (fun z => Tgt N (weierstrassOfCoeffs z.1, z.2)) with hS'
  have h1 : ∑ a : Fin 5 → K, (if (weierstrassOfCoeffs a).Δ ≠ 0 then G (weierstrassOfCoeffs a) *
        ((Finset.univ.filter fun xy : K × K => OrdAt (weierstrassOfCoeffs a) N xy.1 xy.2).card : ℤ)
      else 0) = ∑ z ∈ S', G (weierstrassOfCoeffs z.1) := by
    rw [hS', Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hΔa : (weierstrassOfCoeffs a).Δ ≠ 0
    · rw [ite_eq_left hΔa]
      simp only [Tgt, hΔa, true_and, ne_eq, not_false_eq_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · rw [ite_eq_right hΔa]
      simp only [Tgt, hΔa, false_and, ite_false, Finset.sum_const_zero]
  have h2 : (Fintype.card (VariableChange K) : ℤ) * ∑ t : T, G (E t) *
      ((Finset.univ.filter fun xy : K × K =>
        OrdAt (E t) N xy.1 xy.2 ∧ MulAt (E t) M xy.1 xy.2 0 0).card : ℤ) =
      ∑ d ∈ S, G (E d.2.1) := by
    have key : ∀ t : T, ∑ x : K, ∑ y : K, (if OrdAt (E t) N (x, y).1 (x, y).2 ∧
        MulAt (E t) M (x, y).1 (x, y).2 0 0 then G (E t) else 0) = G (E t) *
        ((Finset.univ.filter fun xy : K × K =>
        OrdAt (E t) N xy.1 xy.2 ∧ MulAt (E t) M xy.1 xy.2 0 0).card : ℤ) := by
      intro t
      rw [← Fintype.sum_prod_type' (f := fun x y => if OrdAt (E t) N (x, y).1 (x, y).2 ∧
        MulAt (E t) M (x, y).1 (x, y).2 0 0 then G (E t) else 0), ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hS, Finset.sum_filter]
    simp only [Fintype.sum_prod_type]
    have key' : ∀ (C : VariableChange K) (t : T), ∑ x : K, ∑ y : K,
        (if Dom E N M (C, t, x, y) then G (E t) else 0) =
        G (E t) * ((Finset.univ.filter fun xy : K × K =>
        OrdAt (E t) N xy.1 xy.2 ∧ MulAt (E t) M xy.1 xy.2 0 0).card : ℤ) := by
      intro C t
      rw [← key t]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        if_congr Iff.rfl rfl rfl
    simp only [key', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3' : ∑ z ∈ S', G (weierstrassOfCoeffs z.1) = ∑ d ∈ S, G (E d.2.1) := by
    symm
    refine Finset.sum_bij (fun d _ => (coeffsOfCurve (Phi E d).1, (Phi E d).2)) ?_ ?_ ?_ ?_
    · intro d hd
      have hd : Dom E N M d := by simpa [hS] using hd
      simp only [hS', Finset.mem_filter, Finset.mem_univ, true_and,
        weierstrassOfCoeffs_coeffsOfCurve]
      exact Phi_tgt E hΔ N M hd
    · intro d hd d' hd' h
      have hd : Dom E N M d := by simpa [hS] using hd
      have hd' : Dom E N M d' := by simpa [hS] using hd'
      simp only [Prod.mk.injEq] at h
      refine Phi_inj E hE hinj h3 hM hN hd hd' ?_
      refine Prod.ext ?_ h.2
      have := congrArg weierstrassOfCoeffs h.1
      simpa only [weierstrassOfCoeffs_coeffsOfCurve] using this
    · intro z hz
      simp only [hS', Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨d, hd, hdz⟩ := Phi_surj E hE hsurj h3 hM hN hz
      refine ⟨d, by simpa [hS] using hd, ?_⟩
      rw [hdz]
      simp [coeffsOfCurve_weierstrassOfCoeffs]
    · intro d hd
      have hd : Dom E N M d := by simpa [hS] using hd
      simp only [weierstrassOfCoeffs_coeffsOfCurve, Phi]
      rw [hG _ _ (hΔ _)]
  rw [h1, h2, h3']
end RamanujanPeterssonGeneral
end
end
