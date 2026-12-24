import Mathlib

/- Adapted from https://github.com/Vilin97/MazurTheorem
   revision 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   See the source paths and copyright notices below.
   Changes include combining selected arguments, adapting the dependencies
   and proofs to version 4.36 and proving the last step using a flex line
   and the cubic Fermat theorem.
   The change of variables includes work from Michael Stoll's EllipticCurves
   at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f under Apache 2.0.
-/

-- MazurTorsion/EllipticCurve/VariableChange.lean
/-
Copyright (c) 2026 Kevin Buzzard, Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, Claude, Vasily Ilin
-/

section

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field

lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field

lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

lemma variableChange_polynomialY (x y : F) :
    W.toAffine.polynomialY.evalEval ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) =
      (C.u : F) ^ 3 * (C • W).toAffine.polynomialY.evalEval x y := by
  simp only [Affine.evalEval_polynomialY, variableChange_a₁, variableChange_a₃,
    Units.val_inv_eq_inv_val]
  field

lemma variableChange_polynomialX (x y : F) :
    W.toAffine.polynomialX.evalEval ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) =
      (C.u : F) ^ 4 * (C • W).toAffine.polynomialX.evalEval x y -
        C.s * ((C.u : F) ^ 3 * (C • W).toAffine.polynomialY.evalEval x y) := by
  simp only [Affine.evalEval_polynomialX, Affine.evalEval_polynomialY, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, variableChange_a₄,
    Units.val_inv_eq_inv_val]
  field

lemma variableChange_nonsingular (x y : F) :
    W.toAffine.Nonsingular ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ↔
      (C • W).toAffine.Nonsingular x y := by
  rw [Affine.Nonsingular, Affine.Nonsingular, variableChange_equation W C,
    variableChange_polynomialX W C, variableChange_polynomialY W C]
  apply and_congr_right
  intro _
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  constructor
  · rintro (hx | hy)
    · by_cases hY : (C • W).toAffine.polynomialY.evalEval x y = 0
      · left
        intro hX
        apply hx
        rw [hY, mul_zero, mul_zero, sub_zero, hX, mul_zero]
      · exact Or.inr hY
    · exact Or.inr fun hY ↦ hy (mul_eq_zero.mpr <| Or.inr hY)
  · rintro (hx | hy)
    · by_cases hY : (C • W).toAffine.polynomialY.evalEval x y = 0
      · left
        rw [hY, mul_zero, mul_zero, sub_zero]
        exact mul_ne_zero (pow_ne_zero 4 hu) hx
      · exact Or.inr (mul_ne_zero (pow_ne_zero 3 hu) hY)
    · exact Or.inr (mul_ne_zero (pow_ne_zero 3 hu) hy)

namespace Point

def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ((variableChange_nonsingular W C x y).mpr h)

@[simp] lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl

lemma mapVariableChangeFun_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          ((variableChange_nonsingular W C x y).mpr h) := rfl

lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy
  rfl

lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F) ^ 2 * C.s * hx))

variable [DecidableEq F]

def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h
  exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h
  rfl

def mapVariableChange : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [mapVariableChangeFun_some]
    have e₁ : (C • W).toAffine.Equation x₁ y₁ := h₁.left
    have e₂ : (C • W).toAffine.Equation x₂ y₂ := h₂.left
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2, mapVariableChangeFun_zero]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, mapVariableChangeFun_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C e₁ e₂ hxy, variableChange_addX, variableChange_addY]

def equivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun W C
      (mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · simp [← zero_def]
    · rw [equivOfEq_some, mapVariableChangeFun_some, mapVariableChangeFun_some]
      refine some_eq_some W ?_ ?_ <;>
        (simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := mapVariableChangeFun W C
    invFun := fun P ↦ mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun_injective W C)
    right_inv := hright
    map_add' := (mapVariableChange W C).map_add' }

lemma equivVariableChange_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    equivVariableChange W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          ((variableChange_nonsingular W C x y).mpr h) := rfl

end Point

end WeierstrassCurve.Affine

end

-- MazurTorsion/Kubert/TateNormalForm.lean
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def tateNormalCurve (b c : ℚ) : WeierstrassCurve ℚ :=
  ⟨1 - c, -b, -b, 0, 0⟩

@[simp] lemma tateNormalCurve_a₁ (b c : ℚ) : (tateNormalCurve b c).a₁ = 1 - c := rfl
@[simp] lemma tateNormalCurve_a₂ (b c : ℚ) : (tateNormalCurve b c).a₂ = -b := rfl
@[simp] lemma tateNormalCurve_a₃ (b c : ℚ) : (tateNormalCurve b c).a₃ = -b := rfl
@[simp] lemma tateNormalCurve_a₄ (b c : ℚ) : (tateNormalCurve b c).a₄ = 0 := rfl
@[simp] lemma tateNormalCurve_a₆ (b c : ℚ) : (tateNormalCurve b c).a₆ = 0 := rfl

def pointTateBeta (W : WeierstrassCurve ℚ) (x y : ℚ) : ℚ :=
  W.a₃ + x * W.a₁ + 2 * y

def pointTateLambda (W : WeierstrassCurve ℚ) (x y : ℚ) : ℚ :=
  (W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) /
    pointTateBeta W x y

def pointTateAlpha (W : WeierstrassCurve ℚ) (x y : ℚ) : ℚ :=
  W.a₂ - W.a₁ * pointTateLambda W x y + 3 * x -
    pointTateLambda W x y ^ 2

def pointTateB (W : WeierstrassCurve ℚ) (x y : ℚ) : ℚ :=
  -pointTateAlpha W x y ^ 3 / pointTateBeta W x y ^ 2

def pointTateC (W : WeierstrassCurve ℚ) (x y : ℚ) : ℚ :=
  (pointTateBeta W x y - pointTateAlpha W x y *
      (W.a₁ + 2 * pointTateLambda W x y)) /
    pointTateBeta W x y

def pointTateParameter (W : WeierstrassCurve ℚ) (x y : ℚ) : ℚ :=
  -pointTateAlpha W x y ^ 3 /
    (pointTateBeta W x y *
      (pointTateBeta W x y - pointTateAlpha W x y *
        (W.a₁ + 2 * pointTateLambda W x y)))

lemma tateNormalCurve_nonsingular_origin (b c : ℚ) (hb : b ≠ 0) :
    (tateNormalCurve b c).toAffine.Nonsingular 0 0 := by
  apply WeierstrassCurve.Affine.nonsingular_zero.mpr
  refine ⟨rfl, Or.inl ?_⟩
  simpa [tateNormalCurve] using neg_ne_zero.mpr hb

lemma three_nsmul_origin_eq_zero
    (W : WeierstrassCurve ℚ) (ha₂ : W.a₂ = 0) (ha₄ : W.a₄ = 0)
    (ha₃ : W.a₃ ≠ 0) (h00 : W.toAffine.Nonsingular 0 0) :
    WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 = 0 := by
  have hvertical : (0 : ℚ) ≠ W.toAffine.negY 0 0 := by
    simp only [WeierstrassCurve.Affine.negY]
    intro h
    apply ha₃
    linarith
  have hslope : W.toAffine.slope 0 0 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hvertical]
    simp only [WeierstrassCurve.Affine.negY, ha₂, ha₄]
    ring_nf
  have hdouble :
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 =
        -WeierstrassCurve.Affine.Point.some 0 0 h00 := by
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne' hvertical]
    congr 1
    refine WeierstrassCurve.Affine.Point.some_eq_some W ?_ ?_
    · simp only [WeierstrassCurve.Affine.addX, hslope, ha₂]
      ring
    · simp only [WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, hslope, ha₂]
      ring
  rw [hdouble, neg_add_cancel]

theorem exists_tateNormalCurve_scaled
    (W : WeierstrassCurve ℚ)
    (P : W.toAffine.Point) (hP2 : P + P ≠ 0) (hP3 : P + P + P ≠ 0) :
    ∃ (b c u : ℚ) (_ : u ≠ 0) (_ : b ≠ 0)
      (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
      (e : W.toAffine.Point ≃+ (tateNormalCurve b c).toAffine.Point),
      e P = WeierstrassCurve.Affine.Point.some 0 0 h00 ∧
        u ^ 12 * W.Δ = (tateNormalCurve b c).Δ ∧
        u ^ 4 * W.c₄ = (tateNormalCurve b c).c₄ ∧
        u ^ 6 * W.c₆ = (tateNormalCurve b c).c₆ := by
  obtain ⟨X, Y, hns, hPxy⟩ :
      ∃ (X Y : ℚ) (h : W.toAffine.Nonsingular X Y),
        P = WeierstrassCurve.Affine.Point.some X Y h := by
    rcases hcase : P with _ | ⟨X, Y, h⟩
    · exfalso
      apply hP2
      rw [hcase]
      simp [← WeierstrassCurve.Affine.Point.zero_def]
    · exact ⟨X, Y, h, rfl⟩
  have hnotvertical : Y ≠ W.toAffine.negY X Y := fun h =>
    hP2 (by
      rw [hPxy]
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq h)
  have htangentDenom : W.a₃ + X * W.a₁ + 2 * Y ≠ 0 := by
    intro h
    apply hnotvertical
    rw [WeierstrassCurve.Affine.negY]
    linarith
  set s : ℚ :=
    (W.a₄ + 2 * X * W.a₂ - Y * W.a₁ + 3 * X ^ 2) /
      (W.a₃ + X * W.a₁ + 2 * Y) with hs
  set C₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, X, s, Y⟩ with hC₁
  have hC₁a₃ : (C₁ • W).a₃ = W.a₃ + X * W.a₁ + 2 * Y := by
    rw [WeierstrassCurve.variableChange_a₃, hC₁]
    simp
  have hC₁a₄ : (C₁ • W).a₄ = 0 := by
    rw [WeierstrassCurve.variableChange_a₄, hC₁]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    rw [hs]
    field_simp
    ring
  have hC₁a₆ : (C₁ • W).a₆ = 0 := by
    have heq := hns.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    rw [WeierstrassCurve.variableChange_a₆, hC₁]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -heq
  have h00₁ : (C₁ • W).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.nonsingular_zero.mpr
      ⟨hC₁a₆, Or.inl (by rw [hC₁a₃]; exact htangentDenom)⟩
  have hmap₁ :
      WeierstrassCurve.Affine.Point.equivVariableChange W C₁
          (WeierstrassCurve.Affine.Point.some 0 0 h00₁) = P := by
    rw [WeierstrassCurve.Affine.Point.equivVariableChange_some, hPxy]
    exact WeierstrassCurve.Affine.Point.some_eq_some W
      (by simp [hC₁]) (by simp [hC₁])
  have hC₁a₂ : (C₁ • W).a₂ ≠ 0 := by
    intro hzero
    apply hP3
    have htriple :
        WeierstrassCurve.Affine.Point.some 0 0 h00₁ +
            WeierstrassCurve.Affine.Point.some 0 0 h00₁ +
            WeierstrassCurve.Affine.Point.some 0 0 h00₁ = 0 :=
      three_nsmul_origin_eq_zero (C₁ • W) hzero hC₁a₄
        (by rw [hC₁a₃]; exact htangentDenom) h00₁
    have himage :=
      congrArg (WeierstrassCurve.Affine.Point.equivVariableChange W C₁) htriple
    rwa [map_add, map_add, map_zero, hmap₁] at himage
  set scale : ℚˣ :=
    Units.mk0 ((C₁ • W).a₃ / (C₁ • W).a₂)
      (div_ne_zero (by rw [hC₁a₃]; exact htangentDenom) hC₁a₂)
  set C₂ : WeierstrassCurve.VariableChange ℚ := ⟨scale, 0, 0, 0⟩ with hC₂
  have hscale : (scale : ℚ) = (C₁ • W).a₃ / (C₁ • W).a₂ := rfl
  have hscale0 : (scale : ℚ) ≠ 0 := scale.ne_zero
  set b : ℚ := -(C₂ • (C₁ • W)).a₂ with hb
  set c : ℚ := 1 - (C₂ • (C₁ • W)).a₁ with hc
  have hC₂a₄ : (C₂ • (C₁ • W)).a₄ = 0 := by
    rw [WeierstrassCurve.variableChange_a₄, hC₂]
    simp [hC₁a₄]
  have hC₂a₆ : (C₂ • (C₁ • W)).a₆ = 0 := by
    rw [WeierstrassCurve.variableChange_a₆, hC₂]
    simp [hC₁a₆]
  have hC₂a₂a₃ : (C₂ • (C₁ • W)).a₃ = (C₂ • (C₁ • W)).a₂ := by
    rw [WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₂, hC₂]
    simp only [Units.val_inv_eq_inv_val]
    field_simp [hscale]
    rw [hscale]
    field_simp
    ring
  have hC₂a₂ :
      (C₂ • (C₁ • W)).a₂ = ((scale : ℚ))⁻¹ ^ 2 * (C₁ • W).a₂ := by
    rw [WeierstrassCurve.variableChange_a₂, hC₂]
    simp
  have hC₂a₂ne : (C₂ • (C₁ • W)).a₂ ≠ 0 := by
    rw [hC₂a₂]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hscale0)) hC₁a₂
  have hb0 : b ≠ 0 := by
    rw [hb, neg_ne_zero]
    exact hC₂a₂ne
  have hcurve :
      C₂ • (C₁ • W) = tateNormalCurve b c := by
    ext <;> simp [tateNormalCurve, hb, hc, hC₂a₄, hC₂a₆, hC₂a₂a₃]
  have h00₂ : (C₂ • (C₁ • W)).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.nonsingular_zero.mpr
      ⟨hC₂a₆, Or.inl (by rw [hC₂a₂a₃]; exact hC₂a₂ne)⟩
  have hdisc :
      ((scale : ℚ))⁻¹ ^ 12 * W.Δ = (C₂ • (C₁ • W)).Δ := by
    rw [WeierstrassCurve.variableChange_Δ,
      WeierstrassCurve.variableChange_Δ, hC₁, hC₂]
    simp
  refine ⟨b, c, ((scale : ℚ))⁻¹, inv_ne_zero hscale0, hb0,
    hcurve ▸ h00₂,
    (WeierstrassCurve.Affine.Point.equivVariableChange W C₁).symm.trans
      ((WeierstrassCurve.Affine.Point.equivVariableChange (C₁ • W) C₂).symm.trans
        (WeierstrassCurve.Affine.Point.equivOfEq hcurve)), ?_, ?_, ?_, ?_⟩
  · have hfirst :
        (WeierstrassCurve.Affine.Point.equivVariableChange W C₁).symm P =
          WeierstrassCurve.Affine.Point.some 0 0 h00₁ := by
      rw [← hmap₁]
      exact (WeierstrassCurve.Affine.Point.equivVariableChange W C₁).symm_apply_apply _
    have hsecond :
        WeierstrassCurve.Affine.Point.equivVariableChange (C₁ • W) C₂
            (WeierstrassCurve.Affine.Point.some 0 0 h00₂) =
          WeierstrassCurve.Affine.Point.some 0 0 h00₁ := by
      rw [WeierstrassCurve.Affine.Point.equivVariableChange_some]
      exact WeierstrassCurve.Affine.Point.some_eq_some _
        (by simp [hC₂]) (by simp [hC₂])
    simp only [AddEquiv.trans_apply, hfirst, ← hsecond,
      AddEquiv.symm_apply_apply, WeierstrassCurve.Affine.Point.equivOfEq_some]
  · rw [hdisc, hcurve]
  · have hc₄ :
        ((scale : ℚ))⁻¹ ^ 4 * W.c₄ = (C₂ • (C₁ • W)).c₄ := by
      rw [WeierstrassCurve.variableChange_c₄,
        WeierstrassCurve.variableChange_c₄, hC₁, hC₂]
      simp
    rw [hc₄, hcurve]
  · have hc₆ :
        ((scale : ℚ))⁻¹ ^ 6 * W.c₆ = (C₂ • (C₁ • W)).c₆ := by
      rw [WeierstrassCurve.variableChange_c₆,
        WeierstrassCurve.variableChange_c₆, hC₁, hC₂]
      simp
    rw [hc₆, hcurve]

theorem two_mul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₂ : (tateNormalCurve b c).toAffine.Nonsingular b (b * c),
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some b (b * c) h₂ := by
  let W := tateNormalCurve b c
  have hneg : W.toAffine.negY 0 0 = b := by
    simp [W, tateNormalCurve, WeierstrassCurve.Affine.negY]
  have hnotvertical : (0 : ℚ) ≠ W.toAffine.negY 0 0 := by
    rw [hneg]
    exact fun h => hb h.symm
  have hslope : W.toAffine.slope 0 0 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hnotvertical]
    simp [W, tateNormalCurve]
  have hx :
      W.toAffine.addX 0 0 (W.toAffine.slope 0 0 0 0) = b := by
    rw [hslope]
    simp [W, tateNormalCurve]
  have hy :
      W.toAffine.addY 0 0 0 (W.toAffine.slope 0 0 0 0) = b * c := by
    rw [hslope]
    simp [W, tateNormalCurve, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY]
    ring
  have h₂ : W.toAffine.Nonsingular b (b * c) := by
    have h :=
      WeierstrassCurve.Affine.nonsingular_add h00 h00
        (fun hxy => hnotvertical hxy.right)
    rwa [hx, hy] at h
  refine ⟨h₂, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hnotvertical]
  exact WeierstrassCurve.Affine.Point.some_eq_some W hx hy

theorem three_mul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₃ : (tateNormalCurve b c).toAffine.Nonsingular c (b - c),
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
            WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some c (b - c) h₃ := by
  let W := tateNormalCurve b c
  obtain ⟨h₂, hdouble⟩ := two_mul_origin_coordinates b c hb h00
  have hslope : W.toAffine.slope b 0 (b * c) 0 = c := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hb]
    field_simp
    ring
  have hx :
      W.toAffine.addX b 0 (W.toAffine.slope b 0 (b * c) 0) = c := by
    rw [hslope]
    simp [W, tateNormalCurve]
    ring
  have hy :
      W.toAffine.addY b 0 (b * c) (W.toAffine.slope b 0 (b * c) 0) =
        b - c := by
    rw [hslope]
    simp [W, tateNormalCurve, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY]
    ring
  have h₃ : W.toAffine.Nonsingular c (b - c) := by
    have h :=
      WeierstrassCurve.Affine.nonsingular_add h₂ h00
        (fun hxy => hb hxy.left)
    rwa [hx, hy] at h
  refine ⟨h₃, ?_⟩
  rw [hdouble]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hb]
  exact WeierstrassCurve.Affine.Point.some_eq_some W hx hy

theorem two_nsmul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₂ : (tateNormalCurve b c).toAffine.Nonsingular b (b * c),
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some b (b * c) h₂ := by
  simpa [two_nsmul] using two_mul_origin_coordinates b c hb h00

theorem three_nsmul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₃ : (tateNormalCurve b c).toAffine.Nonsingular c (b - c),
      (3 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some c (b - c) h₃ := by
  obtain ⟨h₃, htriple⟩ := three_mul_origin_coordinates b c hb h00
  refine ⟨h₃, ?_⟩
  rw [show (3 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel]
  exact htriple

theorem four_mul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₄ : (tateNormalCurve b c).toAffine.Nonsingular
        (b * (b - c) / c ^ 2) (b ^ 2 * (c ^ 2 + c - b) / c ^ 3),
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
              WeierstrassCurve.Affine.Point.some 0 0 h00 +
            WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some
          (b * (b - c) / c ^ 2) (b ^ 2 * (c ^ 2 + c - b) / c ^ 3) h₄ := by
  let W := tateNormalCurve b c
  obtain ⟨h₃, htriple⟩ := three_mul_origin_coordinates b c hb h00
  have hslope : W.toAffine.slope c 0 (b - c) 0 = (b - c) / c := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hc]
    ring
  have hx :
      W.toAffine.addX c 0 (W.toAffine.slope c 0 (b - c) 0) =
        b * (b - c) / c ^ 2 := by
    rw [hslope]
    simp [W, tateNormalCurve]
    field_simp [hc]
    ring
  have hy :
      W.toAffine.addY c 0 (b - c) (W.toAffine.slope c 0 (b - c) 0) =
        b ^ 2 * (c ^ 2 + c - b) / c ^ 3 := by
    rw [hslope]
    simp [W, tateNormalCurve, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY]
    field_simp [hc]
    ring
  have h₄ : W.toAffine.Nonsingular
      (b * (b - c) / c ^ 2) (b ^ 2 * (c ^ 2 + c - b) / c ^ 3) := by
    have h :=
      WeierstrassCurve.Affine.nonsingular_add h₃ h00
        (fun hxy => hc hxy.left)
    rwa [hx, hy] at h
  refine ⟨h₄, ?_⟩
  rw [htriple]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hc]
  exact WeierstrassCurve.Affine.Point.some_eq_some W hx hy

end MazurTorsion.Kubert

namespace MazurTorsion.ExceptionalTwoTen

export MazurTorsion.Kubert
  (tateNormalCurve three_nsmul_origin_eq_zero exists_tateNormalCurve_scaled
    two_mul_origin_coordinates three_mul_origin_coordinates
    two_nsmul_origin_coordinates three_nsmul_origin_coordinates
    four_mul_origin_coordinates)

end MazurTorsion.ExceptionalTwoTen

end

-- MazurTorsion/Kubert/TateNormalFormMultiples.lean
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def tateNextX (b c x y : ℚ) : ℚ :=
  (y / x) ^ 2 + (1 - c) * (y / x) + b - x

def tateNextY (b c x y : ℚ) : ℚ :=
  -((y / x) * (tateNextX b c x y - x) + y) -
      (1 - c) * tateNextX b c x y + b

theorem markedStepCoordinates
    (b c x y : ℚ) (hx : x ≠ 0)
    (hxy : (tateNormalCurve b c).toAffine.Nonsingular x y)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ hnext : (tateNormalCurve b c).toAffine.Nonsingular
        (tateNextX b c x y) (tateNextY b c x y),
      WeierstrassCurve.Affine.Point.some x y hxy +
          WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some
          (tateNextX b c x y) (tateNextY b c x y) hnext := by
  let W := tateNormalCurve b c
  have hslope : W.toAffine.slope x 0 y 0 = y / x := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    ring
  have hxnext :
      W.toAffine.addX x 0 (W.toAffine.slope x 0 y 0) =
        tateNextX b c x y := by
    rw [hslope]
    simp [W, tateNormalCurve, tateNextX]
  have hynext :
      W.toAffine.addY x 0 y (W.toAffine.slope x 0 y 0) =
        tateNextY b c x y := by
    rw [hslope]
    simp [W, tateNormalCurve, tateNextX, tateNextY,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY]
  have hnext :
      W.toAffine.Nonsingular (tateNextX b c x y) (tateNextY b c x y) := by
    have h :=
      WeierstrassCurve.Affine.nonsingular_add hxy h00
        (fun hpair => hx hpair.left)
    rwa [hxnext, hynext] at h
  refine ⟨hnext, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  exact WeierstrassCurve.Affine.Point.some_eq_some W hxnext hynext

def tateSuccessiveCoordinates (b c : ℚ) : ℕ → ℚ × ℚ
  | 0 => (b, b * c)
  | n + 1 =>
      let Q := tateSuccessiveCoordinates b c n
      (tateNextX b c Q.1 Q.2, tateNextY b c Q.1 Q.2)

def tateSuccessiveX (b c : ℚ) (n : ℕ) : ℚ :=
  (tateSuccessiveCoordinates b c n).1

def tateSuccessiveY (b c : ℚ) (n : ℕ) : ℚ :=
  (tateSuccessiveCoordinates b c n).2

@[simp] lemma tateSuccessiveX_zero (b c : ℚ) :
    tateSuccessiveX b c 0 = b := rfl

@[simp] lemma tateSuccessiveY_zero (b c : ℚ) :
    tateSuccessiveY b c 0 = b * c := rfl

@[simp] lemma tateSuccessiveX_succ (b c : ℚ) (n : ℕ) :
    tateSuccessiveX b c (n + 1) =
      tateNextX b c (tateSuccessiveX b c n) (tateSuccessiveY b c n) := by
  rfl

@[simp] lemma tateSuccessiveY_succ (b c : ℚ) (n : ℕ) :
    tateSuccessiveY b c (n + 1) =
      tateNextY b c (tateSuccessiveX b c n) (tateSuccessiveY b c n) := by
  rfl

theorem nsmul_origin_eq_successiveCoordinates
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (n : ℕ) (hx : ∀ k < n, tateSuccessiveX b c k ≠ 0) :
    ∃ h : (tateNormalCurve b c).toAffine.Nonsingular
        (tateSuccessiveX b c n) (tateSuccessiveY b c n),
      (n + 2) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some
          (tateSuccessiveX b c n) (tateSuccessiveY b c n) h := by
  induction n with
  | zero =>
      simpa using two_nsmul_origin_coordinates b c hb h00
  | succ n ih =>
      have hx' : ∀ k < n, tateSuccessiveX b c k ≠ 0 := by
        intro k hk
        exact hx k (Nat.lt_succ_of_lt hk)
      obtain ⟨hn, hncoord⟩ := ih hx'
      obtain ⟨hsucc, hsucccoord⟩ :=
        markedStepCoordinates b c
          (tateSuccessiveX b c n) (tateSuccessiveY b c n)
          (hx n (Nat.lt_succ_self n)) hn h00
      refine ⟨?_, ?_⟩
      · simpa using hsucc
      · rw [show n + 1 + 2 = (n + 2) + 1 by omega, add_nsmul,
          one_nsmul, hncoord, hsucccoord]
        rfl

structure TateClearedCoordinateDatum where
  /-- Numerator of the x-coordinate. -/ xNum : ℚ
  /-- Denominator of the x-coordinate. -/ xDen : ℚ
  /-- Numerator of the y-coordinate. -/ yNum : ℚ
  /-- Denominator of the y-coordinate. -/ yDen : ℚ

def tateClearedNext (b c : ℚ)
    (Q : TateClearedCoordinateDatum) : TateClearedCoordinateDatum :=
  let rNum := Q.yNum * Q.xDen
  let rDen := Q.yDen * Q.xNum
  let nextXNum :=
    rNum ^ 2 * Q.xDen +
      (1 - c) * rNum * rDen * Q.xDen +
      b * rDen ^ 2 * Q.xDen - Q.xNum * rDen ^ 2
  let nextXDen := rDen ^ 2 * Q.xDen
  let nextYNum :=
    -rNum * (nextXNum * Q.xDen - Q.xNum * nextXDen) * Q.yDen -
      Q.yNum * rDen * nextXDen * Q.xDen -
      (1 - c) * nextXNum * rDen * Q.xDen * Q.yDen +
      b * rDen * nextXDen * Q.xDen * Q.yDen
  let nextYDen := rDen * nextXDen * Q.xDen * Q.yDen
  ⟨nextXNum, nextXDen, nextYNum, nextYDen⟩

def tateClearedCoordinates (b c : ℚ) : ℕ → TateClearedCoordinateDatum
  | 0 => ⟨b, 1, b * c, 1⟩
  | n + 1 => tateClearedNext b c (tateClearedCoordinates b c n)

private lemma tateClearedNext_spec
    (b c : ℚ) (Q : TateClearedCoordinateDatum)
    (hxNum : Q.xNum ≠ 0) (hxDen : Q.xDen ≠ 0)
    (hyDen : Q.yDen ≠ 0) :
    let next := tateClearedNext b c Q
    next.xDen ≠ 0 ∧ next.yDen ≠ 0 ∧
      tateNextX b c (Q.xNum / Q.xDen) (Q.yNum / Q.yDen) =
        next.xNum / next.xDen ∧
      tateNextY b c (Q.xNum / Q.xDen) (Q.yNum / Q.yDen) =
        next.yNum / next.yDen := by
  dsimp only [tateClearedNext]
  have hrDen : Q.yDen * Q.xNum ≠ 0 := mul_ne_zero hyDen hxNum
  constructor
  · exact mul_ne_zero (pow_ne_zero 2 hrDen) hxDen
  constructor
  · exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero hrDen
          (mul_ne_zero (pow_ne_zero 2 hrDen) hxDen))
        hxDen)
      hyDen
  constructor
  · simp only [tateNextX]
    field_simp [hxNum, hxDen, hyDen]
  · simp only [tateNextY, tateNextX]
    field_simp [hxNum, hxDen, hyDen]
    ring

theorem tateClearedCoordinates_spec
    (b c : ℚ) (n : ℕ)
    (hx : ∀ k < n, tateSuccessiveX b c k ≠ 0) :
    let Q := tateClearedCoordinates b c n
    Q.xDen ≠ 0 ∧ Q.yDen ≠ 0 ∧
      tateSuccessiveX b c n = Q.xNum / Q.xDen ∧
      tateSuccessiveY b c n = Q.yNum / Q.yDen := by
  induction n with
  | zero =>
      simp [tateClearedCoordinates]
  | succ n ih =>
      have hx' : ∀ k < n, tateSuccessiveX b c k ≠ 0 := by
        intro k hk
        exact hx k (Nat.lt_succ_of_lt hk)
      obtain ⟨hxDen, hyDen, hxEq, hyEq⟩ := ih hx'
      let Q := tateClearedCoordinates b c n
      have hxNum : Q.xNum ≠ 0 := by
        intro hxNum
        apply hx n (Nat.lt_succ_self n)
        rw [hxEq, hxNum]
        simp
      obtain ⟨hnextXDen, hnextYDen, hnextX, hnextY⟩ :=
        tateClearedNext_spec b c Q hxNum hxDen hyDen
      refine ⟨hnextXDen, hnextYDen, ?_, ?_⟩
      · rw [tateSuccessiveX_succ, hxEq, hyEq]
        exact hnextX
      · rw [tateSuccessiveY_succ, hxEq, hyEq]
        exact hnextY

def tateFiveX (b c : ℚ) : ℚ :=
  b * c * (c ^ 2 + c - b) / (b - c) ^ 2

def tateFiveY (b c : ℚ) : ℚ :=
  b * c ^ 2 * (b ^ 2 - b * c - c ^ 3) / (b - c) ^ 3

theorem five_nsmul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₅ : (tateNormalCurve b c).toAffine.Nonsingular
        (tateFiveX b c) (tateFiveY b c),
      (5 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some (tateFiveX b c) (tateFiveY b c) h₅ := by
  let x₄ : ℚ := b * (b - c) / c ^ 2
  let y₄ : ℚ := b ^ 2 * (c ^ 2 + c - b) / c ^ 3
  obtain ⟨h₄, hfour⟩ := four_mul_origin_coordinates b c hb hc h00
  have hx₄ : x₄ ≠ 0 := by
    exact div_ne_zero (mul_ne_zero hb (sub_ne_zero.mpr hbc))
      (pow_ne_zero 2 hc)
  obtain ⟨h₅, hfive⟩ := markedStepCoordinates b c x₄ y₄ hx₄ h₄ h00
  have hx :
      tateNextX b c x₄ y₄ = tateFiveX b c := by
    simp only [x₄, y₄, tateNextX, tateFiveX]
    field_simp [hc, sub_ne_zero.mpr hbc]
    ring
  have hy :
      tateNextY b c x₄ y₄ = tateFiveY b c := by
    simp only [x₄, y₄, tateNextY, tateNextX, tateFiveY]
    field_simp [hc, sub_ne_zero.mpr hbc]
    ring
  refine ⟨hx ▸ hy ▸ h₅, ?_⟩
  rw [show (5 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      (WeierstrassCurve.Affine.Point.some 0 0 h00 +
              WeierstrassCurve.Affine.Point.some 0 0 h00 +
            WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00) +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel]
  rw [hfour, hfive]
  exact WeierstrassCurve.Affine.Point.some_eq_some _ hx hy

def tateSixX (b c : ℚ) : ℚ :=
  tateNextX b c (tateFiveX b c) (tateFiveY b c)

def tateSixY (b c : ℚ) : ℚ :=
  tateNextY b c (tateFiveX b c) (tateFiveY b c)

theorem six_nsmul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (hfiveNumerator : c ^ 2 + c - b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₆ : (tateNormalCurve b c).toAffine.Nonsingular
        (tateSixX b c) (tateSixY b c),
      (6 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some (tateSixX b c) (tateSixY b c) h₆ := by
  obtain ⟨h₅, hfive⟩ :=
    five_nsmul_origin_coordinates b c hb hc hbc h00
  have hx₅ : tateFiveX b c ≠ 0 := by
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero hb hc) hfiveNumerator)
      (pow_ne_zero 2 (sub_ne_zero.mpr hbc))
  obtain ⟨h₆, hsix⟩ :=
    markedStepCoordinates b c (tateFiveX b c) (tateFiveY b c) hx₅ h₅ h00
  refine ⟨h₆, ?_⟩
  rw [show (6 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      (5 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel]
  rw [hfive, hsix]
  rfl

end MazurTorsion.Kubert

end

-- MazurTorsion/Kubert/OrderNineReduction.lean
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def orderNinePolynomial (b c : ℚ) : ℚ :=
  c ^ 5 + c ^ 4 + (1 - b) * c ^ 3 -
    3 * b * c ^ 2 + 3 * b ^ 2 * c - b ^ 3

lemma c_ne_zero_of_marked_order_nine
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (horder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 9) :
    c ≠ 0 := by
  let W := tateNormalCurve b c
  let P : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  have hfourNe : (4 : ℕ) • P ≠ 0 := by
    intro hfour
    have hdvd : addOrderOf P ∣ 4 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hfour
    rw [horder] at hdvd
    norm_num at hdvd
  intro hc
  subst c
  obtain ⟨h₃, hthree⟩ :=
    three_nsmul_origin_coordinates b 0 hb h00
  have hneg :
      WeierstrassCurve.Affine.Point.some 0 (b - 0) h₃ = -P := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    exact WeierstrassCurve.Affine.Point.some_eq_some W
      (by simp)
      (by
        simp [W, tateNormalCurve,
          WeierstrassCurve.Affine.negY])
  apply hfourNe
  rw [show (4 : ℕ) • P = (3 : ℕ) • P + P by abel]
  rw [hthree, hneg, neg_add_cancel]

lemma parameters_ne_of_marked_order_nine
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (horder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 9) :
    b ≠ c := by
  let W := tateNormalCurve b c
  let P : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  have hfiveNe : (5 : ℕ) • P ≠ 0 := by
    intro hfive
    have hdvd : addOrderOf P ∣ 5 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hfive
    rw [horder] at hdvd
    norm_num at hdvd
  intro hbc
  subst c
  obtain ⟨h₂, htwo⟩ :=
    two_nsmul_origin_coordinates b b hb h00
  obtain ⟨h₃, hthree⟩ :=
    three_nsmul_origin_coordinates b b hb h00
  have hneg :
      WeierstrassCurve.Affine.Point.some b (b * b) h₂ =
        -WeierstrassCurve.Affine.Point.some b (b - b) h₃ := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    exact WeierstrassCurve.Affine.Point.some_eq_some W
      (by simp)
      (by
        simp [tateNormalCurve,
          WeierstrassCurve.Affine.negY]
        ring)
  apply hfiveNe
  rw [show (5 : ℕ) • P = (2 : ℕ) • P + (3 : ℕ) • P by abel]
  rw [htwo, hthree, hneg, neg_add_cancel]

theorem orderNinePolynomial_eq_zero_of_marked_order
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (horder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 9) :
    orderNinePolynomial b c = 0 := by
  let W := tateNormalCurve b c
  let P : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  have hc :=
    c_ne_zero_of_marked_order_nine b c hb h00 horder
  have hbc :=
    parameters_ne_of_marked_order_nine b c hb h00 horder
  obtain ⟨h₄, hfour⟩ :=
    four_mul_origin_coordinates b c hb hc h00
  obtain ⟨h₅, hfive⟩ :=
    five_nsmul_origin_coordinates b c hb hc hbc h00
  have hfour' :
      (4 : ℕ) • P =
        WeierstrassCurve.Affine.Point.some
          (b * (b - c) / c ^ 2)
          (b ^ 2 * (c ^ 2 + c - b) / c ^ 3) h₄ := by
    rw [show (4 : ℕ) • P = P + P + P + P by abel]
    exact hfour
  have hsum : (5 : ℕ) • P = -((4 : ℕ) • P) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← add_nsmul]
    norm_num
    rw [← horder]
    exact addOrderOf_nsmul_eq_zero P
  rw [hfive, hfour',
    WeierstrassCurve.Affine.Point.neg_some] at hsum
  have hx :
      tateFiveX b c = b * (b - c) / c ^ 2 := by
    simp only [WeierstrassCurve.Affine.Point.some.injEq] at hsum
    exact hsum.1
  simp only [tateFiveX] at hx
  field_simp [hc, sub_ne_zero.mpr hbc] at hx
  simp only [orderNinePolynomial]
  linear_combination hx

end MazurTorsion.Kubert

-- MazurTorsion/Kubert/OrderEighteenModel.lean
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def orderNineParameterD (b c : ℚ) : ℚ := c^2/(b-c)

lemma orderNinePolynomial_eq_difference_form (b c : ℚ) :
    orderNinePolynomial b c =
      c ^ 5 - (b - c) * c ^ 3 - (b - c) ^ 3 := by
  simp only [orderNinePolynomial]
  ring

lemma orderNineParameterD_ne_zero
    (b c : ℚ) (hc : c ≠ 0) (hbc : b ≠ c) :
    orderNineParameterD b c ≠ 0 := by
  exact div_ne_zero (pow_ne_zero 2 hc) (sub_ne_zero.mpr hbc)

theorem orderNine_parameterization
    (b c : ℚ) (hc : c ≠ 0) (hbc : b ≠ c)
    (hnine : orderNinePolynomial b c = 0) :
    c =
        orderNineParameterD b c ^ 2 *
          (orderNineParameterD b c - 1) ∧
      b =
        c *
          (orderNineParameterD b c ^ 2 -
            orderNineParameterD b c + 1) := by
  let d := orderNineParameterD b c
  have hnine' :
      c ^ 5 - (b - c) * c ^ 3 - (b - c) ^ 3 = 0 := by
    rw [← orderNinePolynomial_eq_difference_form]
    exact hnine
  have hcparam : c = d ^ 2 * (d - 1) := by
    dsimp [d, orderNineParameterD]
    field_simp [sub_ne_zero.mpr hbc]
    ring_nf at hnine' ⊢
    linear_combination -hnine'
  have hbparam : b = c * (d ^ 2 - d + 1) := by
    dsimp [d, orderNineParameterD]
    field_simp [sub_ne_zero.mpr hbc]
    ring_nf at hnine' ⊢
    linear_combination -hnine'
  exact ⟨hcparam, hbparam⟩

end MazurTorsion.Kubert

-- MazurTorsion/Kubert/OrderTwentySevenReduction.lean
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

@[simp] def nineB (f : ℚ) : ℚ := f ^ 2 * (f - 1) * (f ^ 2 - f + 1)

@[simp] def nineC (f : ℚ) : ℚ := f ^ 2 * (f - 1)

theorem orderNine_Δ (f : ℚ) :
    (tateNormalCurve (nineB f) (nineC f)).Δ =
      f ^ 9 * (f - 1) ^ 9 * (f ^ 2 - f + 1) ^ 3 *
        (f ^ 3 - 6 * f ^ 2 + 3 * f + 1) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, tateNormalCurve, nineB, nineC]
  ring

theorem orderNine_c₄ (f : ℚ) :
    (tateNormalCurve (nineB f) (nineC f)).c₄ =
      (f ^ 3 - 3 * f ^ 2 + 1) *
        (f ^ 9 - 9 * f ^ 8 + 27 * f ^ 7 - 48 * f ^ 6 + 54 * f ^ 5 -
          45 * f ^ 4 + 27 * f ^ 3 - 9 * f ^ 2 + 1) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    tateNormalCurve, nineB, nineC]
  ring

theorem orderTwentySeven_family_package
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) (h27 : addOrderOf P = 27) :
    ∃ (f u : ℚ) (_ : f ≠ 0) (_ : f ≠ 1)
      (_ : f ^ 3 - 6 * f ^ 2 + 3 * f + 1 ≠ 0) (_ : u ≠ 0)
      (h00 : (tateNormalCurve (nineB f)
        (nineC f)).toAffine.Nonsingular 0 0)
      (e : E.toAffine.Point ≃+
        (tateNormalCurve (nineB f) (nineC f)).toAffine.Point),
      e ((3 : ℕ) • P) = WeierstrassCurve.Affine.Point.some 0 0 h00 ∧
        u ^ 12 * E.Δ = (tateNormalCurve (nineB f) (nineC f)).Δ ∧
        u ^ 4 * E.c₄ = (tateNormalCurve (nineB f) (nineC f)).c₄ ∧
        addOrderOf (e P) = 27 ∧
        (3 : ℕ) • e P = WeierstrassCurve.Affine.Point.some 0 0 h00 := by
  have h270 : (27 : ℕ) • P = 0 := by
    rw [← h27]
    exact addOrderOf_nsmul_eq_zero P
  have hnot : ∀ n : ℕ, ¬ (27 ∣ n) → (n : ℕ) • P ≠ 0 := by
    intro n hn hzero
    exact hn (h27 ▸ addOrderOf_dvd_of_nsmul_eq_zero hzero)
  have hQ2 : (3 : ℕ) • P + (3 : ℕ) • P ≠ 0 := by
    intro h
    exact hnot 6 (by norm_num) (by rw [show (6 : ℕ) • P =
      (3 : ℕ) • P + (3 : ℕ) • P by abel]; exact h)
  have hQ3 : (3 : ℕ) • P + (3 : ℕ) • P + (3 : ℕ) • P ≠ 0 := by
    intro h
    exact hnot 9 (by norm_num) (by rw [show (9 : ℕ) • P =
      (3 : ℕ) • P + (3 : ℕ) • P + (3 : ℕ) • P by abel]; exact h)
  obtain ⟨b, c, u, hu, hb, h00, e, heQ, hdisc, hc₄, -⟩ :=
    exists_tateNormalCurve_scaled E ((3 : ℕ) • P) hQ2 hQ3
  -- the marked point has exact order nine
  have horder9 : addOrderOf
      (WeierstrassCurve.Affine.Point.some 0 0 h00 :
        (tateNormalCurve b c).toAffine.Point) = 9 := by
    rw [← heQ]
    have hpres : addOrderOf (e ((3 : ℕ) • P)) =
        addOrderOf ((3 : ℕ) • P) := by
      apply Nat.dvd_antisymm
      · exact addOrderOf_map_dvd e.toAddMonoidHom ((3 : ℕ) • P)
      · conv_lhs => rw [← e.symm_apply_apply ((3 : ℕ) • P)]
        exact addOrderOf_map_dvd e.symm.toAddMonoidHom
          (e ((3 : ℕ) • P))
    rw [hpres]
    -- `addOrderOf (3 • P) = 9`
    have h9smul : (9 : ℕ) • ((3 : ℕ) • P) = 0 := by
      rw [← mul_nsmul]
      norm_num
      exact h270
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h9smul
    have h30 : (3 : ℕ) • P ≠ 0 := hnot 3 (by norm_num)
    have h3smul : (3 : ℕ) • ((3 : ℕ) • P) ≠ 0 := by
      rw [← mul_nsmul]
      norm_num
      exact hnot 9 (by norm_num)
    have hdvd' : addOrderOf ((3 : ℕ) • P) ∣ 3 ^ 2 := by
      rw [show (3 : ℕ) ^ 2 = 9 by norm_num]
      exact hdvd
    rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
        hdvd' with ⟨k, hk2, hkval⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · exfalso
      apply h30
      have hone := addOrderOf_nsmul_eq_zero ((3 : ℕ) • P)
      rw [hkval, pow_zero, one_nsmul] at hone
      exact hone
    · exfalso
      apply h3smul
      have hthree := addOrderOf_nsmul_eq_zero ((3 : ℕ) • P)
      rwa [hkval, pow_one] at hthree
    · rw [hkval]
      norm_num
  -- the order-nine relation and its parametrization
  have hnine := orderNinePolynomial_eq_zero_of_marked_order
    b c hb h00 horder9
  have hc := c_ne_zero_of_marked_order_nine b c hb h00 horder9
  have hbc := parameters_ne_of_marked_order_nine b c hb h00 horder9
  obtain ⟨f, hcparam, hbparam⟩ :
      ∃ f : ℚ, c = f ^ 2 * (f - 1) ∧
        b = c * (f ^ 2 - f + 1) :=
    ⟨orderNineParameterD b c,
      (orderNine_parameterization b c hc hbc hnine).1,
      (orderNine_parameterization b c hc hbc hnine).2⟩
  have hbval : b = nineB f := by
    rw [nineB, hbparam, hcparam]
  have hcval : c = nineC f := by
    rw [nineC]
    exact hcparam
  subst hbval
  subst hcval
  have hf0 : f ≠ 0 := by
    intro h0
    apply hc
    rw [nineC, h0]
    ring
  have hf1 : f ≠ 1 := by
    intro h1
    apply hc
    rw [nineC, h1]
    ring
  have hK : f ^ 3 - 6 * f ^ 2 + 3 * f + 1 ≠ 0 := by
    intro hzero
    have hΔ0 : (tateNormalCurve (nineB f) (nineC f)).Δ = 0 := by
      rw [orderNine_Δ, hzero, mul_zero]
    have hΔne : (tateNormalCurve (nineB f) (nineC f)).Δ ≠ 0 := by
      rw [← hdisc]
      exact mul_ne_zero (pow_ne_zero 12 hu) E.isUnit_Δ.ne_zero
    exact hΔne hΔ0
  -- transported order of the point itself
  have horder27 : addOrderOf (e P) = 27 := by
    have hpres : addOrderOf (e P) = addOrderOf P := by
      apply Nat.dvd_antisymm
      · exact addOrderOf_map_dvd e.toAddMonoidHom P
      · conv_lhs => rw [← e.symm_apply_apply P]
        exact addOrderOf_map_dvd e.symm.toAddMonoidHom (e P)
    rw [hpres, h27]
  refine ⟨f, u, hf0, hf1, hK, hu, h00, e, heQ, hdisc, hc₄,
    horder27, ?_⟩
  rw [← map_nsmul]
  exact heQ

end MazurTorsion.Kubert

/- If P has exact order 27, let Q = 3P and T = 3Q. In the order-nine
   coordinates for Q, the flex line at T is
   y = (f^2 - 1)x - f^2(f - 1)^2.
   Evaluating the line difference at -Q gives f^4(f-1), which must be a
   cube by the chord and tangent identities below. Dividing out f^3 and
   writing f = m/n in lowest terms makes m, n, m-n three nonzero cubes. -/

namespace MazurTorsion.Kubert.Flex

private lemma not_cube_integer (m n r : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) (hd : m-n ≠ 0)
    (hc : IsCoprime m n) (he : m*(m-n)*n = r^3) : False := by
  have h1 : IsCoprime (m-n) n := by
    simpa [sub_eq_add_neg] using hc.add_mul_right_left (-1)
  have h2 : IsCoprime m (m-n) := by
    simpa [sub_eq_neg_add] using hc.neg_right.add_mul_right_right 1
  have odd3 : Odd 3 := ⟨1,rfl⟩
  obtain ⟨⟨s,hs⟩,⟨b,hb⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd
    (hc.mul_left h1) odd3 he
  obtain ⟨⟨c,hc'⟩,⟨a,ha⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd h2 odd3 hs
  apply fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree a b c
  · intro h
    apply hd
    rw [ha,h]
    norm_num
  · intro h
    apply hn
    rw [hb,h]
    norm_num
  · intro h
    apply hm
    rw [hc',h]
    norm_num
  linarith

lemma not_cube (f r : ℚ) (hf0 : f ≠ 0) (hf1 : f ≠ 1)
    (h : f*(f-1) = r^3) : False := by
  let m := f.num
  let n := (f.den:ℤ)
  have hf : f = (m:ℚ) / n := f.num_div_den.symm
  have hn : n ≠ 0 := by unfold n; exact_mod_cast f.den_ne_zero
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have hd : m-n ≠ 0 := by
    intro e
    rw [sub_eq_zero] at e
    exact hf1 (by rw [hf,e,div_self hn'])
  have he : ((m*(m-n)*n:ℤ):ℚ) = (r*n)^3 := by
    rw [hf] at h
    push_cast
    field_simp at h
    linear_combination (n:ℚ)*h
  have he' : m*(m-n)*n = (r*n).num^3 := by
    simpa only [Rat.num_pow,Rat.num_intCast] using congrArg Rat.num he
  exact not_cube_integer m n _ (Rat.num_ne_zero.mpr hf0) hn hd f.isCoprime_num_den he'

end MazurTorsion.Kubert.Flex

namespace MazurTorsion.Kubert.Flex
open WeierstrassCurve WeierstrassCurve.Affine

/- The function L = y - (a*x + d) cuts out the flex at abscissa c.
   Intersection of any other line with the cubic gives a cube as
   product of the three L-values, counting a repeated point twice. -/
def L (a d x y : ℚ) := y - (a*x+d)

private lemma cubes_of_lines {m b a d c x y z : ℚ}
    (he : ∀ t : ℚ, m*t+b=a*t+d → (t-x)*(t-y)*(t-z)=(t-c)^3) :
    L a d x (m*x+b) * L a d y (m*y+b) * L a d z (m*z+b) =
      L a d c (m*c+b)^3 := by
  unfold L
  by_cases h : m = a
  · rw [h]
    ring
  let t := (d-b)/(m-a)
  have eq : m*t+b=a*t+d := by
    have hn := sub_ne_zero.mpr h
    unfold t
    field_simp
    ring
  have aux (w : ℚ) : m*w+b - (a*w+d) = (a-m)*(t-w) := by
    linear_combination eq
  rw [aux,aux,aux,aux]
  linear_combination (a-m)^3 * he t eq

private lemma eval_line (W : Affine ℚ) (x y m t : ℚ) :
    (W.addPolynomial x y m).eval t = W.polynomial.evalEval t (m*(t-x)+y) := by
  rw [evalEval_polynomial]
  simp [addPolynomial,linePolynomial,polynomial]
  ring

private lemma line_product {W : Affine ℚ} {a d c x y z w : ℚ}
    (flex : ∀ t : ℚ, W.polynomial.evalEval t (a*t+d) = -(t-c)^3)
    (h₁ : W.Equation x y) (h₂ : W.Equation z w)
    (hn : ¬(x=z ∧ y=W.negY z w)) :
    let m := W.slope x z y w
    ∃ r : ℚ, L a d x y * L a d z w * L a d (W.addX x z m) (W.negAddY x z y m) = r^3 := by
  intro m
  let b := y-m*x
  have hl (t : ℚ) : m*t+b = m*(t-x)+y := by unfold b;ring
  have h1 : m*x+b = y := by unfold b;ring
  have h2 : m*z+b = w := by
    by_cases h : x=z
    · rw [← h,h1]
      exact Y_eq_of_Y_ne h₁ h₂ h (fun hy => hn ⟨h,hy⟩)
    · rw [hl]
      unfold m
      rw [slope_of_X_ne h]
      field_simp
      ring
  have h3 : m * W.addX x z m + b = W.negAddY x z y m := hl _
  have ha : ∀ t : ℚ, m*t+b = a*t+d →
      (t-x)*(t-z)*(t-W.addX x z m) = (t-c)^3 := by
    intro t ht
    have h := congrArg (Polynomial.eval t) (addPolynomial_slope h₁ h₂ hn)
    change (W.addPolynomial x y m).eval t =
      Polynomial.eval t (-( (Polynomial.X - Polynomial.C x) *
      (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (W.addX x z m)))) at h
    rw [eval_line, ← hl, ht, flex] at h
    simpa only [Polynomial.eval_neg,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C,neg_inj] using h.symm
  have hp := cubes_of_lines ha
  rw [h1,h2,h3] at hp
  exact ⟨_,hp⟩

private lemma pair_product {W : Affine ℚ} {a d c x y : ℚ}
    (flex : ∀ t : ℚ, W.polynomial.evalEval t (a*t+d) = -(t-c)^3)
    (h : W.Equation x y) :
    L a d x y * L a d x (W.negY x y) = -(x-c)^3 := by
  rw [← flex, evalEval_polynomial]
  rw [equation_iff] at h
  unfold L negY
  linear_combination -h

private lemma line_value {W : Affine ℚ} {a d c x y z w X Y : ℚ}
    (flex : ∀ t : ℚ, W.polynomial.evalEval t (a*t+d) = -(t-c)^3)
    {h₁ : W.Nonsingular x y} {h₂ : W.Nonsingular z w} {h₃ : W.Nonsingular X Y}
    (he : Point.some x y h₁ + Point.some z w h₂ = Point.some X Y h₃) :
    ∃ r : ℚ, L a d x y * L a d z w * L a d X (W.negY X Y) = r^3 := by
  have hn : ¬(x=z ∧ y=W.negY z w) := by
    rintro ⟨hx,hy⟩
    rw [Point.add_of_Y_eq hx hy] at he
    cases he
  rw [Point.add_some hn, Point.some.injEq] at he
  obtain ⟨r,hr⟩ := line_product flex h₁.1 h₂.1 hn
  refine ⟨r,?_⟩
  rw [← he.1, ← he.2, addY, negY_negY]
  exact hr

private lemma cube_law {A B C D s u v : ℚ} (hn : A ≠ 0) (hs : s ≠ 0)
    (hp : B*C = -s^3) (h1 : A*A*C = u^3) (h2 : A*B*D = v^3) :
    ∃ r : ℚ, D = r^3 := by
  refine ⟨-(u*v)/(A*s),?_⟩
  field_simp
  linear_combination -v^3 * h1 - (A*A*C) * h2 + (A^3*D) * hp

private lemma away {W : Affine ℚ} {x y c b : ℚ} {h : W.Nonsingular x y}
    {hT : W.Nonsingular c b} (ht : (3:ℕ) • Point.some c b hT = 0)
    (hp : (3:ℕ) • Point.some x y h ≠ 0) : x-c ≠ 0 := by
  intro bad
  apply hp
  rcases (Point.X_eq_iff (h₁ := h) (h₂ := hT)).mp (sub_eq_zero.mp bad) with he|he
  · rw [he,ht]
  · rw [he]
    calc
      _ = -((3:ℕ) • Point.some c b hT) := by abel
      _ = 0 := by rw [ht,neg_zero]

lemma triple_flex {W : Affine ℚ} {a d c b X Y : ℚ}
    (flex : ∀ t : ℚ, W.polynomial.evalEval t (a*t+d) = -(t-c)^3)
    (hT : W.Nonsingular c b) (ht : (3:ℕ) • Point.some c b hT = 0)
    {hQ : W.Nonsingular X Y}
    (P : W.Point) (ho : addOrderOf P = 27)
    (he : (3:ℕ) • P = Point.some X Y hQ) :
    ∃ r : ℚ, L a d X (W.negY X Y) = r^3 := by
  have hn (n : ℕ) (h : ¬27 ∣ n) : n • P ≠ 0 := by
    intro e
    exact h (ho ▸ addOrderOf_dvd_of_nsmul_eq_zero e)
  have h30 := hn 3 (by decide)
  have h60 : (3:ℕ) • (P+P) ≠ 0 := by
    rw [← two_nsmul,← mul_nsmul]
    exact hn 6 (by decide)
  rw [show (3:ℕ) • P = P+(P+P) by abel] at he
  cases hR : P+P with
  | zero =>
    rw [hR] at h60
    exact (h60 (nsmul_zero _)).elim
  | some z w h₂ =>
    rw [hR] at he h60
    cases P with
    | zero => exact (h30 (nsmul_zero _)).elim
    | some x y h₁ =>
      obtain ⟨u,h1⟩ := line_value flex hR
      obtain ⟨v,h2⟩ := line_value flex he
      have hp := pair_product flex h₂.1
      have ha : L a d x y ≠ 0 := by
        intro bad
        have hh := pair_product flex h₁.1
        rw [bad,zero_mul] at hh
        exact (neg_ne_zero.mpr (pow_ne_zero 3 (away ht h30))) hh.symm
      exact cube_law ha (away ht h60) hp h1 h2

end MazurTorsion.Kubert.Flex

open MazurTorsion.Kubert WeierstrassCurve WeierstrassCurve.Affine in
set_option maxHeartbeats 700000 in
theorem Conjectures.CenterManuscripts.MazurOrderTwentySeven : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, addOrderOf P ≠ 27) := by
  intro E _ P h27
  obtain ⟨f,u,hf0,hf1,_,_,h00,e,_,_,_,ho,hQ⟩ :=
    orderTwentySeven_family_package E P h27
  let W := (tateNormalCurve (nineB f) (nineC f)).toAffine
  have hb : nineB f ≠ 0 := by
    unfold nineB
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hf0) (sub_ne_zero.mpr hf1))
      (show f^2-f+1 ≠ 0 by nlinarith [sq_nonneg (2*f-1)])
  obtain ⟨hT,h3⟩ := three_nsmul_origin_coordinates (nineB f) (nineC f) hb h00
  have ht : (3:ℕ) • Point.some _ _ hT = 0 := by
    rw [← h3, ← hQ, ← mul_nsmul, ← mul_nsmul, show 3 * 3 * 3 = (27:ℕ) by decide,
      ← ho,addOrderOf_nsmul_eq_zero]
  have hflex : ∀ t : ℚ, W.polynomial.evalEval t ((f^2-1)*t+(-(f^2*(f-1)^2))) =
      -(t-nineC f)^3 := by
    intro t
    rw [evalEval_polynomial]
    simp only [W,tateNormalCurve,nineB,nineC]
    ring
  obtain ⟨r,hr⟩ := Flex.triple_flex hflex hT ht (e P) ho hQ
  have he : f^4*(f-1) = r^3 := by
    rw [← hr]
    simp only [Flex.L,negY,W,tateNormalCurve,nineB,nineC]
    ring
  apply Flex.not_cube f (r/f) hf0 hf1
  field_simp
  linear_combination he
