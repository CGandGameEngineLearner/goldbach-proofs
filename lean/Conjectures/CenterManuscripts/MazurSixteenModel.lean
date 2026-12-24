import Mathlib

/- Port of two files from https://github.com/Vilin97/MazurTheorem
   revision 9327963d4ec14fba49c7b14b004fd00707ffc2e9, Apache-2.0
   MazurTorsion/EllipticCurve/VariableChange.lean
   MazurTorsion/Kubert/OrderSixteenReduction.lean
   Changes for version 4.36 and the specified model theorem
   Combined imports, retained the coordinate reduction only, and replaced
   the final obstruction by the two explicit rational witnesses.
   License at https://www.apache.org/licenses/LICENSE-2.0
-/
/-
Copyright (c) 2026 Kevin Buzzard, Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, Claude, Vasily Ilin
-/






/-!
# Isomorphism of point groups induced by a change of variables

This file is ported from Michael Stoll's Apache-2.0 `EllipticCurves` project at commit
`3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f`.

The derivative-transport and singular-cubic nonsingular-locus equivalence are local extensions.
They generalize the ported point equivalence beyond elliptic equations while retaining the
original admissible change-of-variables formulas and attribution.

Mathlib's affine `Point` API provides the group homomorphism induced by a change of the base
field for a fixed Weierstrass curve, but not the isomorphism of Mordell--Weil groups induced by
an admissible change of variables between two different curves. For
`C : WeierstrassCurve.VariableChange F`, the admissible change

`(x, y) ↦ (u²x + r, u³y + u²sx + t)`

gives the group isomorphism
`WeierstrassCurve.Affine.Point.equivVariableChange : (C • W).Point ≃+ W.Point`.
Its inverse is the explicit change of variables `C⁻¹`.
-/

noncomputable section

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

/-! ### Transformation of the group-law formulae under a change of variables -/

lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field

/-- The image of a pair of points under the change of variables satisfies the `y₁ = -y₂`
degeneracy condition only if the original pair does. -/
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

/-- A point `(x, y)` lies on `C • W` if and only if `(u²x + r, u³y + u²sx + t)` lies on `W`. -/
lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

/-- The `Y`-derivative of a Weierstrass equation under an admissible change of variables.
This formula does not require either equation to be elliptic. -/
lemma variableChange_polynomialY (x y : F) :
    W.toAffine.polynomialY.evalEval ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) =
      (C.u : F) ^ 3 * (C • W).toAffine.polynomialY.evalEval x y := by
  simp only [Affine.evalEval_polynomialY, variableChange_a₁, variableChange_a₃,
    Units.val_inv_eq_inv_val]
  field

/-- The `X`-derivative of a Weierstrass equation under an admissible change of variables.
The correction term is the chain-rule contribution from the `sx` term in the new `Y` coordinate.
This formula does not require either equation to be elliptic. -/
lemma variableChange_polynomialX (x y : F) :
    W.toAffine.polynomialX.evalEval ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) =
      (C.u : F) ^ 4 * (C • W).toAffine.polynomialX.evalEval x y -
        C.s * ((C.u : F) ^ 3 * (C • W).toAffine.polynomialY.evalEval x y) := by
  simp only [Affine.evalEval_polynomialX, Affine.evalEval_polynomialY, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, variableChange_a₄,
    Units.val_inv_eq_inv_val]
  field

/-- An admissible change of variables identifies the nonsingular loci even when the common
Weierstrass cubic is singular. -/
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

/-! ### The induced isomorphism of point groups -/

namespace Point

/-- The underlying point map of the change of variables, sending `0` to `0`. -/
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

/-- Transport of the affine point group along an equality of Weierstrass curves. -/
def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h
  exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h
  rfl

/-- The group homomorphism induced by the admissible change of variables. -/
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

/-- The point-group isomorphism induced by the admissible change of variables. -/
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

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
namespace SixteenModel

open scoped WeierstrassCurve.Affine

def normalizedCurve (a b : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, a, 0, b, 0⟩

private lemma normalized_curve_equation
    {a b x y : ℚ}
    (h : (normalizedCurve a b).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
  have heq := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simpa [normalizedCurve] using heq

private lemma normalized_duplication_identity_algebra
    {a b x y x₂ : ℚ} (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x)
    (hx₂ :
      x₂ =
        ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 -
          a - 2 * x) :
    x₂ * (2 * y) ^ 2 = (x ^ 2 - b) ^ 2 := by
  rw [hx₂]
  field_simp [hy]
  linear_combination -4 * (a + 2 * x) * hcurve

lemma normalized_duplication_identity_of_double
    {a b x y x₂ y₂ : ℚ}
    [_hE : (normalizedCurve a b).IsElliptic]
    (hP : (normalizedCurve a b).toAffine.Nonsingular x y)
    (hP₂ : (normalizedCurve a b).toAffine.Nonsingular x₂ y₂)
    (hdouble :
      (2 : ℕ) •
          WeierstrassCurve.Affine.Point.some x y hP =
        WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂) :
    x₂ * (2 * y) ^ 2 = (x ^ 2 - b) ^ 2 := by
  let W := normalizedCurve a b
  have hy : y ≠ W.toAffine.negY x y := by
    intro hy
    have hzero :
        (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hP = 0 := by
      rw [two_nsmul,
        WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy]
    rw [hzero] at hdouble
    exact WeierstrassCurve.Affine.Point.some_ne_zero hP₂ hdouble.symm
  have hy0 : y ≠ 0 := by
    intro hy0
    apply hy
    simp [W, normalizedCurve, WeierstrassCurve.Affine.negY, hy0]
  let ℓ := W.toAffine.slope x x y y
  have hadd :=
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne
      (W := W.toAffine) (h₁ := hP) hy
  have hx₂ : W.toAffine.addX x x ℓ = x₂ := by
    have hsum :
        WeierstrassCurve.Affine.Point.some x y hP +
            WeierstrassCurve.Affine.Point.some x y hP =
          WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂ := by
      simpa [two_nsmul] using hdouble
    exact (WeierstrassCurve.Affine.Point.some.inj
      (hadd.symm.trans hsum)).1
  have hℓ :
      ℓ = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
    dsimp [ℓ]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    simp only [WeierstrassCurve.Affine.negY]
    simp [W, normalizedCurve]
    ring
  apply normalized_duplication_identity_algebra hy0
    (normalized_curve_equation hP)
  rw [← hx₂]
  simp only [WeierstrassCurve.Affine.addX]
  rw [hℓ]
  simp [W, normalizedCurve]
  ring
private lemma sextic_solution_of_square_relation
    {n ξ : ℚ} (hn : n ≠ 0) (hξ : ξ ≠ 0) (hnOne : n ^ 2 ≠ 1)
    (hsquare :
      (n * (ξ ^ 2 + 1) - 2 * n ^ 3 * ξ) ^ 2 =
        (ξ * (n ^ 4 - 1)) ^ 2) :
    ∃ N V : ℚ, N ≠ 0 ∧ N ^ 2 ≠ 1 ∧
      V ^ 2 =
        (N ^ 2 - 1) * (N ^ 2 + 1) *
          (N ^ 2 + 2 * N - 1) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with hplus | hminus
  · have hnPlus : n + 1 ≠ 0 := by
      intro hnPlus
      apply hnOne
      have hnNeg : n = -1 := by linarith
      rw [hnNeg]
      norm_num
    have hlinear :
        n * (ξ ^ 2 + 1) =
          ξ * (2 * n ^ 3 + n ^ 4 - 1) := by
      linear_combination hplus
    refine ⟨n, n * (ξ ^ 2 - 1) / (ξ * (n + 1)),
      hn, hnOne, ?_⟩
    field_simp [hξ, hnPlus]
    linear_combination
      (n * (ξ ^ 2 + 1) +
        ξ * (2 * n ^ 3 + n ^ 4 - 1)) * hlinear
  · have hnMinus : 1 - n ≠ 0 := by
      intro hnMinus
      apply hnOne
      have hnPos : n = 1 := by linarith
      rw [hnPos]
      norm_num
    have hlinear :
        n * (ξ ^ 2 + 1) =
          ξ * (2 * n ^ 3 - n ^ 4 + 1) := by
      linear_combination hminus
    refine ⟨-n, (-n) * (ξ ^ 2 - 1) / (ξ * (1 - n)),
      neg_ne_zero.mpr hn, ?_, ?_⟩
    · simpa only [neg_sq] using hnOne
    · field_simp [hξ, hnMinus]
      linear_combination
        (n * (ξ ^ 2 + 1) +
          ξ * (2 * n ^ 3 - n ^ 4 + 1)) * hlinear

lemma square_relation_of_scaled_duplication
    {n s ξ : ℚ}
    (hP : 4 * s ^ 2 * n ^ 4 = (n ^ 2 - 1) ^ 4)
    (hR :
      4 * n ^ 2 * (ξ ^ 3 + (s ^ 2 - 2) * ξ ^ 2 + ξ) =
        (ξ ^ 2 - 1) ^ 2) :
    (n * (ξ ^ 2 + 1) - 2 * n ^ 3 * ξ) ^ 2 =
      (ξ * (n ^ 4 - 1)) ^ 2 := by
  linear_combination ξ ^ 2 * hP - n ^ 2 * hR

theorem sextic_of_scaled_duplication
    {n s ξ : ℚ} (hn : n ≠ 0) (hξ : ξ ≠ 0)
    (hnOne : n ^ 2 ≠ 1)
    (hP : 4 * s ^ 2 * n ^ 4 = (n ^ 2 - 1) ^ 4)
    (hR :
      4 * n ^ 2 * (ξ ^ 3 + (s ^ 2 - 2) * ξ ^ 2 + ξ) =
        (ξ ^ 2 - 1) ^ 2) :
    ∃ N V : ℚ, N ≠ 0 ∧ N ^ 2 ≠ 1 ∧ V^2 = (N^2-1)*(N^2+1)*(N^2+2*N-1) := by
  have hsquare :=
    square_relation_of_scaled_duplication hP hR
  obtain ⟨N, V, hN, hNOne, hV⟩ :=
    sextic_solution_of_square_relation hn hξ hnOne hsquare
  exact ⟨N, V, hN, hNOne, hV⟩

private lemma first_scaled_identity
    {n s t : ℚ}
    (hcurve : t ^ 2 = n ^ 6 + (s ^ 2 - 2) * n ^ 4 + n ^ 2)
    (hdup : 4 * t ^ 2 = (n ^ 4 - 1) ^ 2) :
    4 * s ^ 2 * n ^ 4 = (n ^ 2 - 1) ^ 4 := by
  nlinarith [hcurve, hdup]

private lemma second_scaled_identity
    {n s ξ η : ℚ}
    (hcurve : η ^ 2 = ξ ^ 3 + (s ^ 2 - 2) * ξ ^ 2 + ξ)
    (hdup : 4 * n ^ 2 * η ^ 2 = (ξ ^ 2 - 1) ^ 2) :
    4 * n ^ 2 * (ξ ^ 3 + (s ^ 2 - 2) * ξ ^ 2 + ξ) =
      (ξ ^ 2 - 1) ^ 2 := by
  linear_combination -4 * n ^ 2 * hcurve + hdup

private lemma quotient_square_of_duplication
    {b x y x₂ : ℚ} (hy : y ≠ 0)
    (hdup : x₂ * (2 * y) ^ 2 = (x ^ 2 - b) ^ 2) :
    ((x ^ 2 - b) / (2 * y)) ^ 2 = x₂ := by
  field_simp [hy]
  nlinarith [hdup]

private theorem sextic_of_normalized_chain_aux
    {a b xR yR xP yP xQ yQ f g : ℚ}
    (hRcurve : yR ^ 2 = xR ^ 3 + a * xR ^ 2 + b * xR)
    (hPcurve : yP ^ 2 = xP ^ 3 + a * xP ^ 2 + b * xP)
    (hQcurve : yQ ^ 2 = xQ ^ 3 + a * xQ ^ 2 + b * xQ)
    (hRP : xP * (2 * yR) ^ 2 = (xR ^ 2 - b) ^ 2)
    (hPQ : xQ * (2 * yP) ^ 2 = (xP ^ 2 - b) ^ 2)
    (hb : b = xQ ^ 2)
    (hf : f ^ 2 = xP) (hg : g ^ 2 = xQ)
    (hxR : xR ≠ 0) (hxP : xP ≠ 0) (hxQ : xQ ≠ 0)
    (hxPQ : xP ≠ xQ) :
    ∃ N V : ℚ, N ≠ 0 ∧ N ^ 2 ≠ 1 ∧ V^2 = (N^2-1)*(N^2+1)*(N^2+2*N-1) := by
  have hf0 : f ≠ 0 := by
    intro hf0
    apply hxP
    rw [← hf, hf0]
    norm_num
  have hg0 : g ≠ 0 := by
    intro hg0
    apply hxQ
    rw [← hg, hg0]
    norm_num
  have hbg : b = g ^ 4 := by
    rw [hb, ← hg]
    ring
  let n : ℚ := f / g
  let s : ℚ := yQ / g ^ 3
  let ξ : ℚ := xR / g ^ 2
  let t : ℚ := yP / g ^ 3
  let η : ℚ := yR / g ^ 3
  have hn : n ≠ 0 := div_ne_zero hf0 hg0
  have hξ : ξ ≠ 0 := div_ne_zero hxR (pow_ne_zero 2 hg0)
  have hnOne : n ^ 2 ≠ 1 := by
    intro hnOne
    apply hxPQ
    rw [← hf, ← hg]
    dsimp [n] at hnOne
    field_simp [hg0] at hnOne
    exact hnOne
  have haScaled : a = g ^ 2 * (s ^ 2 - 2) := by
    dsimp [s]
    field_simp [hg0]
    rw [← hg, hbg] at hQcurve
    nlinarith [hQcurve]
  have hsCoeff : s ^ 2 - 2 = a / g ^ 2 := by
    rw [haScaled]
    field_simp [hg0]
  have hPscaled :
      t ^ 2 = n ^ 6 + (s ^ 2 - 2) * n ^ 4 + n ^ 2 := by
    rw [hsCoeff]
    dsimp [t, n]
    field_simp [hg0]
    rw [← hf, hbg] at hPcurve
    nlinarith [hPcurve]
  have hPQscaled :
      4 * t ^ 2 = (n ^ 4 - 1) ^ 2 := by
    dsimp [t, n]
    field_simp [hg0]
    rw [← hg, ← hf, hbg] at hPQ
    nlinarith [hPQ]
  have hPidentity : 4 * s ^ 2 * n ^ 4 = (n ^ 2 - 1) ^ 4 :=
    first_scaled_identity hPscaled hPQscaled
  have hRscaled :
      η ^ 2 = ξ ^ 3 + (s ^ 2 - 2) * ξ ^ 2 + ξ := by
    rw [hsCoeff]
    dsimp [η, ξ]
    field_simp [hg0]
    rw [hbg] at hRcurve
    nlinarith [hRcurve]
  have hRPscaled :
      4 * n ^ 2 * η ^ 2 = (ξ ^ 2 - 1) ^ 2 := by
    dsimp [n, η, ξ]
    field_simp [hg0]
    rw [← hf, hbg] at hRP
    ring_nf at hRP ⊢
    exact hRP
  have hRidentity :
      4 * n ^ 2 * (ξ ^ 3 + (s ^ 2 - 2) * ξ ^ 2 + ξ) =
        (ξ ^ 2 - 1) ^ 2 :=
    second_scaled_identity hRscaled hRPscaled
  exact sextic_of_scaled_duplication hn hξ hnOne hPidentity hRidentity

theorem sextic_of_normalized_chain
    {a b xR yR xP yP xQ yQ : ℚ}
    (hRcurve : yR ^ 2 = xR ^ 3 + a * xR ^ 2 + b * xR)
    (hPcurve : yP ^ 2 = xP ^ 3 + a * xP ^ 2 + b * xP)
    (hQcurve : yQ ^ 2 = xQ ^ 3 + a * xQ ^ 2 + b * xQ)
    (hRP : xP * (2 * yR) ^ 2 = (xR ^ 2 - b) ^ 2)
    (hPQ : xQ * (2 * yP) ^ 2 = (xP ^ 2 - b) ^ 2)
    (hQT : (xQ ^ 2 - b) ^ 2 = 0)
    (hxR : xR ≠ 0) (hxP : xP ≠ 0) (hxQ : xQ ≠ 0)
    (hyR : yR ≠ 0) (hyP : yP ≠ 0)
    (hxPQ : xP ≠ xQ) :
    ∃ N V : ℚ, N ≠ 0 ∧ N ^ 2 ≠ 1 ∧ V^2 = (N^2-1)*(N^2+1)*(N^2+2*N-1) := by
  have hb : b = xQ ^ 2 := by
    nlinarith [sq_nonneg (xQ ^ 2 - b)]
  have hf :
      ((xR ^ 2 - b) / (2 * yR)) ^ 2 = xP :=
    quotient_square_of_duplication hyR hRP
  have hg :
      ((xP ^ 2 - b) / (2 * yP)) ^ 2 = xQ :=
    quotient_square_of_duplication hyP hPQ
  exact sextic_of_normalized_chain_aux
    hRcurve hPcurve hQcurve hRP hPQ hb hf hg
    hxR hxP hxQ hxPQ

private lemma normalized_point_eq_origin_of_x_eq_zero
    {a b x y : ℚ}
    (h : (normalizedCurve a b).toAffine.Nonsingular x y)
    (h00 : (normalizedCurve a b).toAffine.Nonsingular 0 0)
    (hx : x = 0) :
    WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some 0 0 h00 := by
  have hcurve := normalized_curve_equation h
  have hy : y = 0 := by
    rw [hx] at hcurve
    norm_num at hcurve
    nlinarith [sq_nonneg y]
  exact WeierstrassCurve.Affine.Point.some_eq_some
    (normalizedCurve a b) hx hy

private lemma normalized_origin_double_eq_zero
    {a b : ℚ} [_hEll : (normalizedCurve a b).IsElliptic]
    (h00 : (normalizedCurve a b).toAffine.Nonsingular 0 0) :
    (2 : ℕ) •
        WeierstrassCurve.Affine.Point.some 0 0 h00 = 0 := by
  rw [two_nsmul,
    WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
  simp [normalizedCurve, WeierstrassCurve.Affine.negY]

theorem normalizedCurve_sextic
    (a b : ℚ) [hEll : (normalizedCurve a b).IsElliptic]
    (h00 : (normalizedCurve a b).toAffine.Nonsingular 0 0)
    (R : (normalizedCurve a b).toAffine.Point)
    (hRorder : addOrderOf R = 16)
    (hlast :
      (8 : ℕ) • R =
        WeierstrassCurve.Affine.Point.some 0 0 h00) :
    ∃ N V : ℚ, N ≠ 0 ∧ N ^ 2 ≠ 1 ∧ V^2 = (N^2-1)*(N^2+1)*(N^2+2*N-1) := by
  let W := normalizedCurve a b
  let T : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  let P : W.toAffine.Point := (2 : ℕ) • R
  let Q : W.toAffine.Point := (2 : ℕ) • P
  have hPorder : addOrderOf P = 8 := by
    dsimp [P]
    rw [addOrderOf_nsmul' R (by norm_num), hRorder]
    norm_num
  have hQorder : addOrderOf Q = 4 := by
    dsimp [Q]
    rw [addOrderOf_nsmul' P (by norm_num), hPorder]
    norm_num
  have hR0 : R ≠ 0 := by
    intro hR0
    rw [hR0, addOrderOf_zero] at hRorder
    norm_num at hRorder
  have hP0 : P ≠ 0 := by
    intro hP0
    rw [hP0, addOrderOf_zero] at hPorder
    norm_num at hPorder
  have hQ0 : Q ≠ 0 := by
    intro hQ0
    rw [hQ0, addOrderOf_zero] at hQorder
    norm_num at hQorder
  have hPQne : P ≠ Q := by
    intro hPQ
    rw [hPQ, hQorder] at hPorder
    norm_num at hPorder
  have hQTpoint : (2 : ℕ) • Q = T := by
    dsimp [Q, P, T]
    calc
      (2 : ℕ) • ((2 : ℕ) • ((2 : ℕ) • R)) =
          (8 : ℕ) • R := by abel
      _ = WeierstrassCurve.Affine.Point.some 0 0 h00 := hlast
  have hTdouble : (2 : ℕ) • T = 0 := by
    dsimp [T, W]
    exact normalized_origin_double_eq_zero h00
  obtain ⟨xR, yR, hRns, hRxy⟩ :
      ∃ (x y : ℚ) (h : W.toAffine.Nonsingular x y),
        R = WeierstrassCurve.Affine.Point.some x y h := by
    cases hcase : R with
    | zero => exact (hR0 hcase).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  obtain ⟨xP, yP, hPns, hPxy⟩ :
      ∃ (x y : ℚ) (h : W.toAffine.Nonsingular x y),
        P = WeierstrassCurve.Affine.Point.some x y h := by
    cases hcase : P with
    | zero => exact (hP0 hcase).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  obtain ⟨xQ, yQ, hQns, hQxy⟩ :
      ∃ (x y : ℚ) (h : W.toAffine.Nonsingular x y),
        Q = WeierstrassCurve.Affine.Point.some x y h := by
    cases hcase : Q with
    | zero => exact (hQ0 hcase).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  have hRPpoint :
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some xR yR hRns =
        WeierstrassCurve.Affine.Point.some xP yP hPns := by
    have hdef : (2 : ℕ) • R = P := rfl
    simpa only [hRxy, hPxy] using hdef
  have hPQpoint :
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some xP yP hPns =
        WeierstrassCurve.Affine.Point.some xQ yQ hQns := by
    have hdef : (2 : ℕ) • P = Q := rfl
    simpa only [hPxy, hQxy] using hdef
  have hQTcoord :
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some xQ yQ hQns =
        WeierstrassCurve.Affine.Point.some 0 0 h00 := by
    simpa only [hQxy, T] using hQTpoint
  have hxR : xR ≠ 0 := by
    intro hxR
    have hsome :=
      normalized_point_eq_origin_of_x_eq_zero hRns h00 hxR
    have hRT : R = T := by
      dsimp [T]
      rw [hRxy]
      exact hsome
    apply hP0
    dsimp [P]
    rw [hRT, hTdouble]
  have hxP : xP ≠ 0 := by
    intro hxP
    have hsome :=
      normalized_point_eq_origin_of_x_eq_zero hPns h00 hxP
    have hPT : P = T := by
      dsimp [T]
      rw [hPxy]
      exact hsome
    apply hQ0
    dsimp [Q]
    rw [hPT, hTdouble]
  have hxQ : xQ ≠ 0 := by
    intro hxQ
    have hsome :=
      normalized_point_eq_origin_of_x_eq_zero hQns h00 hxQ
    have hQT : Q = T := by
      dsimp [T]
      rw [hQxy]
      exact hsome
    have hbad := hQTpoint
    rw [hQT, hTdouble] at hbad
    exact WeierstrassCurve.Affine.Point.some_ne_zero h00 hbad.symm
  have hyR : yR ≠ 0 := by
    intro hyR
    have hvertical : yR = W.toAffine.negY xR yR := by
      simp [W, normalizedCurve, WeierstrassCurve.Affine.negY, hyR]
    have hzero :
        (2 : ℕ) •
            WeierstrassCurve.Affine.Point.some xR yR hRns = 0 := by
      rw [two_nsmul,
        WeierstrassCurve.Affine.Point.add_self_of_Y_eq hvertical]
    rw [hRPpoint] at hzero
    exact WeierstrassCurve.Affine.Point.some_ne_zero hPns hzero
  have hyP : yP ≠ 0 := by
    intro hyP
    have hvertical : yP = W.toAffine.negY xP yP := by
      simp [W, normalizedCurve, WeierstrassCurve.Affine.negY, hyP]
    have hzero :
        (2 : ℕ) •
            WeierstrassCurve.Affine.Point.some xP yP hPns = 0 := by
      rw [two_nsmul,
        WeierstrassCurve.Affine.Point.add_self_of_Y_eq hvertical]
    rw [hPQpoint] at hzero
    exact WeierstrassCurve.Affine.Point.some_ne_zero hQns hzero
  have hxPQ : xP ≠ xQ := by
    intro hxPQ
    rcases WeierstrassCurve.Affine.Y_eq_of_X_eq
        hPns.1 hQns.1 hxPQ with hy | hy
    · apply hPQne
      rw [hPxy, hQxy]
      exact WeierstrassCurve.Affine.Point.some_eq_some W hxPQ hy
    · have hPnegQ : P = -Q := by
        rw [hPxy, hQxy,
          WeierstrassCurve.Affine.Point.neg_some]
        exact WeierstrassCurve.Affine.Point.some_eq_some W hxPQ hy
      rw [hPnegQ, addOrderOf_neg, hQorder] at hPorder
      norm_num at hPorder
  have hRcurve := normalized_curve_equation hRns
  have hPcurve := normalized_curve_equation hPns
  have hQcurve := normalized_curve_equation hQns
  have hRP :=
    normalized_duplication_identity_of_double hRns hPns hRPpoint
  have hPQ :=
    normalized_duplication_identity_of_double hPns hQns hPQpoint
  have hQT :
      (xQ ^ 2 - b) ^ 2 = 0 := by
    have h :=
      normalized_duplication_identity_of_double hQns h00 hQTcoord
    simpa only [zero_mul] using h.symm
  exact sextic_of_normalized_chain
    hRcurve hPcurve hQcurve hRP hPQ hQT
    hxR hxP hxQ hyR hyP hxPQ

theorem sextic_of_order_sixteen
    (E : WeierstrassCurve ℚ) [hEll : E.IsElliptic]
    (R : E.toAffine.Point) (hRorder : addOrderOf R = 16) :
    ∃ N V : ℚ, N ≠ 0 ∧ N ^ 2 ≠ 1 ∧ V^2 = (N^2-1)*(N^2+1)*(N^2+2*N-1) := by
  let T : E.toAffine.Point := (8 : ℕ) • R
  have hTorder : addOrderOf T = 2 := by
    dsimp [T]
    rw [addOrderOf_nsmul' R (by norm_num), hRorder]
    norm_num
  have hT0 : T ≠ 0 := by
    intro hT0
    rw [hT0, addOrderOf_zero] at hTorder
    norm_num at hTorder
  have hTdouble : (2 : ℕ) • T = 0 := by
    rw [← hTorder]
    exact addOrderOf_nsmul_eq_zero T
  obtain ⟨θ, yT, hTns, hTxy⟩ :
      ∃ (x y : ℚ) (h : E.toAffine.Nonsingular x y),
        T = WeierstrassCurve.Affine.Point.some x y h := by
    cases hcase : T with
    | zero => exact (hT0 hcase).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  have hvertical : yT = E.toAffine.negY θ yT := by
    by_contra hne
    have hnonzero :
        WeierstrassCurve.Affine.Point.some θ yT hTns +
            WeierstrassCurve.Affine.Point.some θ yT hTns ≠ 0 := by
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne]
      exact WeierstrassCurve.Affine.Point.some_ne_zero _
    apply hnonzero
    rw [← two_nsmul, ← hTxy]
    exact hTdouble
  have hvertical' : E.a₃ + θ * E.a₁ + 2 * yT = 0 := by
    rw [WeierstrassCurve.Affine.negY] at hvertical
    linear_combination hvertical
  set C : WeierstrassCurve.VariableChange ℚ :=
    ⟨1, θ, -E.a₁ / 2, yT⟩ with hC
  let W : WeierstrassCurve ℚ := C • E
  have hWa₁ : W.a₁ = 0 := by
    dsimp [W]
    rw [WeierstrassCurve.variableChange_a₁, hC]
    simp
    ring
  have hWa₃ : W.a₃ = 0 := by
    dsimp [W]
    rw [WeierstrassCurve.variableChange_a₃, hC]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    linear_combination hvertical'
  have hWa₆ : W.a₆ = 0 := by
    have heq := hTns.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    dsimp [W]
    rw [WeierstrassCurve.variableChange_a₆, hC]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -heq
  have h00 : W.toAffine.Nonsingular 0 0 := by
    apply W.toAffine.equation_iff_nonsingular.mp
    rw [WeierstrassCurve.Affine.equation_zero]
    exact hWa₆
  let e : W.toAffine.Point ≃+ E.toAffine.Point :=
    WeierstrassCurve.Affine.Point.equivVariableChange E C
  have hmapOrigin :
      e (WeierstrassCurve.Affine.Point.some 0 0 h00) = T := by
    dsimp [e]
    rw [WeierstrassCurve.Affine.Point.equivVariableChange_some, hTxy]
    exact WeierstrassCurve.Affine.Point.some_eq_some E
      (by simp [hC]) (by simp [hC])
  let R₀ : W.toAffine.Point := e.symm R
  have hR₀order : addOrderOf R₀ = 16 := by
    dsimp [R₀]
    rw [AddEquiv.addOrderOf_eq]
    exact hRorder
  have hlast₀ :
      (8 : ℕ) • R₀ =
        WeierstrassCurve.Affine.Point.some 0 0 h00 := by
    apply e.injective
    calc
      e ((8 : ℕ) • R₀) = (8 : ℕ) • R := by simp [R₀]
      _ = T := rfl
      _ = e (WeierstrassCurve.Affine.Point.some 0 0 h00) :=
        hmapOrigin.symm
  let a : ℚ := W.a₂
  let b : ℚ := W.a₄
  have hWnorm : W = normalizedCurve a b := by
    ext <;> simp [normalizedCurve, a, b, hWa₁, hWa₃, hWa₆]
  let eNorm :
      W.toAffine.Point ≃+
        (normalizedCurve a b).toAffine.Point :=
    WeierstrassCurve.Affine.Point.equivOfEq hWnorm
  let S : (normalizedCurve a b).toAffine.Point := eNorm R₀
  let h00Norm :
      (normalizedCurve a b).toAffine.Nonsingular 0 0 :=
    hWnorm ▸ h00
  letI : (normalizedCurve a b).IsElliptic :=
    hWnorm ▸ (inferInstance : W.IsElliptic)
  have hSorder : addOrderOf S = 16 := by
    dsimp [S]
    rw [AddEquiv.addOrderOf_eq]
    exact hR₀order
  have hlastS :
      (8 : ℕ) • S =
        WeierstrassCurve.Affine.Point.some 0 0 h00Norm := by
    calc
      (8 : ℕ) • S = eNorm ((8 : ℕ) • R₀) := by
        rw [map_nsmul]
      _ = eNorm (WeierstrassCurve.Affine.Point.some 0 0 h00) := by
        rw [hlast₀]
      _ = WeierstrassCurve.Affine.Point.some 0 0 h00Norm := by
        dsimp [eNorm, h00Norm]
        rw [WeierstrassCurve.Affine.Point.equivOfEq_some]
  exact normalizedCurve_sextic
    a b h00Norm S hSorder hlastS

end SixteenModel


theorem Conjectures.CenterManuscripts.MazurSixteenModel : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, addOrderOf P = 16 → ∃ x y : ℚ, y^2 = (x^2-1)*(x^2+1)*(x^2+2*x-1) ∧ x ≠ 0 ∧ x^2 ≠ 1) := by
  intro E e P h
  obtain ⟨x, y, hx, hx2, hxy⟩ := SixteenModel.sextic_of_order_sixteen E P h
  exact ⟨x, y, hxy, hx, hx2⟩
