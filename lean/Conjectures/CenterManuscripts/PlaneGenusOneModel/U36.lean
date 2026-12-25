import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions.ForbiddenEmbeddings
import Conjectures.CenterManuscripts.MazurCompositeExclusions.FullFourTorsion
import Conjectures.CenterManuscripts.MazurCompositeExclusions.XZeroTwentyOneDescent
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.DyadicDescent
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.EvenIdeal
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U19
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Halve
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Initial
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U33
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U34
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U35

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB07.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.NBase === -/
section
/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. The diagonal exclusion uses
   the elementary parity of primitive integral homogeneous coordinates.
-/

/- MazurTorsion/EllipticCurve/VariableChange.lean -/
/-
Copyright (c) 2026 Kevin Buzzard, Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, Claude, Vasily Ilin
-/

/- Use the common change of variables, normal form and multiples from level 18. -/


/- MazurTorsion/Kubert/OrderSevenParametrization.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open scoped WeierstrassCurve.Affine


/- MazurTorsion/Kubert/OrderSevenCorrespondence.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

namespace MazurTorsion.Kubert

def orderSevenJNumerator (t : ℚ) : ℚ :=
  (t ^ 2 + 13 * t + 49) * (t ^ 2 + 245 * t + 2401) ^ 3

def orderSevenG7F (s B : ℚ) : ℚ :=
  -678223072849 * B ^ 6 - 678223072849 * s * B ^ 5 - 387556041628 * s * B ^ 6
  - 678223072849 * s ^ 2 * B ^ 4 - 387556041628 * s ^ 2 * B ^ 5 - 90957030178 * s ^ 2 * B ^ 6
  - 678223072849 * s ^ 3 * B ^ 3 - 387556041628 * s ^ 3 * B ^ 4 - 90957030178 * s ^ 3 * B ^ 5
  - 10976181104 * s ^ 3 * B ^ 6 - 678223072849 * s ^ 4 * B ^ 2 - 387556041628 * s ^ 4 * B ^ 3
  - 90957030178 * s ^ 4 * B ^ 4 - 10976181104 * s ^ 4 * B ^ 5 - 695893835 * s ^ 4 * B ^ 6
  - 678223072849 * s ^ 5 * B - 387556041628 * s ^ 5 * B ^ 2 - 90957030178 * s ^ 5 * B ^ 3
  - 10976181104 * s ^ 5 * B ^ 4 - 695893835 * s ^ 5 * B ^ 5 - 20706224 * s ^ 5 * B ^ 6
  - 678223072849 * s ^ 6 - 387556041628 * s ^ 6 * B - 90957030178 * s ^ 6 * B ^ 2
  - 10976181104 * s ^ 6 * B ^ 3 - 695893835 * s ^ 6 * B ^ 4 - 20706224 * s ^ 6 * B ^ 5
  - 196882 * s ^ 6 * B ^ 6 + s ^ 7 * B ^ 7

theorem orderSevenG7F_comm (s B : ℚ) :
    orderSevenG7F s B = orderSevenG7F B s := by
  simp only [orderSevenG7F]
  ring

theorem orderSevenJNumerator_crossDifference (s B : ℚ) :
    orderSevenJNumerator s * B ^ 7 - orderSevenJNumerator B * s ^ 7 =
      (s - B) * orderSevenG7F s B := by
  simp only [orderSevenJNumerator, orderSevenG7F]
  ring

theorem orderSevenG7F_eq_zero_iff_crossMultiply
    {s B : ℚ} (hsB : s ≠ B) :
    orderSevenG7F s B = 0 ↔
      orderSevenJNumerator s * B ^ 7 =
        orderSevenJNumerator B * s ^ 7 := by
  constructor
  · intro hG
    apply sub_eq_zero.mp
    rw [orderSevenJNumerator_crossDifference, hG, mul_zero]
  · intro hJ
    have hprod : (s - B) * orderSevenG7F s B = 0 := by
      rw [← orderSevenJNumerator_crossDifference]
      exact sub_eq_zero.mpr hJ
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hsB)

@[simp]
theorem orderSevenG7F_zero_left (B : ℚ) :
    orderSevenG7F 0 B = -678223072849 * B ^ 6 := by
  simp [orderSevenG7F]

@[simp]
theorem orderSevenG7F_zero_right (s : ℚ) :
    orderSevenG7F s 0 = -678223072849 * s ^ 6 := by
  simp [orderSevenG7F]

theorem orderSevenG7F_zero_left_iff (B : ℚ) :
    orderSevenG7F 0 B = 0 ↔ B = 0 := by
  rw [orderSevenG7F_zero_left]
  norm_num

theorem orderSevenG7F_zero_right_iff (s : ℚ) :
    orderSevenG7F s 0 = 0 ↔ s = 0 := by
  rw [orderSevenG7F_zero_right]
  norm_num

end MazurTorsion.Kubert

/- MazurTorsion/Kubert/OrderSevenHauptmodul.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def orderSevenHauptmodulAt
    (W : WeierstrassCurve ℚ) (x y : ℚ) : ℚ :=
  let d := pointTateParameter W x y
  49 * d * (d - 1) / (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)

theorem orderSevenHauptmodulAt_spec
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {X Y : ℚ} (hns : W.toAffine.Nonsingular X Y)
    (horder : addOrderOf
      (WeierstrassCurve.Affine.Point.some X Y hns :
        W.toAffine.Point) = 7) :
    orderSevenHauptmodulAt W X Y ≠ 0 ∧
      orderSevenJNumerator (orderSevenHauptmodulAt W X Y) * W.Δ =
        W.c₄ ^ 3 * orderSevenHauptmodulAt W X Y ^ 7 := by
  let P : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some X Y hns
  have hnot : ∀ n : ℕ, ¬(7 ∣ n) → (n : ℕ) • P ≠ 0 := by
    intro n hn hzero
    exact hn (horder ▸ addOrderOf_dvd_of_nsmul_eq_zero hzero)
  have hP2 : P + P ≠ 0 := by
    intro h
    exact hnot 2 (by norm_num) (by simpa [two_nsmul] using h)
  have hP3 : P + P + P ≠ 0 := by
    intro h
    exact hnot 3 (by norm_num) (by
      rw [show (3 : ℕ) • P = P + P + P by abel]
      exact h)
  have hnotvertical : Y ≠ W.toAffine.negY X Y := fun h ↦
    hP2 (by
      dsimp only [P]
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq h)
  have hbeta : pointTateBeta W X Y ≠ 0 := by
    intro h
    apply hnotvertical
    rw [WeierstrassCurve.Affine.negY]
    unfold pointTateBeta at h
    linarith
  have htangentDenom : W.a₃ + X * W.a₁ + 2 * Y ≠ 0 := by
    simpa only [pointTateBeta] using hbeta
  set lambda : ℚ :=
    (W.a₄ + 2 * X * W.a₂ - Y * W.a₁ + 3 * X ^ 2) /
      (W.a₃ + X * W.a₁ + 2 * Y) with hlambda
  have hlambdaPoint : lambda = pointTateLambda W X Y := by
    rw [hlambda]
    rfl
  set C₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, X, lambda, Y⟩ with hC₁
  have hC₁a₃ : (C₁ • W).a₃ = pointTateBeta W X Y := by
    rw [WeierstrassCurve.variableChange_a₃, hC₁]
    simp [pointTateBeta]
  have hC₁a₄ : (C₁ • W).a₄ = 0 := by
    rw [WeierstrassCurve.variableChange_a₄, hC₁]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    rw [hlambda]
    field_simp [htangentDenom]
    ring
  have hC₁a₆ : (C₁ • W).a₆ = 0 := by
    have heq := hns.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    rw [WeierstrassCurve.variableChange_a₆, hC₁]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -heq
  have hC₁a₂ :
      (C₁ • W).a₂ = pointTateAlpha W X Y := by
    rw [WeierstrassCurve.variableChange_a₂, hC₁]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    simp only [pointTateAlpha]
    rw [← hlambdaPoint]
    ring
  have h00₁ : (C₁ • W).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.nonsingular_zero.mpr
      ⟨hC₁a₆, Or.inl (by rw [hC₁a₃]; exact hbeta)⟩
  have hmap₁ :
      WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁
          (WeierstrassCurve.Affine.Point.some 0 0 h00₁) = P := by
    rw [WeierstrassCurve.Affine.Point.equivVariableChange_noE_some]
    dsimp only [P]
    exact WeierstrassCurve.Affine.Point.some_eq_some W
      (by simp [C₁]) (by simp [C₁])
  have halpha : pointTateAlpha W X Y ≠ 0 := by
    rw [← hC₁a₂]
    intro hzero
    apply hP3
    have htriple :
        WeierstrassCurve.Affine.Point.some 0 0 h00₁ +
            WeierstrassCurve.Affine.Point.some 0 0 h00₁ +
            WeierstrassCurve.Affine.Point.some 0 0 h00₁ = 0 :=
      three_nsmul_origin_eq_zero (C₁ • W) hzero hC₁a₄
        (by rw [hC₁a₃]; exact hbeta) h00₁
    have himage :=
      congrArg (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁)
        htriple
    rwa [map_add, map_add, map_zero, hmap₁] at himage
  let scale : ℚˣ := Units.mk0
    (pointTateBeta W X Y / pointTateAlpha W X Y)
    (div_ne_zero hbeta halpha)
  let C₂ : WeierstrassCurve.VariableChange ℚ := ⟨scale, 0, 0, 0⟩
  have hscale : (scale : ℚ) =
      pointTateBeta W X Y / pointTateAlpha W X Y := rfl
  have hscale0 : (scale : ℚ) ≠ 0 := scale.ne_zero
  let b : ℚ := -(C₂ • (C₁ • W)).a₂
  let c : ℚ := 1 - (C₂ • (C₁ • W)).a₁
  have hC₂a₄ : (C₂ • (C₁ • W)).a₄ = 0 := by
    rw [WeierstrassCurve.variableChange_a₄]
    simp [C₂, hC₁a₄]
  have hC₂a₆ : (C₂ • (C₁ • W)).a₆ = 0 := by
    rw [WeierstrassCurve.variableChange_a₆]
    simp [C₂, hC₁a₆]
  have hC₂a₂a₃ :
      (C₂ • (C₁ • W)).a₃ = (C₂ • (C₁ • W)).a₂ := by
    rw [WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₂]
    simp only [C₂, Units.val_inv_eq_inv_val]
    rw [hC₁a₃, hC₁a₂, hscale]
    field_simp [hbeta, halpha]
    ring
  have hC₂a₂ :
      (C₂ • (C₁ • W)).a₂ =
        ((scale : ℚ))⁻¹ ^ 2 * (C₁ • W).a₂ := by
    rw [WeierstrassCurve.variableChange_a₂]
    simp [C₂]
  have hC₂a₂ne : (C₂ • (C₁ • W)).a₂ ≠ 0 := by
    rw [hC₂a₂, hC₁a₂]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hscale0)) halpha
  have hb0 : b ≠ 0 := by
    dsimp only [b]
    exact neg_ne_zero.mpr hC₂a₂ne
  have hcurve : C₂ • (C₁ • W) = tateNormalCurve b c := by
    ext <;> simp [tateNormalCurve, b, c, hC₂a₄, hC₂a₆,
      hC₂a₂a₃]
  have h00₂ : (C₂ • (C₁ • W)).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.nonsingular_zero.mpr
      ⟨hC₂a₆, Or.inl (by rw [hC₂a₂a₃]; exact hC₂a₂ne)⟩
  let h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0 :=
    hcurve ▸ h00₂
  let e : W.toAffine.Point ≃+ (tateNormalCurve b c).toAffine.Point :=
    (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁).symm.trans
      ((WeierstrassCurve.Affine.Point.equivVariableChange_noE (C₁ • W) C₂).symm.trans
        (WeierstrassCurve.Affine.Point.equivOfEq hcurve))
  have heP : e P = WeierstrassCurve.Affine.Point.some 0 0 h00 := by
    have hfirst :
        (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁).symm P =
          WeierstrassCurve.Affine.Point.some 0 0 h00₁ := by
      rw [← hmap₁]
      exact (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁).symm_apply_apply _
    have hsecond :
        WeierstrassCurve.Affine.Point.equivVariableChange_noE (C₁ • W) C₂
            (WeierstrassCurve.Affine.Point.some 0 0 h00₂) =
          WeierstrassCurve.Affine.Point.some 0 0 h00₁ := by
      rw [WeierstrassCurve.Affine.Point.equivVariableChange_noE_some]
      exact WeierstrassCurve.Affine.Point.some_eq_some _
        (by simp [C₂]) (by simp [C₂])
    simp only [e, AddEquiv.trans_apply, hfirst, ← hsecond,
      AddEquiv.symm_apply_apply, WeierstrassCurve.Affine.Point.equivOfEq_some]
  have h7P : (7 : ℕ) • P = 0 := by
    rw [← horder]
    exact addOrderOf_nsmul_eq_zero P
  have h7origin :
      (7 : ℕ) • (WeierstrassCurve.Affine.Point.some 0 0 h00 :
        (tateNormalCurve b c).toAffine.Point) = 0 := by
    rw [← heP, ← map_nsmul, h7P, map_zero]
  obtain ⟨hc0, hrel⟩ := orderSeven_tate_relation b c hb0 h00
    (WeierstrassCurve.Affine.Point.some_ne_zero h00) h7origin
  obtain ⟨d, hd0, hd1, hbeq, hceq⟩ :=
    orderSeven_parametrization b c hb0 hc0 hrel
  have hbdc : b = d * c := by
    rw [hbeq, hceq]
    ring
  have hd_ratio : d = b / c := by
    exact (eq_div_iff hc0).mpr hbdc.symm
  have hb_formula :
      b = -pointTateAlpha W X Y ^ 3 / pointTateBeta W X Y ^ 2 := by
    dsimp only [b]
    rw [hC₂a₂, hC₁a₂, hscale]
    field_simp [hbeta, halpha]
  have hc_formula :
      c = (pointTateBeta W X Y - pointTateAlpha W X Y *
          (W.a₁ + 2 * pointTateLambda W X Y)) /
        pointTateBeta W X Y := by
    dsimp only [c]
    rw [WeierstrassCurve.variableChange_a₁]
    simp only [C₂, Units.val_inv_eq_inv_val]
    rw [WeierstrassCurve.variableChange_a₁]
    simp only [C₁, inv_one, Units.val_one, one_mul]
    rw [hlambdaPoint]
    rw [hscale]
    field_simp [hbeta, halpha]
    ring
  have hgamma :
      pointTateBeta W X Y - pointTateAlpha W X Y *
          (W.a₁ + 2 * pointTateLambda W X Y) ≠ 0 := by
    intro hzero
    apply hc0
    rw [hc_formula, hzero]
    simp
  have hratio : b / c = pointTateParameter W X Y := by
    rw [hb_formula, hc_formula]
    simp only [pointTateParameter]
    field_simp [hbeta, hgamma]
  have hdpoint : d = pointTateParameter W X Y :=
    hd_ratio.trans hratio
  have hdisc :
      ((scale : ℚ))⁻¹ ^ 12 * W.Δ = (tateNormalCurve b c).Δ := by
    rw [← hcurve, WeierstrassCurve.variableChange_Δ,
      WeierstrassCurve.variableChange_Δ]
    simp [C₁, C₂]
  have hc₄ :
      ((scale : ℚ))⁻¹ ^ 4 * W.c₄ = (tateNormalCurve b c).c₄ := by
    rw [← hcurve, WeierstrassCurve.variableChange_c₄,
      WeierstrassCurve.variableChange_c₄]
    simp [C₁, C₂]
  have hK : d ^ 3 - 8 * d ^ 2 + 5 * d + 1 ≠ 0 := by
    intro hK0
    have hΔzero : (tateNormalCurve b c).Δ = 0 := by
      rw [hbeq, hceq, orderSeven_Δ, hK0]
      ring
    have hΔne : (tateNormalCurve b c).Δ ≠ 0 := by
      rw [← hdisc]
      exact mul_ne_zero (pow_ne_zero 12 (inv_ne_zero hscale0))
        W.isUnit_Δ.ne_zero
    exact hΔne hΔzero
  let B : ℚ := 49 * d * (d - 1) /
    (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)
  have hBat : orderSevenHauptmodulAt W X Y = B := by
    simp only [orderSevenHauptmodulAt]
    rw [← hdpoint]
  rw [hBat]
  have hB0 : B ≠ 0 := by
    dsimp only [B]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) hd0)
        (sub_ne_zero.mpr hd1)) hK
  refine ⟨hB0, ?_⟩
  have hfam := orderSeven_hauptmodul_identity d hd0 hd1 hK
  apply mul_left_cancel₀ (pow_ne_zero 12 (inv_ne_zero hscale0))
  calc
    ((scale : ℚ))⁻¹ ^ 12 * (orderSevenJNumerator B * W.Δ) =
        orderSevenJNumerator B * (((scale : ℚ))⁻¹ ^ 12 * W.Δ) := by ring
    _ = orderSevenJNumerator B * (tateNormalCurve b c).Δ := by
      rw [hdisc]
    _ = orderSevenJNumerator B *
        (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ := by
      rw [hbeq, hceq]
    _ = (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ ^ 3 * B ^ 7 := by
      dsimp only [B, orderSevenJNumerator]
      exact hfam
    _ = (tateNormalCurve b c).c₄ ^ 3 * B ^ 7 := by
      rw [hbeq, hceq]
    _ = (((scale : ℚ))⁻¹ ^ 4 * W.c₄) ^ 3 * B ^ 7 := by
      rw [hc₄]
    _ = ((scale : ℚ))⁻¹ ^ 12 * (W.c₄ ^ 3 * B ^ 7) := by ring

theorem exists_orderSevenHauptmodul_of_exactOrder
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (R : W.toAffine.Point) (hR : addOrderOf R = 7) :
    ∃ B : ℚ, B ≠ 0 ∧
      orderSevenJNumerator B * W.Δ = W.c₄ ^ 3 * B ^ 7 := by
  cases R with
  | zero =>
      have hfalse : (1 : ℕ) = 7 := by
        rw [← hR]
        exact (addOrderOf_zero (G := W.toAffine.Point)).symm
      norm_num at hfalse
  | some X Y hns =>
      exact ⟨orderSevenHauptmodulAt W X Y,
        orderSevenHauptmodulAt_spec W hns hR⟩

end MazurTorsion.Kubert

/- MazurTorsion/EllipticCurve/VeluPair.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Velu

noncomputable def pointXOrZero (W : WeierstrassCurve ℚ) :
    W.toAffine.Point → ℚ
  | 0 => 0
  | .some x _ _ => x

noncomputable def pointCompletedYOrZero (W : WeierstrassCurve ℚ) :
    W.toAffine.Point → ℚ
  | 0 => 0
  | .some x y _ => 2 * y + W.a₁ * x + W.a₃

@[simp] theorem pointXOrZero_zero (W : WeierstrassCurve ℚ) :
    pointXOrZero W 0 = 0 :=
  rfl

@[simp] theorem pointXOrZero_some
    (W : WeierstrassCurve ℚ) {x y : ℚ}
    (h : W.toAffine.Nonsingular x y) :
    pointXOrZero W (.some x y h) = x :=
  rfl

@[simp] theorem pointXOrZero_neg
    (W : WeierstrassCurve ℚ) (P : W.toAffine.Point) :
    pointXOrZero W (-P) = pointXOrZero W P := by
  cases P with
  | zero => rfl
  | some x y h => simp [WeierstrassCurve.Affine.Point.neg_some]

@[simp] theorem pointCompletedYOrZero_zero (W : WeierstrassCurve ℚ) :
    pointCompletedYOrZero W 0 = 0 :=
  rfl

@[simp] theorem pointCompletedYOrZero_some
    (W : WeierstrassCurve ℚ) {x y : ℚ}
    (h : W.toAffine.Nonsingular x y) :
    pointCompletedYOrZero W (.some x y h) =
      2 * y + W.a₁ * x + W.a₃ :=
  rfl

@[simp] theorem pointCompletedYOrZero_neg
    (W : WeierstrassCurve ℚ) (P : W.toAffine.Point) :
    pointCompletedYOrZero W (-P) = -pointCompletedYOrZero W P := by
  cases P with
  | zero => rfl
  | some x y h =>
      simp [WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.negY]
      ring

def pairXCorrection (W : WeierstrassCurve ℚ) (x r s : ℚ) : ℚ :=
  (6 * r ^ 2 + W.b₂ * r + W.b₄) / (x - r) +
    (2 * s + W.a₁ * r + W.a₃) ^ 2 / (x - r) ^ 2

def pairDifferentialCorrection
    (W : WeierstrassCurve ℚ) (x r s : ℚ) : ℚ :=
  -(6 * r ^ 2 + W.b₂ * r + W.b₄) / (x - r) ^ 2 -
    2 * (2 * s + W.a₁ * r + W.a₃) ^ 2 / (x - r) ^ 3

theorem pointXOrZero_add_pair
    (W : WeierstrassCurve ℚ) {x y r s : ℚ}
    (hP : W.toAffine.Nonsingular x y)
    (hR : W.toAffine.Nonsingular r s)
    (hxr : x ≠ r) :
    pointXOrZero W (.some x y hP + .some r s hR) +
        pointXOrZero W (.some x y hP + -(.some r s hR)) - 2 * r =
      pairXCorrection W x r s := by
  rw [WeierstrassCurve.Affine.Point.neg_some]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxr,
    WeierstrassCurve.Affine.Point.add_of_X_ne hxr]
  simp only [pointXOrZero, pairXCorrection]
  rw [W.toAffine.slope_of_X_ne hxr, W.toAffine.slope_of_X_ne hxr]
  simp only [WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.negY]
  have hPcurve := hP.1
  have hRcurve := hR.1
  rw [WeierstrassCurve.Affine.equation_iff] at hPcurve hRcurve
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  field_simp [sub_ne_zero.mpr hxr]
  linear_combination 2 * hPcurve - 2 * hRcurve

theorem pointCompletedYOrZero_add_pair
    (W : WeierstrassCurve ℚ) {x y r s : ℚ}
    (hP : W.toAffine.Nonsingular x y)
    (hR : W.toAffine.Nonsingular r s)
    (hxr : x ≠ r) :
    pointCompletedYOrZero W (.some x y hP + .some r s hR) +
        pointCompletedYOrZero W (.some x y hP + -(.some r s hR)) =
      pairDifferentialCorrection W x r s *
        (2 * y + W.a₁ * x + W.a₃) := by
  rw [WeierstrassCurve.Affine.Point.neg_some]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxr,
    WeierstrassCurve.Affine.Point.add_of_X_ne hxr]
  simp only [pointCompletedYOrZero, pairDifferentialCorrection]
  rw [W.toAffine.slope_of_X_ne hxr, W.toAffine.slope_of_X_ne hxr]
  simp only [WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  have hPcurve := hP.1
  have hRcurve := hR.1
  rw [WeierstrassCurve.Affine.equation_iff] at hPcurve hRcurve
  field_simp [sub_ne_zero.mpr hxr]
  linear_combination
    (-2 * (2 * y + W.a₁ * x + W.a₃)) * hPcurve +
      (2 * (2 * y + W.a₁ * x + W.a₃)) * hRcurve

end MazurTorsion.Velu

/- MazurTorsion/EllipticCurve/DoublingCoordinates.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Doubling

def completedCubic (W : WeierstrassCurve ℚ) (x : ℚ) : ℚ :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

def xNumerator (W : WeierstrassCurve ℚ) (x : ℚ) : ℚ :=
  x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈

def completedYNumerator (W : WeierstrassCurve ℚ) (x : ℚ) : ℚ :=
  2 * x ^ 6 + W.b₂ * x ^ 5 + 5 * W.b₄ * x ^ 4 +
    10 * W.b₆ * x ^ 3 + 10 * W.b₈ * x ^ 2 +
    (W.b₂ * W.b₈ - W.b₄ * W.b₆) * x +
    (W.b₄ * W.b₈ - W.b₆ ^ 2)

def xNumeratorHomogeneous
    {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (u v : R) : R :=
  u ^ 4 - W.b₄ * u ^ 2 * v ^ 2 - 2 * W.b₆ * u * v ^ 3 -
    W.b₈ * v ^ 4

def completedYNumeratorHomogeneous
    {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (u v : R) : R :=
  2 * u ^ 6 + W.b₂ * u ^ 5 * v + 5 * W.b₄ * u ^ 4 * v ^ 2 +
    10 * W.b₆ * u ^ 3 * v ^ 3 + 10 * W.b₈ * u ^ 2 * v ^ 4 +
    (W.b₂ * W.b₈ - W.b₄ * W.b₆) * u * v ^ 5 +
    (W.b₄ * W.b₈ - W.b₆ ^ 2) * v ^ 6

def completedCubicHomogeneous
    {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (u v : R) : R :=
  4 * u ^ 3 + W.b₂ * u ^ 2 * v + 2 * W.b₄ * u * v ^ 2 +
    W.b₆ * v ^ 3

def completedCubicHomogeneousDirectional
    (W : WeierstrassCurve ℚ) (u v du dv : ℚ) : ℚ :=
  (12 * u ^ 2 + 2 * W.b₂ * u * v + 2 * W.b₄ * v ^ 2) * du +
    (W.b₂ * u ^ 2 + 4 * W.b₄ * u * v + 3 * W.b₆ * v ^ 2) * dv

def xNumeratorHomogeneousDirectional
    (W : WeierstrassCurve ℚ) (u v du dv : ℚ) : ℚ :=
  (4 * u ^ 3 - 2 * W.b₄ * u * v ^ 2 - 2 * W.b₆ * v ^ 3) * du +
    (-2 * W.b₄ * u ^ 2 * v - 6 * W.b₆ * u * v ^ 2 -
      4 * W.b₈ * v ^ 3) * dv

@[simp] theorem xNumeratorHomogeneous_at_one
    (W : WeierstrassCurve ℚ) (x : ℚ) :
    xNumeratorHomogeneous W x 1 = xNumerator W x := by
  simp only [xNumeratorHomogeneous, xNumerator]
  ring

@[simp] theorem completedYNumeratorHomogeneous_at_one
    (W : WeierstrassCurve ℚ) (x : ℚ) :
    completedYNumeratorHomogeneous W x 1 = completedYNumerator W x := by
  simp only [completedYNumeratorHomogeneous, completedYNumerator]
  ring

@[simp] theorem completedCubicHomogeneous_at_one
    (W : WeierstrassCurve ℚ) (x : ℚ) :
    completedCubicHomogeneous W x 1 = completedCubic W x := by
  simp only [completedCubicHomogeneous, completedCubic]
  ring

theorem xNumeratorHomogeneous_directional
    (W : WeierstrassCurve ℚ) (u v du dv : ℚ) :
    xNumeratorHomogeneousDirectional W u v du dv * v *
          completedCubicHomogeneous W u v -
        xNumeratorHomogeneous W u v *
          (dv * completedCubicHomogeneous W u v +
            v * completedCubicHomogeneousDirectional W u v du dv) =
      2 * completedYNumeratorHomogeneous W u v * (du * v - u * dv) := by
  simp only [xNumeratorHomogeneousDirectional,
    completedCubicHomogeneous, xNumeratorHomogeneous,
    completedCubicHomogeneousDirectional,
    completedYNumeratorHomogeneous]
  linear_combination
    -2 * u ^ 2 * v ^ 4 * (du * v - dv * u) * W.b_relation

theorem completedCubic_eq_completedY_sq
    (W : WeierstrassCurve ℚ) {x y : ℚ}
    (h : W.toAffine.Equation x y) :
    completedCubic W x = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y =
    x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ at h
  simp only [completedCubic, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination -4 * h

theorem addX_self_mul_completedCubic
    (W : WeierstrassCurve ℚ) {x y : ℚ}
    (h : W.toAffine.Equation x y)
    (hv : 2 * y + W.a₁ * x + W.a₃ ≠ 0) :
    W.toAffine.addX x x (W.toAffine.slope x x y y) *
        completedCubic W x = xNumerator W x := by
  let v : ℚ := 2 * y + W.a₁ * x + W.a₃
  let n : ℚ := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
  let m : ℚ := W.toAffine.slope x x y y
  have hy : y ≠ W.toAffine.negY x y := by
    intro hy
    apply hv
    simp only [WeierstrassCurve.Affine.negY] at hy
    linarith
  have hm : m * v = n := by
    dsimp only [m]
    rw [W.toAffine.slope_of_Y_ne rfl hy]
    convert
      (div_mul_cancel₀
        (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) hv)
        using 1
    all_goals
      simp only [v, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.toAffine]
      ring
  have hc := h
  rw [WeierstrassCurve.Affine.equation_iff] at hc
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y =
    x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ at hc
  rw [completedCubic_eq_completedY_sq W h]
  rw [WeierstrassCurve.Affine.addX]
  simp only [WeierstrassCurve.toAffine]
  change (m ^ 2 + W.a₁ * m - W.a₂ - x - x) * v ^ 2 =
    xNumerator W x
  simp only [xNumerator, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  linear_combination
    (m * v + n + W.a₁ * v) * hm -
      (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * hc

theorem completedY_add_self
    (W : WeierstrassCurve ℚ) {x y : ℚ}
    (h : W.toAffine.Equation x y)
    (hv : 2 * y + W.a₁ * x + W.a₃ ≠ 0) :
    (2 * y + W.a₁ * x + W.a₃) ^ 3 *
      (2 * W.toAffine.addY x x y (W.toAffine.slope x x y y) +
        W.a₁ * W.toAffine.addX x x (W.toAffine.slope x x y y) +
        W.a₃) =
      completedYNumerator W x := by
  let v : ℚ := 2 * y + W.a₁ * x + W.a₃
  let n : ℚ := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
  let m : ℚ := W.toAffine.slope x x y y
  let q : ℚ := W.toAffine.addX x x m
  let r : ℚ := W.toAffine.addY x x y m
  have hy : y ≠ W.toAffine.negY x y := by
    intro hy
    apply hv
    simp only [WeierstrassCurve.Affine.negY] at hy
    linarith
  have hm : m * v = n := by
    dsimp only [m]
    rw [W.toAffine.slope_of_Y_ne rfl hy]
    convert
      (div_mul_cancel₀
        (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) hv)
        using 1
    all_goals
      simp only [v, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.toAffine]
      ring
  have hc := h
  rw [WeierstrassCurve.Affine.equation_iff] at hc
  change y ^ 2 + W.a₁ * x * y + W.a₃ * y =
    x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ at hc
  have hq : q * v ^ 2 = xNumerator W x := by
    have ht := addX_self_mul_completedCubic W h hv
    rw [completedCubic_eq_completedY_sq W h] at ht
    simpa only [q, m, v] using ht
  have hr : 2 * r + W.a₁ * q + W.a₃ =
      -(2 * m + W.a₁) * (q - x) - v := by
    simp only [r, q, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    ring
  change v ^ 3 * (2 * r + W.a₁ * q + W.a₃) =
    completedYNumerator W x
  simp only [completedYNumerator, xNumerator,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] at hq ⊢
  linear_combination
    v ^ 3 * hr - 2 * v ^ 2 * (q - x) * hm -
      (2 * n + W.a₁ * v) * hq +
      4 *
        (-W.a₁ ^ 2 * x ^ 2 - 3 * W.a₁ * W.a₃ * x -
          4 * W.a₁ * x * y - 2 * W.a₃ ^ 2 - 4 * W.a₃ * y -
          2 * W.a₄ * x - 4 * W.a₆ + 2 * x ^ 3 - 4 * y ^ 2) * hc

end MazurTorsion.Doubling
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.NBase === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFourteenReduction === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def tateSixNumerator (b c : ℚ) : ℚ :=
  b ^ 2 - b * c - c ^ 3

def tateSevenAux (b c : ℚ) : ℚ :=
  2 * b ^ 2 - b * c ^ 2 - 3 * b * c + c ^ 2

def tateSevenYNumerator (b c : ℚ) : ℚ :=
  b ^ 3 - 3 * b ^ 2 * c + b * c ^ 3 + 3 * b * c ^ 2 -
    c ^ 5 - c ^ 4 - c ^ 3

def tateSevenX (b c : ℚ) : ℚ :=
  tateNextX b c (tateSixX b c) (tateSixY b c)

def tateSevenY (b c : ℚ) : ℚ :=
  tateNextY b c (tateSixX b c) (tateSixY b c)

def orderFourteenPolynomial (b c : ℚ) : ℚ :=
  let A := c ^ 2 + c - b
  let B := tateSixNumerator b c
  let C := tateSevenAux b c
  let D := tateSevenYNumerator b c
  2 * b * A ^ 2 * D - (1 - c) * c * A * C * B - B ^ 3

private lemma tateFiveRatio_eq
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c) :
    tateFiveY b c / tateFiveX b c =
      c * tateSixNumerator b c /
        ((b - c) * (c ^ 2 + c - b)) := by
  simp only [tateFiveX, tateFiveY, tateSixNumerator]
  field_simp [hb, hc, sub_ne_zero.mpr hbc]

lemma tateSixX_eq_reduced
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (hfiveNumerator : c ^ 2 + c - b ≠ 0) :
    tateSixX b c =
      (b - c) * tateSixNumerator b c / (c ^ 2 + c - b) ^ 2 := by
  let A : ℚ := c ^ 2 + c - b
  let B : ℚ := tateSixNumerator b c
  let d : ℚ := b - c
  have hA : A ≠ 0 := by simpa only [A] using hfiveNumerator
  have hd : d ≠ 0 := by simpa only [d] using sub_ne_zero.mpr hbc
  have hratio :
      tateFiveY b c / tateFiveX b c = c * B / (d * A) := by
    simpa only [A, B, d] using tateFiveRatio_eq b c hb hc hbc
  have hxfive : tateFiveX b c = b * c * A / d ^ 2 := by
    simp only [tateFiveX, A, d]
  change tateNextX b c (tateFiveX b c) (tateFiveY b c) =
    d * B / A ^ 2
  simp only [tateNextX]
  rw [hratio, hxfive]
  field_simp [hA, hd]
  dsimp only [A, B, d, tateSixNumerator]
  ring

lemma tateSixY_eq_reduced
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (hfiveNumerator : c ^ 2 + c - b ≠ 0) :
    tateSixY b c =
      -c * (b - c) ^ 2 * tateSevenAux b c /
        (c ^ 2 + c - b) ^ 3 := by
  let A : ℚ := c ^ 2 + c - b
  let B : ℚ := tateSixNumerator b c
  let C : ℚ := tateSevenAux b c
  let d : ℚ := b - c
  have hA : A ≠ 0 := by simpa only [A] using hfiveNumerator
  have hd : d ≠ 0 := by simpa only [d] using sub_ne_zero.mpr hbc
  have hratio :
      tateFiveY b c / tateFiveX b c = c * B / (d * A) := by
    simpa only [A, B, d] using tateFiveRatio_eq b c hb hc hbc
  have hxfive : tateFiveX b c = b * c * A / d ^ 2 := by
    simp only [tateFiveX, A, d]
  have hyfive : tateFiveY b c = b * c ^ 2 * B / d ^ 3 := by
    simp only [tateFiveY, B, d, tateSixNumerator]
  have hxsix : tateSixX b c = d * B / A ^ 2 := by
    simpa only [A, B, d] using
      tateSixX_eq_reduced b c hb hc hbc hfiveNumerator
  change
    -((tateFiveY b c / tateFiveX b c) *
          (tateSixX b c - tateFiveX b c) + tateFiveY b c) -
        (1 - c) * tateSixX b c + b =
      -c * d ^ 2 * C / A ^ 3
  rw [hratio, hxfive, hyfive, hxsix]
  field_simp [hA, hd]
  dsimp only [A, B, C, d, tateSixNumerator, tateSevenAux]
  ring

private lemma tateSixRatio_eq
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (hfiveNumerator : c ^ 2 + c - b ≠ 0)
    (hsixNumerator : tateSixNumerator b c ≠ 0) :
    tateSixY b c / tateSixX b c =
      -c * (b - c) * tateSevenAux b c /
        ((c ^ 2 + c - b) * tateSixNumerator b c) := by
  rw [tateSixX_eq_reduced b c hb hc hbc hfiveNumerator,
    tateSixY_eq_reduced b c hb hc hbc hfiveNumerator]
  field_simp [hc, sub_ne_zero.mpr hbc, hfiveNumerator,
    hsixNumerator]

lemma tateSevenX_eq_reduced
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (hfiveNumerator : c ^ 2 + c - b ≠ 0)
    (hsixNumerator : tateSixNumerator b c ≠ 0) :
    tateSevenX b c =
      -b * c * (c ^ 2 + c - b) * tateSevenAux b c /
        tateSixNumerator b c ^ 2 := by
  let A : ℚ := c ^ 2 + c - b
  let B : ℚ := tateSixNumerator b c
  let C : ℚ := tateSevenAux b c
  let d : ℚ := b - c
  have hA : A ≠ 0 := by simpa only [A] using hfiveNumerator
  have hB : B ≠ 0 := by simpa only [B] using hsixNumerator
  have hd : d ≠ 0 := by simpa only [d] using sub_ne_zero.mpr hbc
  have hratio :
      tateSixY b c / tateSixX b c = -c * d * C / (A * B) := by
    simpa only [A, B, C, d] using
      tateSixRatio_eq b c hb hc hbc hfiveNumerator hsixNumerator
  have hxsix : tateSixX b c = d * B / A ^ 2 := by
    simpa only [A, B, d] using
      tateSixX_eq_reduced b c hb hc hbc hfiveNumerator
  change tateNextX b c (tateSixX b c) (tateSixY b c) =
    -b * c * A * C / B ^ 2
  simp only [tateNextX]
  rw [hratio, hxsix]
  field_simp [hA, hB, hd]
  dsimp only [A, B, C, d, tateSixNumerator, tateSevenAux]
  ring

lemma tateSevenY_eq_reduced
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (hfiveNumerator : c ^ 2 + c - b ≠ 0)
    (hsixNumerator : tateSixNumerator b c ≠ 0) :
    tateSevenY b c =
      b ^ 2 * (c ^ 2 + c - b) ^ 2 * tateSevenYNumerator b c /
        tateSixNumerator b c ^ 3 := by
  let A : ℚ := c ^ 2 + c - b
  let B : ℚ := tateSixNumerator b c
  let C : ℚ := tateSevenAux b c
  let D : ℚ := tateSevenYNumerator b c
  let d : ℚ := b - c
  have hA : A ≠ 0 := by simpa only [A] using hfiveNumerator
  have hB : B ≠ 0 := by simpa only [B] using hsixNumerator
  have hd : d ≠ 0 := by simpa only [d] using sub_ne_zero.mpr hbc
  have hratio :
      tateSixY b c / tateSixX b c = -c * d * C / (A * B) := by
    simpa only [A, B, C, d] using
      tateSixRatio_eq b c hb hc hbc hfiveNumerator hsixNumerator
  have hxsix : tateSixX b c = d * B / A ^ 2 := by
    simpa only [A, B, d] using
      tateSixX_eq_reduced b c hb hc hbc hfiveNumerator
  have hysix : tateSixY b c = -c * d ^ 2 * C / A ^ 3 := by
    simpa only [A, C, d] using
      tateSixY_eq_reduced b c hb hc hbc hfiveNumerator
  have hxseven : tateSevenX b c = -b * c * A * C / B ^ 2 := by
    simpa only [A, B, C] using
      tateSevenX_eq_reduced b c hb hc hbc hfiveNumerator hsixNumerator
  change
    -((tateSixY b c / tateSixX b c) *
          (tateSevenX b c - tateSixX b c) + tateSixY b c) -
        (1 - c) * tateSevenX b c + b =
      b ^ 2 * A ^ 2 * D / B ^ 3
  rw [hratio, hxsix, hysix, hxseven]
  field_simp [hA, hB, hd]
  dsimp only [A, B, C, D, d, tateSixNumerator, tateSevenAux,
    tateSevenYNumerator]
  ring

theorem seven_nsmul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (hfiveNumerator : c ^ 2 + c - b ≠ 0)
    (hsixNumerator : tateSixNumerator b c ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₇ : (tateNormalCurve b c).toAffine.Nonsingular
        (tateSevenX b c) (tateSevenY b c),
      (7 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some
          (tateSevenX b c) (tateSevenY b c) h₇ := by
  obtain ⟨h₆, hsix⟩ :=
    six_nsmul_origin_coordinates b c hb hc hbc hfiveNumerator h00
  have hxsix : tateSixX b c ≠ 0 := by
    rw [tateSixX_eq_reduced b c hb hc hbc hfiveNumerator]
    exact div_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr hbc) hsixNumerator)
      (pow_ne_zero 2 hfiveNumerator)
  obtain ⟨h₇, hseven⟩ := add_origin_coordinates b c (tateSixX b c) (tateSixY b c)
      hxsix h₆ h00
  refine ⟨h₇, ?_⟩
  rw [show (7 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      (6 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel]
  rw [hsix, hseven]
  rfl

private theorem nsmul_ne_zero_of_marked_order_fourteen
    {G : Type*} [AddCommGroup G] (P : G)
    (horder : addOrderOf P = 14) (n : ℕ) (hndvd : ¬14 ∣ n) :
    n • P ≠ 0 := by
  intro hn
  apply hndvd
  rw [← horder]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn

private lemma c_ne_zero_of_marked_order_fourteen
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (horder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 14) :
    c ≠ 0 := by
  let W := tateNormalCurve b c
  let P : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  have hfourNe : (4 : ℕ) • P ≠ 0 :=
    nsmul_ne_zero_of_marked_order_fourteen P horder 4 (by norm_num)
  intro hc
  subst c
  obtain ⟨h₃, hthree⟩ := three_nsmul_origin_coordinates b 0 hb h00
  have hneg :
      WeierstrassCurve.Affine.Point.some 0 (b - 0) h₃ = -P := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    exact WeierstrassCurve.Affine.Point.some_eq_some W
      (by simp) (by simp [W, tateNormalCurve, WeierstrassCurve.Affine.negY])
  apply hfourNe
  rw [show (4 : ℕ) • P = (3 : ℕ) • P + P by abel]
  rw [hthree, hneg, neg_add_cancel]

private lemma parameters_ne_of_marked_order_fourteen
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (horder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 14) :
    b ≠ c := by
  let W := tateNormalCurve b c
  let P : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  have hfiveNe : (5 : ℕ) • P ≠ 0 :=
    nsmul_ne_zero_of_marked_order_fourteen P horder 5 (by norm_num)
  intro hbc
  subst c
  obtain ⟨h₂, htwo⟩ := two_nsmul_origin_coordinates b b hb h00
  obtain ⟨h₃, hthree⟩ := three_nsmul_origin_coordinates b b hb h00
  have hneg :
      WeierstrassCurve.Affine.Point.some b (b * b) h₂ =
        -WeierstrassCurve.Affine.Point.some b (b - b) h₃ := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    exact WeierstrassCurve.Affine.Point.some_eq_some W
      (by simp) (by simp [tateNormalCurve, WeierstrassCurve.Affine.negY]; ring)
  apply hfiveNe
  rw [show (5 : ℕ) • P = (2 : ℕ) • P + (3 : ℕ) • P by abel]
  rw [htwo, hthree, hneg, neg_add_cancel]

private lemma five_numerator_ne_of_marked_order_fourteen
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (horder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 14) :
    c ^ 2 + c - b ≠ 0 := by
  let W := tateNormalCurve b c
  let P : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  have hfourNe : (4 : ℕ) • P ≠ 0 :=
    nsmul_ne_zero_of_marked_order_fourteen P horder 4 (by norm_num)
  have hsixNe : (6 : ℕ) • P ≠ 0 :=
    nsmul_ne_zero_of_marked_order_fourteen P horder 6 (by norm_num)
  obtain ⟨h₅, hfive⟩ :=
    five_nsmul_origin_coordinates b c hb hc hbc h00
  intro hA
  have hxfive : tateFiveX b c = 0 := by
    simp [tateFiveX, hA]
  rcases (WeierstrassCurve.Affine.Point.X_eq_iff).mp hxfive with heq | hneg
  · apply hfourNe
    have hfiveEq : (5 : ℕ) • P = P :=
      hfive.trans heq
    have hcancel : (4 : ℕ) • P + P = 0 + P := by
      rw [← show (5 : ℕ) • P = (4 : ℕ) • P + P by abel]
      exact hfiveEq.trans (zero_add P).symm
    exact add_right_cancel hcancel
  · apply hsixNe
    rw [show (6 : ℕ) • P = (5 : ℕ) • P + P by abel]
    rw [hfive, hneg, neg_add_cancel]

private lemma six_numerator_ne_of_marked_order_fourteen
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (hfiveNumerator : c ^ 2 + c - b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (horder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 14) :
    tateSixNumerator b c ≠ 0 := by
  let W := tateNormalCurve b c
  let P : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  have hfiveNe : (5 : ℕ) • P ≠ 0 :=
    nsmul_ne_zero_of_marked_order_fourteen P horder 5 (by norm_num)
  have hsevenNe : (7 : ℕ) • P ≠ 0 :=
    nsmul_ne_zero_of_marked_order_fourteen P horder 7 (by norm_num)
  obtain ⟨h₆, hsix⟩ :=
    six_nsmul_origin_coordinates b c hb hc hbc hfiveNumerator h00
  intro hB
  have hxsix : tateSixX b c = 0 := by
    rw [tateSixX_eq_reduced b c hb hc hbc hfiveNumerator]
    simp [hB]
  rcases (WeierstrassCurve.Affine.Point.X_eq_iff).mp hxsix with heq | hneg
  · apply hfiveNe
    have hsixEq : (6 : ℕ) • P = P :=
      hsix.trans heq
    have hcancel : (5 : ℕ) • P + P = 0 + P := by
      rw [← show (6 : ℕ) • P = (5 : ℕ) • P + P by abel]
      exact hsixEq.trans (zero_add P).symm
    exact add_right_cancel hcancel
  · apply hsevenNe
    rw [show (7 : ℕ) • P = (6 : ℕ) • P + P by abel]
    rw [hsix, hneg, neg_add_cancel]

private lemma seven_aux_ne_of_marked_order_fourteen
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (hfiveNumerator : c ^ 2 + c - b ≠ 0)
    (hsixNumerator : tateSixNumerator b c ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (horder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 14) :
    tateSevenAux b c ≠ 0 := by
  let W := tateNormalCurve b c
  let P : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  have hsixNe : (6 : ℕ) • P ≠ 0 :=
    nsmul_ne_zero_of_marked_order_fourteen P horder 6 (by norm_num)
  have heightNe : (8 : ℕ) • P ≠ 0 :=
    nsmul_ne_zero_of_marked_order_fourteen P horder 8 (by norm_num)
  obtain ⟨h₇, hseven⟩ :=
    seven_nsmul_origin_coordinates b c hb hc hbc
      hfiveNumerator hsixNumerator h00
  have hxseven : tateSevenX b c ≠ 0 := by
    intro hx
    rcases (WeierstrassCurve.Affine.Point.X_eq_iff).mp hx with heq | hneg
    · apply hsixNe
      have hsevenEq : (7 : ℕ) • P = P :=
        hseven.trans heq
      have hcancel : (6 : ℕ) • P + P = 0 + P := by
        rw [← show (7 : ℕ) • P = (6 : ℕ) • P + P by abel]
        exact hsevenEq.trans (zero_add P).symm
      exact add_right_cancel hcancel
    · apply heightNe
      rw [show (8 : ℕ) • P = (7 : ℕ) • P + P by abel]
      rw [hseven, hneg, neg_add_cancel]
  intro hC
  apply hxseven
  rw [tateSevenX_eq_reduced b c hb hc hbc
    hfiveNumerator hsixNumerator]
  simp [hC]

private lemma orderFourteenPolynomial_eq_zero_of_two_torsion
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (hfiveNumerator : c ^ 2 + c - b ≠ 0)
    (hsixNumerator : tateSixNumerator b c ≠ 0)
    (h₇ : (tateNormalCurve b c).toAffine.Nonsingular
      (tateSevenX b c) (tateSevenY b c))
    (htwo :
      (2 : ℕ) •
          WeierstrassCurve.Affine.Point.some
            (tateSevenX b c) (tateSevenY b c) h₇ = 0) :
    orderFourteenPolynomial b c = 0 := by
  let W := tateNormalCurve b c
  let R : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some
      (tateSevenX b c) (tateSevenY b c) h₇
  have hselfneg : R = -R := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [two_nsmul] using htwo
  have hyneg :
      tateSevenY b c =
        W.toAffine.negY (tateSevenX b c) (tateSevenY b c) := by
    rw [WeierstrassCurve.Affine.Point.neg_some] at hselfneg
    exact
      (WeierstrassCurve.Affine.Point.some.injEq
        (tateSevenX b c) (tateSevenY b c) h₇
        (tateSevenX b c)
        (W.toAffine.negY (tateSevenX b c) (tateSevenY b c))
        _).mp hselfneg |>.2
  have hlinear :
      2 * tateSevenY b c + (1 - c) * tateSevenX b c - b = 0 := by
    simp only [W, tateNormalCurve, WeierstrassCurve.Affine.negY] at hyneg
    linarith
  let A : ℚ := c ^ 2 + c - b
  let B : ℚ := tateSixNumerator b c
  let C : ℚ := tateSevenAux b c
  let D : ℚ := tateSevenYNumerator b c
  have hB : B ≠ 0 := by simpa only [B] using hsixNumerator
  have hxseven : tateSevenX b c = -b * c * A * C / B ^ 2 := by
    simpa only [A, B, C] using
      tateSevenX_eq_reduced b c hb hc hbc hfiveNumerator hsixNumerator
  have hyseven : tateSevenY b c = b ^ 2 * A ^ 2 * D / B ^ 3 := by
    simpa only [A, B, D] using
      tateSevenY_eq_reduced b c hb hc hbc hfiveNumerator hsixNumerator
  rw [hxseven, hyseven] at hlinear
  have hscaled :
      b * (2 * b * A ^ 2 * D - (1 - c) * c * A * C * B - B ^ 3) = 0 := by
    field_simp [hB] at hlinear
    linear_combination hlinear
  have hpoly :
      2 * b * A ^ 2 * D - (1 - c) * c * A * C * B - B ^ 3 = 0 :=
    (mul_eq_zero.mp hscaled).resolve_left hb
  simpa only [orderFourteenPolynomial, A, B, C, D] using hpoly

theorem orderFourteenPolynomial_eq_zero_of_marked_order
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (horder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 14) :
    orderFourteenPolynomial b c = 0 := by
  let P : (tateNormalCurve b c).toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  have hc := c_ne_zero_of_marked_order_fourteen b c hb h00 horder
  have hbc := parameters_ne_of_marked_order_fourteen b c hb h00 horder
  have hA :=
    five_numerator_ne_of_marked_order_fourteen b c hb hc hbc h00 horder
  have hB :=
    six_numerator_ne_of_marked_order_fourteen b c hb hc hbc hA h00 horder
  obtain ⟨h₇, hseven⟩ :=
    seven_nsmul_origin_coordinates b c hb hc hbc hA hB h00
  have hsevenOrder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some
          (tateSevenX b c) (tateSevenY b c) h₇) = 2 := by
    rw [← hseven]
    change addOrderOf ((7 : ℕ) • P) = 2
    rw [addOrderOf_nsmul' P (by norm_num), horder]
    norm_num
  have htwo :
      (2 : ℕ) •
          WeierstrassCurve.Affine.Point.some
            (tateSevenX b c) (tateSevenY b c) h₇ = 0 := by
    rw [← hsevenOrder]
    exact addOrderOf_nsmul_eq_zero _
  exact orderFourteenPolynomial_eq_zero_of_two_torsion
    b c hb hc hbc hA hB h₇ htwo

theorem exists_tateOrderFourteen_certificate
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) (hQ : addOrderOf Q = 14) :
    ∃ b c u : ℚ,
      u ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ b ≠ c ∧
      c ^ 2 + c - b ≠ 0 ∧
      tateSixNumerator b c ≠ 0 ∧
      tateSevenAux b c ≠ 0 ∧
      orderFourteenPolynomial b c = 0 ∧
      u ^ 12 * E.Δ = tateNormalDiscriminant b c := by
  haveI : (E⁄ℚ).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ ℚ)).IsElliptic
  have hQ2 : Q + Q ≠ 0 := by
    intro h
    have hdvd : addOrderOf Q ∣ 2 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
        rw [two_nsmul]
        exact h)
    rw [hQ] at hdvd
    norm_num at hdvd
  have hQ3 : Q + Q + Q ≠ 0 := by
    intro h
    have hdvd : addOrderOf Q ∣ 3 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
        rw [show (3 : ℕ) • Q = Q + Q + Q by abel]
        exact h)
    rw [hQ] at hdvd
    norm_num at hdvd
  obtain ⟨b, c, u, hu, hb, h00, e, heQ, hdisc, -, -⟩ :=
    exists_tateNormalCurve_scaled (E⁄ℚ) Q hQ2 hQ3
  have hmarked :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 14 := by
    rw [← heQ, AddEquiv.addOrderOf_eq]
    exact hQ
  have hc := c_ne_zero_of_marked_order_fourteen b c hb h00 hmarked
  have hbc := parameters_ne_of_marked_order_fourteen b c hb h00 hmarked
  have hA :=
    five_numerator_ne_of_marked_order_fourteen b c hb hc hbc h00 hmarked
  have hB :=
    six_numerator_ne_of_marked_order_fourteen b c hb hc hbc hA h00 hmarked
  have hC :=
    seven_aux_ne_of_marked_order_fourteen b c hb hc hbc hA hB h00 hmarked
  have hpoly :=
    orderFourteenPolynomial_eq_zero_of_marked_order b c hb h00 hmarked
  refine ⟨b, c, u, hu, hb, hc, hbc, hA, hB, hC, hpoly, ?_⟩
  have hbase : (E⁄ℚ).Δ = E.Δ := by
    simp [WeierstrassCurve.baseChange]
  rw [← hbase, hdisc, tateNormalCurve_discriminant]

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFourteenReduction === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalTwoTen === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion
namespace ExceptionalTwoTen

def tateFiveCurve (c : ℚ) : WeierstrassCurve ℚ :=
  Kubert.orderFiveCurve c

@[simp] lemma tateFiveCurve_a₁ (c : ℚ) : (tateFiveCurve c).a₁ = 1 - c := rfl
@[simp] lemma tateFiveCurve_a₂ (c : ℚ) : (tateFiveCurve c).a₂ = -c := rfl
@[simp] lemma tateFiveCurve_a₃ (c : ℚ) : (tateFiveCurve c).a₃ = -c := rfl
@[simp] lemma tateFiveCurve_a₄ (c : ℚ) : (tateFiveCurve c).a₄ = 0 := rfl
@[simp] lemma tateFiveCurve_a₆ (c : ℚ) : (tateFiveCurve c).a₆ = 0 := rfl

def twoDivisionCubic (W : WeierstrassCurve ℚ) (x : ℚ) : ℚ :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

lemma twoDivisionCubic_tateFiveCurve (c x : ℚ) :
    twoDivisionCubic (tateFiveCurve c) x =
      4 * x ^ 3 + (c ^ 2 - 6 * c + 1) * x ^ 2 +
        2 * (c ^ 2 - c) * x + c ^ 2 := by
  simp only [twoDivisionCubic, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, tateFiveCurve_a₁, tateFiveCurve_a₂,
    tateFiveCurve_a₃, tateFiveCurve_a₄, tateFiveCurve_a₆]
  ring

lemma tateFiveCurve_discriminant (c : ℚ) :
    (tateFiveCurve c).Δ = c ^ 5 * (c ^ 2 - 11 * c - 1) := by
  exact Kubert.orderFiveCurve_discriminant c

lemma tateNormalCurve_parameters_eq_of_order_five
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (horder :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 5) :
    b = c := by
  exact Kubert.tateNormalCurve_parameters_eq_of_order_five
    b c hb h00 horder

theorem exists_tateFive_discriminant_of_order_five
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) (hQ : addOrderOf Q = 5) :
    ∃ c u : ℚ, u ≠ 0 ∧ c ≠ 0 ∧
      u ^ 12 * E.Δ = c ^ 5 * (c ^ 2 - 11 * c - 1) := by
  haveI : (E⁄ℚ).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ ℚ)).IsElliptic
  have hQ2 : Q + Q ≠ 0 := by
    intro h
    have hdvd : addOrderOf Q ∣ 2 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
        rw [two_nsmul]
        exact h)
    rw [hQ] at hdvd
    norm_num at hdvd
  have hQ3 : Q + Q + Q ≠ 0 := by
    intro h
    have hdvd : addOrderOf Q ∣ 3 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
        have hthree : (3 : ℕ) • Q = Q + Q + Q := by abel
        rw [hthree]
        exact h)
    rw [hQ] at hdvd
    norm_num at hdvd
  obtain ⟨b, c, u, hu, hb, h00, e, heQ, hdisc, -, -⟩ :=
    exists_tateNormalCurve_scaled (E⁄ℚ) Q hQ2 hQ3
  have hmarked :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 5 := by
    rw [← heQ, AddEquiv.addOrderOf_eq]
    exact hQ
  have hbc : b = c :=
    tateNormalCurve_parameters_eq_of_order_five b c hb h00 hmarked
  subst c
  refine ⟨b, u, hu, hb, ?_⟩
  have hbase : (E⁄ℚ).Δ = E.Δ := by
    simp [WeierstrassCurve.baseChange]
  rw [← hbase, hdisc]
  exact tateFiveCurve_discriminant b

def NoExceptionalQuartic_MCE : Prop :=
  ∀ {X Y e : ℤ}, IsCoprime X Y → X ≠ 0 → Y ≠ 0 →
    e ^ 2 ≠ X ^ 4 - 11 * X ^ 2 * Y ^ 2 - Y ^ 4

theorem not_isSquare_coprime_product
    (hquartic : NoExceptionalQuartic_MCE) {m n : ℤ}
    (hmn : IsCoprime m n) (hm : m ≠ 0) (hn : 0 < n) :
    ¬ IsSquare (m * n * (m ^ 2 - 11 * m * n - n ^ 2)) := by
  intro hsq
  set k : ℤ := m ^ 2 - 11 * m * n - n ^ 2 with hkdef
  have hk0 : k ≠ 0 := by
    intro hk
    rw [hkdef] at hk
    have hA : (2 * m - 11 * n) ^ 2 = 125 * n ^ 2 := by
      linear_combination 4 * hk
    obtain ⟨A₁, hA₁⟩ : (5 : ℤ) ∣ (2 * m - 11 * n) := by
      apply Int.Prime.dvd_pow' (k := 2) (by decide : Nat.Prime 5)
      refine ⟨25 * n ^ 2, ?_⟩
      push_cast
      linear_combination hA
    have hA₁sq : A₁ ^ 2 = 5 * n ^ 2 := by
      have h25 : (25 : ℤ) * A₁ ^ 2 = 25 * (5 * n ^ 2) := by
        linear_combination hA - (2 * m - 11 * n + 5 * A₁) * hA₁
      linarith
    obtain ⟨A₂, hA₂⟩ : (5 : ℤ) ∣ A₁ := by
      apply Int.Prime.dvd_pow' (k := 2) (by decide : Nat.Prime 5)
      refine ⟨n ^ 2, ?_⟩
      push_cast
      linear_combination hA₁sq
    have hnsq : n ^ 2 = 5 * A₂ ^ 2 := by
      have h5 : (5 : ℤ) * n ^ 2 = 5 * (5 * A₂ ^ 2) := by
        linear_combination -hA₁sq + (A₁ + 5 * A₂) * hA₂
      linarith
    have hfive_n : (5 : ℤ) ∣ n := by
      apply Int.Prime.dvd_pow' (k := 2) (by decide : Nat.Prime 5)
      refine ⟨A₂ ^ 2, ?_⟩
      push_cast
      linear_combination hnsq
    obtain ⟨n₁, hn₁⟩ := id hfive_n
    have hm5 : (5 : ℤ) ∣ m := by
      have h2m : (5 : ℤ) ∣ 2 * m :=
        ⟨A₁ + 11 * n₁, by linear_combination hA₁ + 11 * hn₁⟩
      rcases Int.Prime.dvd_mul' (by decide : Nat.Prime 5) h2m with h5two | h5m
      · norm_num at h5two
      · push_cast at h5m
        exact h5m
    exact absurd (Int.isUnit_iff.mp (hmn.isUnit_of_dvd' hm5 hfive_n)) (by norm_num)
  have hmk : IsCoprime m k := by
    have h := ((hmn.pow_right (n := 2)).neg_right).add_mul_left_right (m - 11 * n)
    have heq : -n ^ 2 + m * (m - 11 * n) = k := by
      rw [hkdef]
      ring
    rwa [heq] at h
  have hnk : IsCoprime n k := by
    have h := (hmn.symm.pow_right (n := 2)).add_mul_left_right (-(11 * m) - n)
    have heq : m ^ 2 + n * (-(11 * m) - n) = k := by
      rw [hkdef]
      ring
    rwa [heq] at h
  obtain ⟨s, hs⟩ := hsq
  obtain ⟨b, hb⟩ : ∃ b : ℤ, n = b ^ 2 ∨ n = -b ^ 2 :=
    Int.sq_of_isCoprime (hmn.symm.mul_right hnk) (c := s)
      (by linear_combination hs)
  obtain ⟨a, ha⟩ : ∃ a : ℤ, m = a ^ 2 ∨ m = -a ^ 2 :=
    Int.sq_of_isCoprime (hmn.mul_right hmk) (c := s)
      (by linear_combination hs)
  obtain ⟨e, he⟩ : ∃ e : ℤ, k = e ^ 2 ∨ k = -e ^ 2 :=
    Int.sq_of_isCoprime (hmk.symm.mul_right hnk.symm) (c := s)
      (by linear_combination hs)
  have hbn : n = b ^ 2 := by
    rcases hb with hb | hb
    · exact hb
    · exfalso
      linarith [sq_nonneg b]
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb] at hbn
    norm_num at hbn
    linarith
  have ha0 : a ≠ 0 := by
    intro ha0
    subst a
    apply hm
    rcases ha with ha | ha <;> simpa using ha
  have hprod : 0 < m * n * k := by
    refine lt_of_le_of_ne ?_ (Ne.symm (mul_ne_zero (mul_ne_zero hm hn.ne') hk0))
    rw [hs]
    exact mul_self_nonneg s
  have hmkpos : 0 < m * k := by
    by_contra h
    have hnonpos : m * k ≤ 0 := not_lt.mp h
    have : m * k * n ≤ 0 := mul_nonpos_iff.mpr (Or.inr ⟨hnonpos, hn.le⟩)
    linarith
  have hab : IsCoprime a b := by
    have hsquares : IsCoprime (a ^ 2) (b ^ 2) := by
      rcases ha with ha | ha
      · rw [← ha, ← hbn]
        exact hmn
      · have hneg : IsCoprime (-(a ^ 2)) (b ^ 2) := by
          rw [← ha, ← hbn]
          exact hmn
        simpa using hneg.neg_left
    have ha_dvd : a ∣ a ^ 2 := dvd_pow_self a (by norm_num)
    have hb_dvd : b ∣ b ^ 2 := dvd_pow_self b (by norm_num)
    have hba_sq : IsCoprime (b ^ 2) a :=
      (hsquares.of_isCoprime_of_dvd_left ha_dvd).symm
    have hba : IsCoprime b a := hba_sq.of_isCoprime_of_dvd_left hb_dvd
    exact hba.symm
  rcases ha with hma | hma <;> rcases he with hke | hke
  · have hq : e ^ 2 = a ^ 4 - 11 * a ^ 2 * b ^ 2 - b ^ 4 := by
      rw [← hke, hkdef, hma, hbn]
      ring
    exact hquartic hab ha0 hb0 hq
  · rw [hma, hke] at hmkpos
    nlinarith [sq_nonneg a, sq_nonneg e]
  · rw [hma, hke] at hmkpos
    nlinarith [sq_nonneg a, sq_nonneg e]
  · have hq0 : -e ^ 2 = a ^ 4 + 11 * a ^ 2 * b ^ 2 - b ^ 4 := by
      rw [← hke, hkdef, hma, hbn]
      ring
    have hq : e ^ 2 = b ^ 4 - 11 * b ^ 2 * a ^ 2 - a ^ 4 := by
      linarith
    exact hquartic hab.symm hb0 ha0 hq

lemma integral_certificate_of_rational_solution
    {c v : ℚ} (hcurve : v ^ 2 = c ^ 3 - 11 * c ^ 2 - c) :
    IsSquare
      (c.num * (c.den : ℤ) *
        (c.num ^ 2 - 11 * c.num * (c.den : ℤ) - (c.den : ℤ) ^ 2)) := by
  rw [← Rat.isSquare_intCast_iff]
  refine ⟨v * (c.den : ℚ) ^ 2, ?_⟩
  have hden : ((c.den : ℚ)) ≠ 0 := by
    exact_mod_cast c.den_ne_zero
  have hnum : (c.num : ℚ) = c * (c.den : ℚ) :=
    (div_eq_iff hden).mp (Rat.num_div_den c)
  push_cast
  rw [hnum]
  linear_combination -((c.den : ℚ)) ^ 4 * hcurve

theorem no_rational_solution
    (hquartic : NoExceptionalQuartic_MCE) {c v : ℚ} (hc : c ≠ 0) :
    v ^ 2 ≠ c ^ 3 - 11 * c ^ 2 - c := by
  intro hcurve
  have hcoprime : IsCoprime c.num (c.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using c.reduced)
  have hnum : c.num ≠ 0 := Rat.num_ne_zero.mpr hc
  have hden : (0 : ℤ) < (c.den : ℤ) := by
    exact_mod_cast c.den_pos
  exact not_isSquare_coprime_product hquartic hcoprime hnum hden
    (integral_certificate_of_rational_solution hcurve)

lemma conductorTwenty_solution_of_discriminants
    {c u D t : ℚ} (hc : c ≠ 0)
    (htate : u ^ 12 * D = c ^ 5 * (c ^ 2 - 11 * c - 1))
    (hsquare : D = t ^ 2) :
    (u ^ 6 * t / c ^ 2) ^ 2 = c ^ 3 - 11 * c ^ 2 - c := by
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (pow_ne_zero 2 hc))]
  linear_combination htate - u ^ 12 * hsquare

lemma exists_two_torsion_coordinates
    {W : WeierstrassCurve.Affine ℚ} (T : W.Point)
    (hT2 : T + T = 0) (hT0 : T ≠ 0) :
    ∃ x y : ℚ,
      (∃ hns : W.Nonsingular x y,
        T = WeierstrassCurve.Affine.Point.some x y hns) ∧
      W.Equation x y ∧ y = W.negY x y := by
  rcases T with _ | ⟨x, y, hns⟩
  · exact (hT0 rfl).elim
  · have hneg :
        -WeierstrassCurve.Affine.Point.some x y hns =
          WeierstrassCurve.Affine.Point.some x y hns :=
      neg_eq_of_add_eq_zero_left hT2
    rw [WeierstrassCurve.Affine.Point.neg_some] at hneg
    have hy : W.negY x y = y :=
      (WeierstrassCurve.Affine.Point.some.inj hneg).2
    exact ⟨x, y, ⟨hns, rfl⟩, hns.1, hy.symm⟩

theorem exists_discriminant_square_of_full_two_torsion
    (E : WeierstrassCurve ℚ)
    (f : (ZMod 2 × ZMod 2) →+ (E⁄ℚ).Point)
    (hf : Function.Injective f) :
    ∃ d : ℚ, E.Δ = d ^ 2 := by
  have htwo₁ : f (1, 0) + f (1, 0) = 0 := by
    rw [← map_add, show ((1 : ZMod 2), (0 : ZMod 2)) + (1, 0) = 0 by decide,
      map_zero]
  have htwo₂ : f (0, 1) + f (0, 1) = 0 := by
    rw [← map_add, show ((0 : ZMod 2), (1 : ZMod 2)) + (0, 1) = 0 by decide,
      map_zero]
  have htwo₃ : f (1, 1) + f (1, 1) = 0 := by
    rw [← map_add, show ((1 : ZMod 2), (1 : ZMod 2)) + (1, 1) = 0 by decide,
      map_zero]
  have hne₁ : f (1, 0) ≠ 0 := fun h =>
    (by
      apply (show ((1 : ZMod 2), (0 : ZMod 2)) ≠ 0 by decide)
      exact hf (h.trans (map_zero f).symm))
  have hne₂ : f (0, 1) ≠ 0 := fun h =>
    (by
      apply (show ((0 : ZMod 2), (1 : ZMod 2)) ≠ 0 by decide)
      exact hf (h.trans (map_zero f).symm))
  have hne₃ : f (1, 1) ≠ 0 := fun h =>
    (by
      apply (show ((1 : ZMod 2), (1 : ZMod 2)) ≠ 0 by decide)
      exact hf (h.trans (map_zero f).symm))
  have hne₁₂ : f (1, 0) ≠ f (0, 1) := fun h =>
    (show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide) (hf h)
  have hne₁₃ : f (1, 0) ≠ f (1, 1) := fun h =>
    (show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (1, 1) by decide) (hf h)
  have hne₂₃ : f (0, 1) ≠ f (1, 1) := fun h =>
    (show ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 1) by decide) (hf h)
  obtain ⟨x₁, y₁, ⟨hns₁, hpoint₁⟩, heq₁, hneg₁⟩ :=
    exists_two_torsion_coordinates (f (1, 0)) htwo₁ hne₁
  obtain ⟨x₂, y₂, ⟨hns₂, hpoint₂⟩, heq₂, hneg₂⟩ :=
    exists_two_torsion_coordinates (f (0, 1)) htwo₂ hne₂
  obtain ⟨x₃, y₃, ⟨hns₃, hpoint₃⟩, heq₃, hneg₃⟩ :=
    exists_two_torsion_coordinates (f (1, 1)) htwo₃ hne₃
  rw [WeierstrassCurve.Affine.negY] at hneg₁ hneg₂ hneg₃
  rw [WeierstrassCurve.Affine.equation_iff] at heq₁ heq₂ heq₃
  have hx₁₂ : x₁ ≠ x₂ := by
    intro hx
    subst x₂
    have hy : y₁ = y₂ := by linarith
    subst y₂
    rw [hpoint₁, hpoint₂] at hne₁₂
    exact hne₁₂ rfl
  have hx₁₃ : x₁ ≠ x₃ := by
    intro hx
    subst x₃
    have hy : y₁ = y₃ := by linarith
    subst y₃
    rw [hpoint₁, hpoint₃] at hne₁₃
    exact hne₁₃ rfl
  have hx₂₃ : x₂ ≠ x₃ := by
    intro hx
    subst x₃
    have hy : y₂ = y₃ := by linarith
    subst y₃
    rw [hpoint₂, hpoint₃] at hne₂₃
    exact hne₂₃ rfl
  have hroot₁ :
      4 * x₁ ^ 3 + ((E⁄ℚ).a₁ ^ 2 + 4 * (E⁄ℚ).a₂) * x₁ ^ 2 +
        (2 * (E⁄ℚ).a₁ * (E⁄ℚ).a₃ + 4 * (E⁄ℚ).a₄) * x₁ +
        ((E⁄ℚ).a₃ ^ 2 + 4 * (E⁄ℚ).a₆) = 0 := by
    linear_combination
      (2 * y₁ + (E⁄ℚ).a₁ * x₁ + (E⁄ℚ).a₃) * hneg₁ - 4 * heq₁
  have hroot₂ :
      4 * x₂ ^ 3 + ((E⁄ℚ).a₁ ^ 2 + 4 * (E⁄ℚ).a₂) * x₂ ^ 2 +
        (2 * (E⁄ℚ).a₁ * (E⁄ℚ).a₃ + 4 * (E⁄ℚ).a₄) * x₂ +
        ((E⁄ℚ).a₃ ^ 2 + 4 * (E⁄ℚ).a₆) = 0 := by
    linear_combination
      (2 * y₂ + (E⁄ℚ).a₁ * x₂ + (E⁄ℚ).a₃) * hneg₂ - 4 * heq₂
  have hroot₃ :
      4 * x₃ ^ 3 + ((E⁄ℚ).a₁ ^ 2 + 4 * (E⁄ℚ).a₂) * x₃ ^ 2 +
        (2 * (E⁄ℚ).a₁ * (E⁄ℚ).a₃ + 4 * (E⁄ℚ).a₄) * x₃ +
        ((E⁄ℚ).a₃ ^ 2 + 4 * (E⁄ℚ).a₆) = 0 := by
    linear_combination
      (2 * y₃ + (E⁄ℚ).a₁ * x₃ + (E⁄ℚ).a₃) * hneg₃ - 4 * heq₃
  obtain ⟨hb₂, hb₄, hb₆⟩ :=
    FullFour.cubic_coefficients_of_three_roots
      hx₁₂ hx₁₃ hx₂₃ hroot₁ hroot₂ hroot₃
  have ha₁ : (E⁄ℚ).a₁ = E.a₁ := by simp [WeierstrassCurve.baseChange]
  have ha₂ : (E⁄ℚ).a₂ = E.a₂ := by simp [WeierstrassCurve.baseChange]
  have ha₃ : (E⁄ℚ).a₃ = E.a₃ := by simp [WeierstrassCurve.baseChange]
  have ha₄ : (E⁄ℚ).a₄ = E.a₄ := by simp [WeierstrassCurve.baseChange]
  have ha₆ : (E⁄ℚ).a₆ = E.a₆ := by simp [WeierstrassCurve.baseChange]
  simp only [ha₁, ha₂, ha₃, ha₄, ha₆] at hb₂ hb₄ hb₆
  have hB₂ : E.b₂ = -4 * (x₁ + x₂ + x₃) := by
    simp only [WeierstrassCurve.b₂]
    linarith
  have hB₄ : E.b₄ = 2 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) := by
    simp only [WeierstrassCurve.b₄]
    linarith
  have hB₆ : E.b₆ = -4 * (x₁ * x₂ * x₃) := by
    simp only [WeierstrassCurve.b₆]
    linarith
  have hB₈ : E.b₈ = (E.b₂ * E.b₆ - E.b₄ ^ 2) / 4 := by
    have h := E.b_relation
    linarith
  refine ⟨4 * (x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃), ?_⟩
  simp only [WeierstrassCurve.Δ, hB₈, hB₂, hB₄, hB₆]
  ring

theorem false_of_full_two_torsion_and_order_five
    (hquartic : NoExceptionalQuartic_MCE)
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (f : (ZMod 2 × ZMod 2) →+ (E⁄ℚ).Point)
    (hf : Function.Injective f)
    (Q : (E⁄ℚ).Point) (hQ : addOrderOf Q = 5) :
    False := by
  obtain ⟨t, ht⟩ := exists_discriminant_square_of_full_two_torsion E f hf
  obtain ⟨c, u, hu, hc, hdisc⟩ :=
    exists_tateFive_discriminant_of_order_five E Q hQ
  apply no_rational_solution hquartic hc
  exact conductorTwenty_solution_of_discriminants hc hdisc ht

theorem forbidsEmbedding_zmod_two_prod_ten_of_quartic
    (hquartic : NoExceptionalQuartic_MCE)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ForbidsEmbedding (ZMod 2 × ZMod 10) (E⁄ℚ).Point := by
  intro f hf
  let crt : ZMod 10 ≃+ ZMod 2 × ZMod 5 :=
    (ZMod.chineseRemainder (by norm_num : Nat.Coprime 2 5)).toAddEquiv
  let g : ZMod 2 →+ ZMod 10 :=
    crt.symm.toAddMonoidHom.comp (AddMonoidHom.inl (ZMod 2) (ZMod 5))
  have hg : Function.Injective g :=
    crt.symm.injective.comp (fun _ _ h => congrArg Prod.fst h)
  let f₂ : (ZMod 2 × ZMod 2) →+ (E⁄ℚ).Point :=
    f.comp ((AddMonoidHom.id (ZMod 2)).prodMap g)
  have hf₂ : Function.Injective f₂ := by
    apply hf.comp
    rw [AddMonoidHom.coe_prodMap]
    exact Function.Injective.prodMap (fun _ _ h => h) hg
  let Q : (E⁄ℚ).Point := f ((0 : ZMod 2), (2 : ZMod 10))
  have hQ : addOrderOf Q = 5 := by
    dsimp [Q]
    rw [addOrderOf_injective f hf]
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact addOrderOf_eq_prime (by decide) (by decide)
  exact false_of_full_two_torsion_and_order_five hquartic E f₂ hf₂ Q hQ

end ExceptionalTwoTen
end MazurTorsion
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalTwoTen === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFifteenModel === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def orderFifteenRawPolynomial (r q : ℚ) : ℚ :=
  r ^ 3 -
    r ^ 2 * q ^ 5 + 7 * r ^ 2 * q ^ 4 -
    18 * r ^ 2 * q ^ 3 + 19 * r ^ 2 * q ^ 2 -
    10 * r ^ 2 * q - r * q ^ 5 + 4 * r * q ^ 4 -
    5 * r * q ^ 2 + 5 * r * q -
    q ^ 5 + q ^ 4 - q ^ 3 + q ^ 2 - q

def orderFifteenRawR (b c : ℚ) : ℚ :=
  b / c

def orderFifteenRawQ (b c : ℚ) : ℚ :=
  c ^ 2 / (b - c)

def orderFifteenPlaneTOfRaw (r q : ℚ) : ℚ :=
  -(q ^ 2 * r + q ^ 2 - 3 * q * r + r) /
    ((q - 1) * (q * r - 2 * r + 1))

def orderFifteenPlaneSOfRaw (r q : ℚ) : ℚ :=
  -(q ^ 2 - q * r ^ 2 - q * r + 3 * r ^ 2 - 3 * r + 1) /
    (q * r - 2 * r + 1) ^ 2

def orderFifteenPlaneT (b c : ℚ) : ℚ :=
  orderFifteenPlaneTOfRaw
    (orderFifteenRawR b c) (orderFifteenRawQ b c)

def orderFifteenPlaneS (b c : ℚ) : ℚ :=
  orderFifteenPlaneSOfRaw
    (orderFifteenRawR b c) (orderFifteenRawQ b c)

def orderFifteenModelU (b c : ℚ) : ℚ :=
  4 * (orderFifteenPlaneT b c + 1)

def orderFifteenModelV (b c : ℚ) : ℚ :=
  4 *
    (2 * orderFifteenPlaneS b c +
      orderFifteenPlaneT b c + 1)

theorem orderFifteenRawPolynomial_eq_zero
    {b c : ℚ} (hc : c ≠ 0) (hbc : b ≠ c)
    (hpoly : orderFifteenPolynomial b c = 0) :
    orderFifteenRawPolynomial
      (orderFifteenRawR b c) (orderFifteenRawQ b c) = 0 := by
  have hd : b - c ≠ 0 :=
    sub_ne_zero.mpr hbc
  dsimp [orderFifteenRawR, orderFifteenRawQ,
    orderFifteenRawPolynomial]
  simp only [orderFifteenPolynomial] at hpoly
  field_simp [hc, hd]
  linear_combination -hpoly

private lemma raw_q_ne_one
    {r q : ℚ} (hr1 : r ≠ 1)
    (hraw : orderFifteenRawPolynomial r q = 0) :
    q ≠ 1 := by
  intro hq
  subst q
  have hpower : (r - 1) ^ 3 = 0 := by
    simp only [orderFifteenRawPolynomial] at hraw
    linear_combination hraw
  exact (pow_ne_zero 3 (sub_ne_zero.mpr hr1)) hpower

private lemma raw_middle_denominator_ne_zero
    {r q : ℚ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hraw : orderFifteenRawPolynomial r q = 0) :
    q * r - 2 * r + 1 ≠ 0 := by
  intro hmiddle
  have hq : q = (2 * r - 1) / r := by
    field_simp [hr0]
    linarith
  have hid :
      orderFifteenRawPolynomial r ((2 * r - 1) / r) =
        (r - 1) ^ 8 / r ^ 5 := by
    simp only [orderFifteenRawPolynomial]
    field_simp [hr0]
    ring
  rw [hq, hid] at hraw
  field_simp [hr0] at hraw
  have hpower : (r - 1) ^ 8 = 0 := by
    simpa using hraw
  exact (pow_ne_zero 8 (sub_ne_zero.mpr hr1)) hpower

private lemma raw_zero_abscissa_factor_ne_zero
    {r q : ℚ} (hq1 : q ≠ 1)
    (hraw : orderFifteenRawPolynomial r q = 0) :
    q ^ 2 - q - r + 1 ≠ 0 := by
  intro hfactor
  have hr : r = q ^ 2 - q + 1 := by
    linarith
  have hid :
      orderFifteenRawPolynomial (q ^ 2 - q + 1) q =
        -(q - 1) ^ 9 := by
    simp only [orderFifteenRawPolynomial]
    ring
  rw [hr, hid] at hraw
  have hpower : (q - 1) ^ 9 = 0 :=
    neg_eq_zero.mp hraw
  exact (pow_ne_zero 9 (sub_ne_zero.mpr hq1)) hpower

private lemma raw_four_abscissa_factor_ne_zero
    {r q : ℚ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hraw : orderFifteenRawPolynomial r q = 0) :
    q ^ 2 * r + q ^ 2 - 3 * q * r + r ≠ 0 := by
  intro hfactor
  have hcoefficient : q ^ 2 - 3 * q + 1 ≠ 0 := by
    intro hcoefficient
    have hqSq : q ^ 2 = 0 := by
      linear_combination hfactor - r * hcoefficient
    exact (pow_ne_zero 2 hq0) hqSq
  have hr :
      r = -q ^ 2 / (q ^ 2 - 3 * q + 1) := by
    apply (eq_div_iff hcoefficient).2
    linear_combination hfactor
  let m : ℚ := q ^ 2 - 3 * q + 1
  have hm : m = q ^ 2 - 3 * q + 1 :=
    rfl
  have hm0 : m ≠ 0 := by
    simpa [m] using hcoefficient
  have hid :
      orderFifteenRawPolynomial
          (-q ^ 2 / m) q =
        -q * (q - 1) ^ 10 /
          m ^ 3 := by
    simp only [orderFifteenRawPolynomial]
    field_simp [hm0]
    rw [hm]
    ring
  have hrm : r = -q ^ 2 / m := by
    simpa [m] using hr
  rw [hrm, hid] at hraw
  have hdenominator :
      m ^ 3 ≠ 0 :=
    pow_ne_zero 3 hm0
  have hnumerator :
      -q * (q - 1) ^ 10 = 0 :=
    (div_eq_zero_iff.mp hraw).resolve_right hdenominator
  have hnonzero :
      -q * (q - 1) ^ 10 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hq0)
      (pow_ne_zero 10 (sub_ne_zero.mpr hq1))
  exact hnonzero hnumerator

private lemma plane_equation_of_numerator
    {a n d l : ℚ} (ha : a ≠ 0) (hn : n ≠ 0)
    (hnum :
      a ^ 3 * l ^ 2 + a ^ 2 * n * l * d -
        a ^ 3 * n ^ 2 * l + n * d ^ 3 -
        a * n ^ 2 * d ^ 2 = 0) :
    (-l / n ^ 2) ^ 2 +
          (-l / n ^ 2) * (-d / (a * n)) +
          (-l / n ^ 2) =
        (-d / (a * n)) ^ 3 +
          (-d / (a * n)) ^ 2 := by
  field_simp [ha, hn]
  linear_combination hnum

private lemma four_neg_div_add_one
    {a n d k : ℚ} (ha : a ≠ 0) (hn : n ≠ 0)
    (hrelation : a * n - d = -k) :
    4 * ((-d) / (a * n) + 1) =
      -4 * k / (a * n) := by
  field_simp [ha, hn]
  linear_combination hrelation

theorem orderFifteenPlane_equation_of_raw
    {r q : ℚ} (hq1 : q ≠ 1)
    (hmiddle : q * r - 2 * r + 1 ≠ 0)
    (hraw : orderFifteenRawPolynomial r q = 0) :
    let t := orderFifteenPlaneTOfRaw r q
    let s := orderFifteenPlaneSOfRaw r q
    s ^ 2 + s * t + s = t ^ 3 + t ^ 2 := by
  have hqsub : q - 1 ≠ 0 :=
    sub_ne_zero.mpr hq1
  have hnumerator :
      (q - 1) ^ 3 *
            (q ^ 2 - q * r ^ 2 - q * r + 3 * r ^ 2 - 3 * r + 1) ^ 2 +
          (q - 1) ^ 2 * (q * r - 2 * r + 1) *
            (q ^ 2 - q * r ^ 2 - q * r + 3 * r ^ 2 - 3 * r + 1) *
            (q ^ 2 * r + q ^ 2 - 3 * q * r + r) -
          (q - 1) ^ 3 * (q * r - 2 * r + 1) ^ 2 *
            (q ^ 2 - q * r ^ 2 - q * r + 3 * r ^ 2 - 3 * r + 1) +
          (q * r - 2 * r + 1) *
            (q ^ 2 * r + q ^ 2 - 3 * q * r + r) ^ 3 -
          (q - 1) * (q * r - 2 * r + 1) ^ 2 *
            (q ^ 2 * r + q ^ 2 - 3 * q * r + r) ^ 2 =
        0 := by
    simp only [orderFifteenRawPolynomial] at hraw
    linear_combination
      -(q ^ 2 * r + q ^ 2 - 3 * q * r + r) * hraw
  simpa [orderFifteenPlaneTOfRaw, orderFifteenPlaneSOfRaw] using
    plane_equation_of_numerator hqsub hmiddle hnumerator

private lemma raw_r_ne_zero
    {b c : ℚ} (hb : b ≠ 0) (hc : c ≠ 0) :
    orderFifteenRawR b c ≠ 0 := by
  exact div_ne_zero hb hc

private lemma raw_r_ne_one
    {b c : ℚ} (hc : c ≠ 0) (hbc : b ≠ c) :
    orderFifteenRawR b c ≠ 1 := by
  intro hr
  simp only [orderFifteenRawR] at hr
  have hcleared := (div_eq_iff hc).mp hr
  exact hbc (by simpa using hcleared)

private lemma raw_q_ne_zero
    {b c : ℚ} (hc : c ≠ 0) (hbc : b ≠ c) :
    orderFifteenRawQ b c ≠ 0 := by
  exact div_ne_zero (pow_ne_zero 2 hc)
    (sub_ne_zero.mpr hbc)

private lemma raw_q_ne_one_of_admissible
    {b c : ℚ} (hbc : b ≠ c)
    (hA : c ^ 2 + c - b ≠ 0) :
    orderFifteenRawQ b c ≠ 1 := by
  intro hq
  simp only [orderFifteenRawQ] at hq
  have hcleared :=
    (div_eq_iff (sub_ne_zero.mpr hbc)).mp hq
  apply hA
  linear_combination hcleared

theorem orderFifteenPlane_denominators_ne_zero
    {b c : ℚ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : b ≠ c) (hA : c ^ 2 + c - b ≠ 0)
    (hpoly : orderFifteenPolynomial b c = 0) :
    (orderFifteenRawQ b c - 1) *
          (orderFifteenRawQ b c * orderFifteenRawR b c -
            2 * orderFifteenRawR b c + 1) ≠ 0 ∧
      (orderFifteenRawQ b c * orderFifteenRawR b c -
          2 * orderFifteenRawR b c + 1) ^ 2 ≠ 0 := by
  have hr0 := raw_r_ne_zero hb hc
  have hr1 := raw_r_ne_one hc hbc
  have hraw :=
    orderFifteenRawPolynomial_eq_zero hc hbc hpoly
  have hq1 :=
    raw_q_ne_one_of_admissible hbc hA
  have hmiddle :=
    raw_middle_denominator_ne_zero hr0 hr1 hraw
  exact ⟨mul_ne_zero (sub_ne_zero.mpr hq1) hmiddle,
    pow_ne_zero 2 hmiddle⟩

theorem orderFifteenModel_plane_equation
    {b c : ℚ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : b ≠ c) (hA : c ^ 2 + c - b ≠ 0)
    (hpoly : orderFifteenPolynomial b c = 0) :
    orderFifteenPlaneS b c ^ 2 +
          orderFifteenPlaneS b c * orderFifteenPlaneT b c +
          orderFifteenPlaneS b c =
        orderFifteenPlaneT b c ^ 3 +
          orderFifteenPlaneT b c ^ 2 := by
  have hr0 := raw_r_ne_zero hb hc
  have hr1 := raw_r_ne_one hc hbc
  have hraw :=
    orderFifteenRawPolynomial_eq_zero hc hbc hpoly
  have hq1 :=
    raw_q_ne_one_of_admissible hbc hA
  have hmiddle :=
    raw_middle_denominator_ne_zero hr0 hr1 hraw
  simpa [orderFifteenPlaneT, orderFifteenPlaneS] using
    orderFifteenPlane_equation_of_raw hq1 hmiddle hraw

theorem orderFifteenModel_curve_equation
    {b c : ℚ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : b ≠ c) (hA : c ^ 2 + c - b ≠ 0)
    (hpoly : orderFifteenPolynomial b c = 0) :
    orderFifteenModelV b c ^ 2 =
      orderFifteenModelU b c *
        (orderFifteenModelU b c ^ 2 -
          7 * orderFifteenModelU b c + 16) := by
  have hplane :=
    orderFifteenModel_plane_equation hb hc hbc hA hpoly
  simpa [orderFifteenModelU, orderFifteenModelV] using
    MazurTorsion.XOneFifteen.to_curve_equation hplane

theorem orderFifteenModel_nonsingular
    {b c : ℚ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : b ≠ c) (hA : c ^ 2 + c - b ≠ 0)
    (hpoly : orderFifteenPolynomial b c = 0) :
    MazurTorsion.XOneFifteen.curve.toAffine.Nonsingular
      (orderFifteenModelU b c) (orderFifteenModelV b c) := by
  apply WeierstrassCurve.Affine.equation_iff_nonsingular.mp
  rw [WeierstrassCurve.Affine.equation_iff]
  norm_num [MazurTorsion.XOneFifteen.curve]
  linear_combination
    orderFifteenModel_curve_equation hb hc hbc hA hpoly

theorem orderFifteenModelU_ne_zero
    {b c : ℚ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : b ≠ c) (hA : c ^ 2 + c - b ≠ 0)
    (hpoly : orderFifteenPolynomial b c = 0) :
    orderFifteenModelU b c ≠ 0 := by
  let r := orderFifteenRawR b c
  let q := orderFifteenRawQ b c
  have hr0 : r ≠ 0 := by
    simpa [r] using raw_r_ne_zero hb hc
  have hr1 : r ≠ 1 := by
    simpa [r] using raw_r_ne_one hc hbc
  have hraw : orderFifteenRawPolynomial r q = 0 := by
    simpa [r, q] using
      orderFifteenRawPolynomial_eq_zero hc hbc hpoly
  have hq1 : q ≠ 1 := by
    simpa [q] using raw_q_ne_one_of_admissible hbc hA
  have hmiddle : q * r - 2 * r + 1 ≠ 0 :=
    raw_middle_denominator_ne_zero hr0 hr1 hraw
  have hfactor : q ^ 2 - q - r + 1 ≠ 0 :=
    raw_zero_abscissa_factor_ne_zero hq1 hraw
  have hcoordinate :
      orderFifteenModelU b c =
        -4 * (q ^ 2 - q - r + 1) /
          ((q - 1) * (q * r - 2 * r + 1)) := by
    simp only [orderFifteenModelU, orderFifteenPlaneT,
      orderFifteenPlaneTOfRaw]
    change
      4 *
          ((-(q ^ 2 * r + q ^ 2 - 3 * q * r + r)) /
              ((q - 1) * (q * r - 2 * r + 1)) + 1) =
        -4 * (q ^ 2 - q - r + 1) /
          ((q - 1) * (q * r - 2 * r + 1))
    apply four_neg_div_add_one
      (sub_ne_zero.mpr hq1) hmiddle
    ring
  rw [hcoordinate]
  exact div_ne_zero (mul_ne_zero (by norm_num) hfactor)
    (mul_ne_zero (sub_ne_zero.mpr hq1) hmiddle)

theorem orderFifteenModelU_ne_four
    {b c : ℚ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : b ≠ c) (hA : c ^ 2 + c - b ≠ 0)
    (hpoly : orderFifteenPolynomial b c = 0) :
    orderFifteenModelU b c ≠ 4 := by
  let r := orderFifteenRawR b c
  let q := orderFifteenRawQ b c
  have hr0 : r ≠ 0 := by
    simpa [r] using raw_r_ne_zero hb hc
  have hr1 : r ≠ 1 := by
    simpa [r] using raw_r_ne_one hc hbc
  have hq0 : q ≠ 0 := by
    simpa [q] using raw_q_ne_zero hc hbc
  have hraw : orderFifteenRawPolynomial r q = 0 := by
    simpa [r, q] using
      orderFifteenRawPolynomial_eq_zero hc hbc hpoly
  have hq1 : q ≠ 1 := by
    simpa [q] using raw_q_ne_one_of_admissible hbc hA
  have hmiddle : q * r - 2 * r + 1 ≠ 0 :=
    raw_middle_denominator_ne_zero hr0 hr1 hraw
  have hfactor :
      q ^ 2 * r + q ^ 2 - 3 * q * r + r ≠ 0 :=
    raw_four_abscissa_factor_ne_zero hq0 hq1 hraw
  have hcoordinate :
      orderFifteenModelU b c - 4 =
        -4 * (q ^ 2 * r + q ^ 2 - 3 * q * r + r) /
          ((q - 1) * (q * r - 2 * r + 1)) := by
    simp only [orderFifteenModelU, orderFifteenPlaneT,
      orderFifteenPlaneTOfRaw]
    change
      4 *
            ((-(q ^ 2 * r + q ^ 2 - 3 * q * r + r)) /
              ((q - 1) * (q * r - 2 * r + 1)) + 1) -
          4 =
        -4 * (q ^ 2 * r + q ^ 2 - 3 * q * r + r) /
          ((q - 1) * (q * r - 2 * r + 1))
    ring
  intro hU
  have hzero : orderFifteenModelU b c - 4 = 0 :=
    sub_eq_zero.mpr hU
  rw [hcoordinate] at hzero
  exact
    (div_ne_zero (mul_ne_zero (by norm_num) hfactor)
      (mul_ne_zero (sub_ne_zero.mpr hq1) hmiddle)) hzero

theorem orderFifteenModel_of_admissible
    {b c : ℚ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : b ≠ c) (hA : c ^ 2 + c - b ≠ 0)
    (hpoly : orderFifteenPolynomial b c = 0) :
    MazurTorsion.XOneFifteen.curve.toAffine.Nonsingular
        (orderFifteenModelU b c) (orderFifteenModelV b c) ∧
      orderFifteenModelU b c ≠ 0 ∧
      orderFifteenModelU b c ≠ 4 := by
  exact ⟨orderFifteenModel_nonsingular hb hc hbc hA hpoly,
    orderFifteenModelU_ne_zero hb hc hbc hA hpoly,
    orderFifteenModelU_ne_four hb hc hbc hA hpoly⟩

theorem exists_orderFifteenModel_of_exact_order
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) (hQ : addOrderOf Q = 15) :
    ∃ b c : ℚ,
      MazurTorsion.XOneFifteen.curve.toAffine.Nonsingular
          (orderFifteenModelU b c) (orderFifteenModelV b c) ∧
        orderFifteenModelU b c ≠ 0 ∧
        orderFifteenModelU b c ≠ 4 := by
  obtain ⟨b, c, _u, _hu, hb, hc, hbc, hA, hpoly, _hdisc⟩ :=
    exists_tateOrderFifteen_certificate E Q hQ
  exact ⟨b, c,
    orderFifteenModel_of_admissible hb hc hbc hA hpoly⟩

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFifteenModel === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.X34 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/EllipticCurve/IntegerPrimeSpecialization.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open WeierstrassCurve

namespace MazurTorsion.IntegerPrimeSpecialization

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
open WeierstrassCurve.Affine

def integerPrime (p : ℕ) [Fact p.Prime] : HeightOneSpectrum ℤ :=
  .ofPrime (p := Ideal.span {(p : ℤ)})
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Fact.out))

@[simp] theorem integerPrime_asIdeal (p : ℕ) [Fact p.Prime] :
    (integerPrime p).asIdeal = Ideal.span {(p : ℤ)} :=
  rfl

private instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

def atThree : HeightOneSpectrum ℤ := integerPrime 3

def atFive : HeightOneSpectrum ℤ := integerPrime 5

def atEleven : HeightOneSpectrum ℤ := integerPrime 11

@[simp] theorem atThree_asIdeal : atThree.asIdeal = Ideal.span {(3 : ℤ)} :=
  rfl

@[simp] theorem atFive_asIdeal : atFive.asIdeal = Ideal.span {(5 : ℤ)} :=
  rfl

@[simp] theorem atEleven_asIdeal : atEleven.asIdeal = Ideal.span {(11 : ℤ)} :=
  rfl

theorem three_mem_atThree : (3 : ℤ) ∈ atThree.asIdeal := by
  rw [atThree_asIdeal]
  exact Ideal.mem_span_singleton_self 3

theorem three_not_mem_atThree_pow_two : (3 : ℤ) ∉ atThree.asIdeal ^ (3 - 1) := by
  rw [atThree_asIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  norm_num

theorem five_mem_atFive : (5 : ℤ) ∈ atFive.asIdeal := by
  rw [atFive_asIdeal]
  exact Ideal.mem_span_singleton_self 5

theorem five_not_mem_atFive_pow_four : (5 : ℤ) ∉ atFive.asIdeal ^ (5 - 1) := by
  rw [atFive_asIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  norm_num

theorem eleven_mem_atEleven : (11 : ℤ) ∈ atEleven.asIdeal := by
  rw [atEleven_asIdeal]
  exact Ideal.mem_span_singleton_self 11

theorem eleven_not_mem_atEleven_pow_ten :
    (11 : ℤ) ∉ atEleven.asIdeal ^ (11 - 1) := by
  rw [atEleven_asIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  norm_num

instance : DecidableEq (ℤ ⧸ atThree.asIdeal) :=
  (Int.quotientSpanNatEquivZMod 3).toEquiv.decidableEq

instance : DecidableEq (ℤ ⧸ atFive.asIdeal) :=
  (Int.quotientSpanNatEquivZMod 5).toEquiv.decidableEq

instance : DecidableEq (ℤ ⧸ atEleven.asIdeal) :=
  (Int.quotientSpanNatEquivZMod 11).toEquiv.decidableEq

noncomputable def residueThreeAlgEquiv : (ℤ ⧸ atThree.asIdeal) ≃ₐ[ℤ] ZMod 3 :=
  AlgEquiv.ofRingEquiv (f := Int.quotientSpanNatEquivZMod 3) fun x ↦ by
    change (Int.quotientSpanNatEquivZMod 3 :
      (ℤ ⧸ Ideal.span {((3 : ℕ) : ℤ)}) →+* ZMod 3)
        (Ideal.Quotient.mk (Ideal.span {((3 : ℕ) : ℤ)}) x) = Int.castRingHom (ZMod 3) x
    simpa only [RingHom.comp_apply] using DFunLike.congr_fun
      (Int.quotientSpanNatEquivZMod_comp_Quotient_mk 3) x

noncomputable def residueFiveAlgEquiv : (ℤ ⧸ atFive.asIdeal) ≃ₐ[ℤ] ZMod 5 :=
  AlgEquiv.ofRingEquiv (f := Int.quotientSpanNatEquivZMod 5) fun x ↦ by
    change (Int.quotientSpanNatEquivZMod 5 :
      (ℤ ⧸ Ideal.span {((5 : ℕ) : ℤ)}) →+* ZMod 5)
        (Ideal.Quotient.mk (Ideal.span {((5 : ℕ) : ℤ)}) x) = Int.castRingHom (ZMod 5) x
    simpa only [RingHom.comp_apply] using DFunLike.congr_fun
      (Int.quotientSpanNatEquivZMod_comp_Quotient_mk 5) x

noncomputable def residueElevenAlgEquiv : (ℤ ⧸ atEleven.asIdeal) ≃ₐ[ℤ] ZMod 11 :=
  AlgEquiv.ofRingEquiv (f := Int.quotientSpanNatEquivZMod 11) fun x ↦ by
    change (Int.quotientSpanNatEquivZMod 11 :
      (ℤ ⧸ Ideal.span {((11 : ℕ) : ℤ)}) →+* ZMod 11)
        (Ideal.Quotient.mk (Ideal.span {((11 : ℕ) : ℤ)}) x) = Int.castRingHom (ZMod 11) x
    simpa only [RingHom.comp_apply] using DFunLike.congr_fun
      (Int.quotientSpanNatEquivZMod_comp_Quotient_mk 11) x

theorem natCast_mem_completion_maximalIdeal_pow_iff
    (v : HeightOneSpectrum ℤ) {p n : ℕ} :
    (p : v.adicCompletionIntegers ℚ) ∈
        maximalIdeal (v.adicCompletionIntegers ℚ) ^ n ↔
      (p : ℤ) ∈ v.asIdeal ^ n := by
  rw [show (p : v.adicCompletionIntegers ℚ) =
      algebraMap ℤ (v.adicCompletionIntegers ℚ) (p : ℤ) from (map_natCast _ p).symm,
    algebraMap_mem_maximalIdeal_pow_iff]

theorem five_mem_completion_maximalIdeal :
    (5 : atFive.adicCompletionIntegers ℚ) ∈
      maximalIdeal (atFive.adicCompletionIntegers ℚ) := by
  have h : (5 : ℤ) ∈ atFive.asIdeal ^ 1 := by
    rw [pow_one]
    exact five_mem_atFive
  simpa [pow_one] using
    (natCast_mem_completion_maximalIdeal_pow_iff atFive (p := 5) (n := 1)).mpr h

theorem five_not_mem_completion_maximalIdeal_pow_four :
    (5 : atFive.adicCompletionIntegers ℚ) ∉
      maximalIdeal (atFive.adicCompletionIntegers ℚ) ^ (5 - 1) := by
  intro h
  have hz := (natCast_mem_completion_maximalIdeal_pow_iff atFive
    (p := 5) (n := 5 - 1)).mp h
  exact five_not_mem_atFive_pow_four hz

theorem eleven_mem_completion_maximalIdeal :
    (11 : atEleven.adicCompletionIntegers ℚ) ∈
      maximalIdeal (atEleven.adicCompletionIntegers ℚ) := by
  have h : (11 : ℤ) ∈ atEleven.asIdeal ^ 1 := by
    rw [pow_one]
    exact eleven_mem_atEleven
  simpa [pow_one] using
    (natCast_mem_completion_maximalIdeal_pow_iff atEleven (p := 11) (n := 1)).mpr h

theorem eleven_not_mem_completion_maximalIdeal_pow_ten :
    (11 : atEleven.adicCompletionIntegers ℚ) ∉
      maximalIdeal (atEleven.adicCompletionIntegers ℚ) ^ (11 - 1) := by
  intro h
  have hz := (natCast_mem_completion_maximalIdeal_pow_iff atEleven
    (p := 11) (n := 11 - 1)).mp h
  exact eleven_not_mem_atEleven_pow_ten hz

theorem torsion_eq_zero_of_mem_formalKernel_atFive
    {W : Affine (atFive.adicCompletion ℚ)}
    {W₀ : WeierstrassCurve (atFive.adicCompletionIntegers ℚ)}
    (hW : W₀.map
      (algebraMap (atFive.adicCompletionIntegers ℚ) (atFive.adicCompletion ℚ)) = W)
    [W.IsElliptic] [DecidableEq (atFive.adicCompletion ℚ)]
    {P : W.Point} (hP : P ∈ filtration hW 0) (hord : IsOfFinAddOrder P) :
    P = 0 := by
  exact eq_zero_of_isOfFinAddOrder_of_mem_filtration (by norm_num)
    five_mem_completion_maximalIdeal five_not_mem_completion_maximalIdeal_pow_four hP hord

theorem torsion_eq_zero_of_mem_formalKernel_atEleven
    {W : Affine (atEleven.adicCompletion ℚ)}
    {W₀ : WeierstrassCurve (atEleven.adicCompletionIntegers ℚ)}
    (hW : W₀.map
      (algebraMap (atEleven.adicCompletionIntegers ℚ) (atEleven.adicCompletion ℚ)) = W)
    [W.IsElliptic] [DecidableEq (atEleven.adicCompletion ℚ)]
    {P : W.Point} (hP : P ∈ filtration hW 0) (hord : IsOfFinAddOrder P) :
    P = 0 := by
  exact eq_zero_of_isOfFinAddOrder_of_mem_filtration (by norm_num)
    eleven_mem_completion_maximalIdeal eleven_not_mem_completion_maximalIdeal_pow_ten hP hord

theorem torsion_eq_of_sub_mem_formalKernel_atFive
    {W : Affine (atFive.adicCompletion ℚ)}
    {W₀ : WeierstrassCurve (atFive.adicCompletionIntegers ℚ)}
    (hW : W₀.map
      (algebraMap (atFive.adicCompletionIntegers ℚ) (atFive.adicCompletion ℚ)) = W)
    [W.IsElliptic] [DecidableEq (atFive.adicCompletion ℚ)]
    {P Q : W.Point} (hP : IsOfFinAddOrder P) (hQ : IsOfFinAddOrder Q)
    (hPQ : P - Q ∈ filtration hW 0) : P = Q := by
  apply sub_eq_zero.mp
  exact torsion_eq_zero_of_mem_formalKernel_atFive hW hPQ
    (sub_eq_add_neg P Q ▸ hP.add hQ.neg)

theorem torsion_eq_of_sub_mem_formalKernel_atEleven
    {W : Affine (atEleven.adicCompletion ℚ)}
    {W₀ : WeierstrassCurve (atEleven.adicCompletionIntegers ℚ)}
    (hW : W₀.map
      (algebraMap (atEleven.adicCompletionIntegers ℚ) (atEleven.adicCompletion ℚ)) = W)
    [W.IsElliptic] [DecidableEq (atEleven.adicCompletion ℚ)]
    {P Q : W.Point} (hP : IsOfFinAddOrder P) (hQ : IsOfFinAddOrder Q)
    (hPQ : P - Q ∈ filtration hW 0) : P = Q := by
  apply sub_eq_zero.mp
  exact torsion_eq_zero_of_mem_formalKernel_atEleven hW hPQ
    (sub_eq_add_neg P Q ▸ hP.add hQ.neg)

end MazurTorsion.IntegerPrimeSpecialization
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.X34 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderTwentyOneReduction === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

theorem hauptmodulPair_of_cleared
    {t₃ t₇ Δ C : ℚ} (hΔ : Δ ≠ 0)
    (h3 : (t₃ + 27) * (t₃ + 3) ^ 3 * Δ = C ^ 3 * t₃)
    (h7 : (t₇ ^ 2 + 13 * t₇ + 49) *
        (t₇ ^ 2 + 245 * t₇ + 2401) ^ 3 * Δ = C ^ 3 * t₇ ^ 7) :
    MazurTorsion.XZeroTwentyOne.HauptmodulPair t₃ t₇ := by
  unfold MazurTorsion.XZeroTwentyOne.HauptmodulPair
  apply mul_left_cancel₀ hΔ
  linear_combination t₇ ^ 7 * h3 - t₃ * h7

theorem orderTwentyOne_tate_package
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) (h21 : addOrderOf P = 21) :
    ∃ (d u : ℚ) (_ : d ≠ 0) (_ : d ≠ 1) (_ : u ≠ 0)
      (h00 : (tateNormalCurve (d ^ 3 - d ^ 2)
        (d ^ 2 - d)).toAffine.Nonsingular 0 0)
      (e : E.toAffine.Point ≃+
        (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).toAffine.Point),
      e ((3 : ℕ) • P) = WeierstrassCurve.Affine.Point.some 0 0 h00 ∧
        u ^ 12 * E.Δ =
          (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ ∧
        u ^ 4 * E.c₄ =
          (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ := by
  have h210 : (21 : ℕ) • P = 0 := by
    rw [← h21]
    exact addOrderOf_nsmul_eq_zero P
  have hnot : ∀ n : ℕ, ¬ (21 ∣ n) → (n : ℕ) • P ≠ 0 := by
    intro n hn hzero
    exact hn (h21 ▸ addOrderOf_dvd_of_nsmul_eq_zero hzero)
  have hQ0 : (3 : ℕ) • P ≠ 0 := hnot 3 (by norm_num)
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
  have horigin0 :
      (WeierstrassCurve.Affine.Point.some 0 0 h00 :
        (tateNormalCurve b c).toAffine.Point) ≠ 0 := by
    rw [← heQ]
    intro h
    exact hQ0 (by simpa using e.injective (by simpa using h))
  have h7smul :
      (7 : ℕ) • (WeierstrassCurve.Affine.Point.some 0 0 h00 :
        (tateNormalCurve b c).toAffine.Point) = 0 := by
    rw [← heQ, ← map_nsmul]
    have : (7 : ℕ) • ((3 : ℕ) • P) = (21 : ℕ) • P := by
      rw [← mul_nsmul]
    rw [this, h210, map_zero]
  obtain ⟨hc, hrel⟩ :=
    orderSeven_tate_relation b c hb h00 horigin0 h7smul
  obtain ⟨d, hd0, hd1, hbeq, hceq⟩ :=
    orderSeven_parametrization b c hb hc hrel
  subst hbeq
  subst hceq
  exact ⟨d, u, hd0, hd1, hu, h00, e, heQ, hdisc, hc₄⟩

theorem exists_hauptmodulPair_of_order_twentyOne
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) (h21 : addOrderOf P = 21) :
    ∃ t₃ t₇ : ℚ, t₃ ≠ 0 ∧ t₇ ≠ 0 ∧
      MazurTorsion.XZeroTwentyOne.HauptmodulPair t₃ t₇ ∧
      (t₃ + 27) * (t₃ + 3) ^ 3 * E.Δ = E.c₄ ^ 3 * t₃ ∧
      (t₇ ^ 2 + 13 * t₇ + 49) *
        (t₇ ^ 2 + 245 * t₇ + 2401) ^ 3 * E.Δ = E.c₄ ^ 3 * t₇ ^ 7 := by
  have hΔE : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero

  obtain ⟨d, u, hd0, hd1, hu, h00₇, e₇, -, hdisc₇, hc₄₇⟩ :=
    orderTwentyOne_tate_package E P h21
  have hΔfam :
      (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ =
        d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1) :=
    orderSeven_Δ d
  have hK : d ^ 3 - 8 * d ^ 2 + 5 * d + 1 ≠ 0 := by
    intro hzero
    apply hΔE
    have h12 : u ^ 12 * E.Δ = 0 := by
      rw [hdisc₇, hΔfam, hzero, mul_zero]
    rcases mul_eq_zero.mp h12 with h | h
    · exact absurd h (pow_ne_zero 12 hu)
    · exact h
  set t₇ : ℚ :=
    49 * d * (d - 1) / (d ^ 3 - 8 * d ^ 2 + 5 * d + 1) with ht₇def
  have ht₇0 : t₇ ≠ 0 := by
    rw [ht₇def]
    apply div_ne_zero _ hK
    exact mul_ne_zero (mul_ne_zero (by norm_num) hd0)
      (sub_ne_zero.mpr hd1)
  have h7fam := orderSeven_hauptmodul_identity d hd0 hd1 hK
  have h7 : (t₇ ^ 2 + 13 * t₇ + 49) *
      (t₇ ^ 2 + 245 * t₇ + 2401) ^ 3 * E.Δ = E.c₄ ^ 3 * t₇ ^ 7 := by
    apply mul_left_cancel₀ (pow_ne_zero 12 hu)
    calc
      u ^ 12 * ((t₇ ^ 2 + 13 * t₇ + 49) *
          (t₇ ^ 2 + 245 * t₇ + 2401) ^ 3 * E.Δ) =
          (t₇ ^ 2 + 13 * t₇ + 49) *
            (t₇ ^ 2 + 245 * t₇ + 2401) ^ 3 * (u ^ 12 * E.Δ) := by
        ring
      _ = (t₇ ^ 2 + 13 * t₇ + 49) *
            (t₇ ^ 2 + 245 * t₇ + 2401) ^ 3 *
            (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ := by
        rw [hdisc₇]
      _ = (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ ^ 3 *
            t₇ ^ 7 := by
        rw [ht₇def]
        exact h7fam
      _ = (u ^ 4 * E.c₄) ^ 3 * t₇ ^ 7 := by rw [hc₄₇]
      _ = u ^ 12 * (E.c₄ ^ 3 * t₇ ^ 7) := by ring

  have h70 : (7 : ℕ) • P ≠ 0 := by
    intro hzero
    have := addOrderOf_dvd_of_nsmul_eq_zero hzero
    rw [h21] at this
    omega
  have h73 : (7 : ℕ) • P + (7 : ℕ) • P + (7 : ℕ) • P = 0 := by
    rw [show (7 : ℕ) • P + (7 : ℕ) • P + (7 : ℕ) • P =
      (21 : ℕ) • P by abel, ← h21]
    exact addOrderOf_nsmul_eq_zero P
  obtain ⟨a₁, a₃, ha₃, h00₃, e₃, -, hΔ₃, hc₄₃, -⟩ :=
    exists_threeNormalCurve E ((7 : ℕ) • P) h70 h73
  set t₃ : ℚ := (a₁ ^ 3 - 27 * a₃) / a₃ with ht₃def
  have hΔ₃fam : (threeNormalCurve a₁ a₃).Δ =
      a₃ ^ 3 * (a₁ ^ 3 - 27 * a₃) := threeNormalCurve_Δ a₁ a₃
  have hnum : a₁ ^ 3 - 27 * a₃ ≠ 0 := by
    intro hzero
    apply hΔE
    rw [hΔ₃, hΔ₃fam, hzero, mul_zero]
  have ht₃0 : t₃ ≠ 0 := by
    rw [ht₃def]
    exact div_ne_zero hnum ha₃
  have h3fam := threeNormal_hauptmodul_identity a₁ a₃ ha₃
  have h3 : (t₃ + 27) * (t₃ + 3) ^ 3 * E.Δ = E.c₄ ^ 3 * t₃ := by
    rw [hΔ₃, hc₄₃, ht₃def]
    exact h3fam
  exact ⟨t₃, t₇, ht₃0, ht₇0,
    hauptmodulPair_of_cleared hΔE h3 h7, h3, h7⟩

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderTwentyOneReduction === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D36 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/Kubert/OrderNineReduction.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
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

theorem exists_tateOrderNine_certificate
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) (hQ : addOrderOf Q = 9) :
    ∃ b c u : ℚ,
      u ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ b ≠ c ∧
      orderNinePolynomial b c = 0 ∧
      u ^ 12 * E.Δ = (tateNormalCurve b c).Δ := by
  haveI : (E⁄ℚ).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ ℚ)).IsElliptic
  have hQ2 : Q + Q ≠ 0 := by
    intro h
    have hdvd : addOrderOf Q ∣ 2 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
        rw [two_nsmul]
        exact h)
    rw [hQ] at hdvd
    norm_num at hdvd
  have hQ3 : Q + Q + Q ≠ 0 := by
    intro h
    have hdvd : addOrderOf Q ∣ 3 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
        rw [show (3 : ℕ) • Q = Q + Q + Q by abel]
        exact h)
    rw [hQ] at hdvd
    norm_num at hdvd
  obtain ⟨b, c, u, hu, hb, h00, e, heQ, hdisc, -, -⟩ :=
    exists_tateNormalCurve_scaled (E⁄ℚ) Q hQ2 hQ3
  have hmarked :
      addOrderOf
        (WeierstrassCurve.Affine.Point.some 0 0 h00 :
          (tateNormalCurve b c).toAffine.Point) = 9 := by
    rw [← heQ, AddEquiv.addOrderOf_eq]
    exact hQ
  have hc :=
    c_ne_zero_of_marked_order_nine b c hb h00 hmarked
  have hbc :=
    parameters_ne_of_marked_order_nine b c hb h00 hmarked
  have hpoly :=
    orderNinePolynomial_eq_zero_of_marked_order
      b c hb h00 hmarked
  refine ⟨b, c, u, hu, hb, hc, hbc, hpoly, ?_⟩
  have hbase : (E⁄ℚ).Δ = E.Δ := by
    simp [WeierstrassCurve.baseChange]
  rwa [← hbase]

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D36 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderTwentyOneExceptionalJ === -/
section
namespace MazurTorsion.Kubert

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def sevenC₄Form (m n : ℤ) : ℤ :=
  (m ^ 2 - m * n + n ^ 2) *
    (m ^ 6 - 11 * m ^ 5 * n + 30 * m ^ 4 * n ^ 2 - 15 * m ^ 3 * n ^ 3 -
      10 * m ^ 2 * n ^ 4 + 5 * m * n ^ 5 + n ^ 6)

private def sevenΔForm (m n : ℤ) : ℤ :=
  m ^ 7 * (m - n) ^ 7 *
    (m ^ 3 - 8 * m ^ 2 * n + 5 * m * n ^ 2 + n ^ 3) * n ^ 7

private lemma sevenC₄Form_cube_unit_mod_five :
    ∀ m n q : ZMod 5, q ≠ 0 → (m ≠ 0 ∨ n ≠ 0) →
      q * ((m ^ 2 - m * n + n ^ 2) *
        (m ^ 6 - 11 * m ^ 5 * n + 30 * m ^ 4 * n ^ 2 -
          15 * m ^ 3 * n ^ 3 - 10 * m ^ 2 * n ^ 4 +
          5 * m * n ^ 5 + n ^ 6)) ^ 3 ≠ 0 := by
  decide

private lemma c₄_homogenize (m n : ℤ) (hn : (n : ℚ) ≠ 0) :
    (tateNormalCurve (((m : ℚ) / n) ^ 3 - ((m : ℚ) / n) ^ 2)
        (((m : ℚ) / n) ^ 2 - ((m : ℚ) / n))).c₄ * (n : ℚ) ^ 8 =
      ((sevenC₄Form m n : ℤ) : ℚ) := by
  rw [orderSeven_c₄]
  unfold sevenC₄Form
  push_cast
  field_simp

private lemma Δ_homogenize (m n : ℤ) (hn : (n : ℚ) ≠ 0) :
    (tateNormalCurve (((m : ℚ) / n) ^ 3 - ((m : ℚ) / n) ^ 2)
        (((m : ℚ) / n) ^ 2 - ((m : ℚ) / n))).Δ * (n : ℚ) ^ 24 =
      ((sevenΔForm m n : ℤ) : ℚ) := by
  rw [orderSeven_Δ]
  unfold sevenΔForm
  push_cast
  field_simp

private lemma no_exceptional_j_of_five_dvd
    (p q : ℤ) (hp : (5 : ℤ) ∣ p) (hq : ¬ (5 : ℤ) ∣ q) (d : ℚ)
    (h : (q : ℚ) *
        (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ ^ 3 =
      (p : ℚ) *
        (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ) :
    False := by
  set m : ℤ := d.num with hm
  set n : ℤ := (d.den : ℤ) with hn
  have hn0 : (n : ℚ) ≠ 0 := by
    rw [hn]
    exact_mod_cast d.den_ne_zero
  have hd : d = (m : ℚ) / n := d.num_div_den.symm
  have hmn : IsCoprime m n := by
    simpa [hm, hn] using Rat.isCoprime_num_den d
  rw [hd] at h

  have hcleared :
      q * sevenC₄Form m n ^ 3 = p * sevenΔForm m n := by
    have hC := c₄_homogenize m n hn0
    have hD := Δ_homogenize m n hn0
    have h24 :
        (q : ℚ) *
            ((tateNormalCurve (((m : ℚ) / n) ^ 3 - ((m : ℚ) / n) ^ 2)
              (((m : ℚ) / n) ^ 2 - ((m : ℚ) / n))).c₄ * (n : ℚ) ^ 8) ^ 3 =
          (p : ℚ) *
            ((tateNormalCurve (((m : ℚ) / n) ^ 3 - ((m : ℚ) / n) ^ 2)
              (((m : ℚ) / n) ^ 2 - ((m : ℚ) / n))).Δ * (n : ℚ) ^ 24) := by
      calc
        (q : ℚ) * _ =
            ((q : ℚ) *
              (tateNormalCurve (((m : ℚ) / n) ^ 3 - ((m : ℚ) / n) ^ 2)
                (((m : ℚ) / n) ^ 2 - ((m : ℚ) / n))).c₄ ^ 3) *
              (n : ℚ) ^ 24 := by ring
        _ = ((p : ℚ) *
              (tateNormalCurve (((m : ℚ) / n) ^ 3 - ((m : ℚ) / n) ^ 2)
                (((m : ℚ) / n) ^ 2 - ((m : ℚ) / n))).Δ) *
              (n : ℚ) ^ 24 := by rw [h]
        _ = (p : ℚ) * _ := by ring
    rw [hC, hD] at h24
    exact_mod_cast h24

  have hmod := congrArg (fun z : ℤ ↦ (z : ZMod 5)) hcleared
  simp only [Int.cast_mul, Int.cast_pow] at hmod
  have hp5 : ((p : ZMod 5)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd p 5).mpr hp
  have hq5 : ((q : ZMod 5)) ≠ 0 := by
    intro hz
    exact hq ((ZMod.intCast_zmod_eq_zero_iff_dvd q 5).mp hz)

  have hnotboth : ((m : ZMod 5) ≠ 0 ∨ (n : ZMod 5) ≠ 0) := by
    by_contra hcon
    push Not at hcon
    have h5m : (5 : ℤ) ∣ m :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd m 5).mp hcon.1
    have h5n : (5 : ℤ) ∣ n :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd n 5).mp hcon.2
    have : IsUnit (5 : ℤ) := hmn.isUnit_of_dvd' h5m h5n
    norm_num [Int.isUnit_iff] at this
  apply sevenC₄Form_cube_unit_mod_five (m : ZMod 5) (n : ZMod 5)
    (q : ZMod 5) hq5 hnotboth
  have hCcast : ((sevenC₄Form m n : ℤ) : ZMod 5) =
      ((m : ZMod 5) ^ 2 - (m : ZMod 5) * (n : ZMod 5) +
        (n : ZMod 5) ^ 2) *
      ((m : ZMod 5) ^ 6 - 11 * (m : ZMod 5) ^ 5 * (n : ZMod 5) +
        30 * (m : ZMod 5) ^ 4 * (n : ZMod 5) ^ 2 -
        15 * (m : ZMod 5) ^ 3 * (n : ZMod 5) ^ 3 -
        10 * (m : ZMod 5) ^ 2 * (n : ZMod 5) ^ 4 +
        5 * (m : ZMod 5) * (n : ZMod 5) ^ 5 + (n : ZMod 5) ^ 6) := by
    unfold sevenC₄Form
    push_cast
    ring
  rw [← hCcast, hmod, hp5, zero_mul]

theorem no_seven_family_j_first (d : ℚ) :
    (2 : ℚ) * (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ ^ 3 ≠
      (3375 : ℚ) * (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ := by
  intro h
  exact no_exceptional_j_of_five_dvd 3375 2 (by norm_num) (by norm_num) d
    (by exact_mod_cast h)

theorem no_seven_family_j_second (d : ℚ) :
    (8 : ℚ) * (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ ^ 3 ≠
      (-140625 : ℚ) *
        (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ := by
  intro h
  exact no_exceptional_j_of_five_dvd (-140625) 8
    (by norm_num) (by norm_num) d (by exact_mod_cast h)

theorem no_seven_family_j_third (d : ℚ) :
    (128 : ℚ) * (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ ^ 3 ≠
      (-189613868625 : ℚ) *
        (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ := by
  intro h
  exact no_exceptional_j_of_five_dvd (-189613868625) 128
    (by norm_num) (by norm_num) d (by exact_mod_cast h)

theorem no_seven_family_j_fourth (d : ℚ) :
    (2097152 : ℚ) *
        (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ ^ 3 ≠
      (-1159088625 : ℚ) *
        (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ := by
  intro h
  exact no_exceptional_j_of_five_dvd (-1159088625) 2097152
    (by norm_num) (by norm_num) d (by exact_mod_cast h)

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderTwentyOneExceptionalJ === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurThirteenRationalLocus === -/
section
/- Descent for the genus two curve. A putative noncuspidal point gives
   a pair of polynomials with a nonzero residue at 2. The sextic number
   field calculation gives a square at a root of F. In the six dimensional
   algebra the two complementary isotropic subspaces then give a halving
   relation among polynomials, which decreases the index at 2. -/

namespace X13.Cover

open Polynomial NumberField

private theorem no_disk
    {u : ℤ[X]} {v : ℚ[X]} {s : ℕ} (hp : Pair u v) (hd : Disk u v s) : False := by
  have hm : minpoly ℚ (theta : K) = F := z_min
  let _ : IsPrincipalIdealRing (𝓞 K) := principal hm z_fin
  induction s using Nat.strong_induction_on generalizing u v with
  | ind s ih =>
    have hs : IsSquare (aeval z (rat u)) :=
      square_element hm z_fin hp.1 (square_ideal hm hp)
    obtain ⟨q,h,l,a,hq,hh,hl,he,ha,hrel⟩ := halve hp (nonsquare_disk hp hd) hs
    obtain ⟨t,ht,hdt⟩ := disk_descent hp hd hq hh hl he ha hrel
    apply ih t ht _ hdt
    refine ⟨hq, hh, C a*rat u*rat q, ?_, ?_⟩
    · have hu' : (rat u).natDegree ≤ 2 := by rw [rat_deg]; exact hp.1.2
      have hq' : (rat q).natDegree ≤ 2 := by rw [rat_deg]; exact hq.2
      compute_degree!; omega
    · rw [hrel]
      ring

end X13.Cover

theorem Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzThirteenRationalLocus : (by
  classical
  exact ∀ x y : ℚ, y^2 = x^6 + 2*x^5 + x^4 + 2*x^3 + 6*x^2 + 4*x + 1 → x = 0 ∨ x = (-1)) := by
  intro x y h
  by_contra! hn
  obtain ⟨u,v,s,hp,hd⟩ := X13.initial h hn.1 hn.2
  exact X13.Cover.no_disk hp hd
end

/- === END Conjectures.CenterManuscripts.MazurThirteenRationalLocus === -/
