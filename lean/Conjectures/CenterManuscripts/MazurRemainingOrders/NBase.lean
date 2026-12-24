import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D35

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

namespace MazurTorsion.Kubert

theorem orderSeven_tate_relation
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (hP0 : (WeierstrassCurve.Affine.Point.some 0 0 h00 :
      (tateNormalCurve b c).toAffine.Point) ≠ 0)
    (h7 : (7 : ℕ) • (WeierstrassCurve.Affine.Point.some 0 0 h00 :
      (tateNormalCurve b c).toAffine.Point) = 0) :
    c ≠ 0 ∧ b ^ 2 - b * c - c ^ 3 = 0 := by
  set P : (tateNormalCurve b c).toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00 with hPdef
  obtain ⟨h₃, htriple⟩ := three_nsmul_origin_coordinates b c hb h00
  have hc : c ≠ 0 := by
    intro hc0
    subst hc0
    have h3eq : (3 : ℕ) • P = -P := by
      rw [htriple, hPdef, WeierstrassCurve.Affine.Point.neg_some]
      exact WeierstrassCurve.Affine.Point.some_eq_some _ rfl
        (by norm_num [WeierstrassCurve.Affine.negY, tateNormalCurve])
    have h4 : (4 : ℕ) • P = 0 := by
      have h4split : (4 : ℕ) • P = (3 : ℕ) • P + P := by abel
      rw [h4split, h3eq]
      abel
    apply hP0
    calc
      P = (2 : ℕ) • ((4 : ℕ) • P) - (7 : ℕ) • P := by abel
      _ = 0 := by rw [h4, h7]; simp
  refine ⟨hc, ?_⟩
  obtain ⟨h₄, hquad⟩ := four_mul_origin_coordinates b c hb hc h00
  have hfour : (4 : ℕ) • P = WeierstrassCurve.Affine.Point.some
      (b * (b - c) / c ^ 2) (b ^ 2 * (c ^ 2 + c - b) / c ^ 3) h₄ := by
    rw [hPdef, show (4 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel]
    exact hquad
  have hthree : (3 : ℕ) • P = WeierstrassCurve.Affine.Point.some
      c (b - c) h₃ := by
    rw [hPdef]
    exact (three_nsmul_origin_coordinates b c hb h00).choose_spec
  have hsum : (4 : ℕ) • P = -((3 : ℕ) • P) := by
    rw [← add_eq_zero_iff_eq_neg]
    calc
      (4 : ℕ) • P + (3 : ℕ) • P = (7 : ℕ) • P := by abel
      _ = 0 := h7
  rw [hfour, hthree, WeierstrassCurve.Affine.Point.neg_some] at hsum
  have hx :=
    (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hsum |>.1
  have hcleared : b * (b - c) = c ^ 3 := by
    field_simp at hx
    linarith [hx]
  linarith [hcleared]

theorem orderSeven_parametrization
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0)
    (hrel : b ^ 2 - b * c - c ^ 3 = 0) :
    ∃ d : ℚ, d ≠ 0 ∧ d ≠ 1 ∧
      b = d ^ 3 - d ^ 2 ∧ c = d ^ 2 - d := by
  refine ⟨b / c, div_ne_zero hb hc, ?_, ?_, ?_⟩
  · intro h1
    have hbc : b = c := by
      field_simp at h1
      linarith [h1]
    rw [hbc] at hrel
    have : c ^ 2 * c = 0 := by linarith [hrel]
    exact hc (by
      rcases mul_eq_zero.mp this with h | h
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      · exact h)
  · field_simp
    linear_combination -hrel
  · field_simp
    linear_combination -hrel

theorem orderSeven_Δ (d : ℚ) :
    (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ =
      d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, tateNormalCurve]
  ring

theorem orderSeven_c₄ (d : ℚ) :
    (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ =
      (d ^ 2 - d + 1) *
        (d ^ 6 - 11 * d ^ 5 + 30 * d ^ 4 - 15 * d ^ 3 -
          10 * d ^ 2 + 5 * d + 1) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    tateNormalCurve]
  ring

theorem orderSeven_hauptmodul_identity
    (d : ℚ) (hd0 : d ≠ 0) (hd1 : d ≠ 1)
    (hK : d ^ 3 - 8 * d ^ 2 + 5 * d + 1 ≠ 0) :
    ((49 * d * (d - 1) / (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) ^ 2 +
          13 * (49 * d * (d - 1) / (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) + 49) *
        ((49 * d * (d - 1) / (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) ^ 2 +
          245 * (49 * d * (d - 1) / (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) +
          2401) ^ 3 *
        (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ =
      (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ ^ 3 *
        (49 * d * (d - 1) / (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) ^ 7 := by
  rw [orderSeven_Δ, orderSeven_c₄]
  set K : ℚ := d ^ 3 - 8 * d ^ 2 + 5 * d + 1 with hKdef
  field_simp [hK]
  simp only [hKdef]
  ring

end MazurTorsion.Kubert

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
      WeierstrassCurve.Affine.Point.equivVariableChange W C₁
          (WeierstrassCurve.Affine.Point.some 0 0 h00₁) = P := by
    rw [WeierstrassCurve.Affine.Point.equivVariableChange_some]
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
      congrArg (WeierstrassCurve.Affine.Point.equivVariableChange W C₁)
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
    (WeierstrassCurve.Affine.Point.equivVariableChange W C₁).symm.trans
      ((WeierstrassCurve.Affine.Point.equivVariableChange (C₁ • W) C₂).symm.trans
        (WeierstrassCurve.Affine.Point.equivOfEq hcurve))
  have heP : e P = WeierstrassCurve.Affine.Point.some 0 0 h00 := by
    have hfirst :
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
