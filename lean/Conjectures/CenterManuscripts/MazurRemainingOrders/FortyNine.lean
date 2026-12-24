import Mathlib
import Conjectures.CenterManuscripts.MazurRemainingOrders.NDouble
import Conjectures.CenterManuscripts.MazurRemainingOrders.NTransfer
import Conjectures.CenterManuscripts.MazurRemainingOrders.NParity

/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. The diagonal exclusion uses
   the elementary parity of primitive integral homogeneous coordinates.
-/

/- MazurTorsion/NumberTheory/XZeroFortyNineTransfer.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open MazurTorsion
open MazurTorsion.XZeroFortyNine

theorem Conjectures.CenterManuscripts.MazurRemainingOrders.FortyNine : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, addOrderOf P = 49 → ∃ x y : ℚ, y^2 = x*(x^2+21*x+112) ∧ x ≠ 0) := by
  intro E _ P h49
  have hnot : ∀ n : ℕ, ¬ (49 ∣ n) → (n : ℕ) • P ≠ 0 := by
    intro n hn hzero
    exact hn (h49 ▸ addOrderOf_dvd_of_nsmul_eq_zero hzero)
  let R : E.toAffine.Point := (7 : ℕ) • P
  have hRorder : addOrderOf R = 7 := by
    dsimp only [R]
    rw [addOrderOf_nsmul' P (by norm_num), h49]
    norm_num
  have hR0 : R ≠ 0 := by
    dsimp only [R]
    exact hnot 7 (by norm_num)
  have hR2 : R + R ≠ 0 := by
    intro hzero
    apply hnot 14 (by norm_num)
    simpa only [R, ← two_nsmul, ← mul_nsmul] using hzero
  have hR3 : R + R + R ≠ 0 := by
    intro hzero
    apply hnot 21 (by norm_num)
    calc
      (21 : ℕ) • P = (3 : ℕ) • ((7 : ℕ) • P) := by
        rw [← mul_nsmul]
      _ = R + R + R := by
        dsimp only [R]
        abel
      _ = 0 := hzero
  obtain ⟨b, c, u, hu, hb, h00, e, heR, hdisc, -, -⟩ :=
    Kubert.exists_tateNormalCurve_scaled E R hR2 hR3
  have horigin0 :
      (WeierstrassCurve.Affine.Point.some 0 0 h00 :
        (Kubert.tateNormalCurve b c).toAffine.Point) ≠ 0 := by
    rw [← heR]
    exact fun hzero ↦ hR0 (e.injective (by simpa using hzero))
  have hsevenOrigin :
      (7 : ℕ) • (WeierstrassCurve.Affine.Point.some 0 0 h00 :
        (Kubert.tateNormalCurve b c).toAffine.Point) = 0 := by
    rw [← heR, ← map_nsmul]
    exact e.map_eq_zero_iff.mpr
      (hRorder ▸ addOrderOf_nsmul_eq_zero R)
  obtain ⟨hc, hrel⟩ :=
    Kubert.orderSeven_tate_relation b c hb h00 horigin0 hsevenOrigin
  obtain ⟨d, hd0, hd1, hbeq, hceq⟩ :=
    Kubert.orderSeven_parametrization b c hb hc hrel
  subst b
  subst c
  have hfamilyDelta :
      (Kubert.tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ ≠ 0 := by
    rw [← hdisc]
    exact mul_ne_zero (pow_ne_zero 12 hu) E.isUnit_Δ.ne_zero
  letI : (Kubert.orderSevenFamily d).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    simpa only [Kubert.orderSevenFamily, Kubert.orderSevenB,
      Kubert.orderSevenC] using hfamilyDelta
  change E.toAffine.Point ≃+
    (Kubert.orderSevenFamily d).toAffine.Point at e
  have heR' : e R = Kubert.orderSevenOrigin d := by
    exact heR.trans
      (WeierstrassCurve.Affine.Point.some_eq_some _ rfl rfl)
  let Q : (Kubert.orderSevenFamily d).toAffine.Point := e P
  have hQorder : addOrderOf Q = 49 := by
    dsimp only [Q]
    rw [AddEquiv.addOrderOf_eq]
    exact h49
  have hsevenQ : (7 : ℕ) • Q = Kubert.orderSevenOrigin d := by
    dsimp only [Q]
    rw [← map_nsmul]
    simpa only [R] using heR'
  have hkernel :
      Kubert.orderSevenPointMap d ((7 : ℕ) • Q) = 0 := by
    rw [hsevenQ]
    exact Kubert.orderSevenPointMap_origin d
  cases hQeq : Q with
  | zero =>
      rw [hQeq] at hQorder
      have hfalse : (1 : ℕ) = 49 := by
        rw [← hQorder]
        exact (addOrderOf_zero
          (G := (Kubert.orderSevenFamily d).toAffine.Point)).symm
      norm_num at hfalse
  | some x y hP =>
      rw [hQeq] at hQorder hkernel
      have hB :=
        (Kubert.orderSevenResidualHauptmodul_spec_of_order_fortyNine_of_kernel
          hP hQorder hkernel).1
      have hG := Kubert.orderSevenG7F_residual_eq_zero_of_order_fortyNine_of_kernel
        hP hQorder hkernel (Kubert.fricke_ne_residual d x y hd0 hd1)
      exact extract (Kubert.orderSevenFrickeParameter_ne_zero d) hB hG
