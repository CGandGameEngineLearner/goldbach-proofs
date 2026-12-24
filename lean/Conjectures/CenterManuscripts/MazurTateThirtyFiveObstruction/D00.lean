import Mathlib

/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/Foundations/NaiveHeightDescent.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

namespace WeierstrassCurve.Affine

open Height
variable {F : Type*} [Field F] [AdmissibleAbsValues F] (W : WeierstrassCurve F)
    [W.toAffine.IsElliptic]

instance [Northcott (logHeight₁ (K := F))] :
    Northcott (Point.naiveHeight (F := F) (W := W)) := by
  eta_expand
  simp only [Point.naiveHeight_eq_logHeight₁]
  rw [← Function.comp_def]
  letI : Filter.TendstoCofinite (fun P : W.toAffine.Point ↦ P.xRep 0) :=
    (Filter.tendstoCofinite_iff_finite_preimage_singleton _).2 fun x ↦ by
      simpa only [Set.preimage, Set.mem_singleton_iff] using
        (finite_preimage_xRep0 (W := W) x)
  exact Northcott.comp_of_finite_fibers
    (h := fun P : W.toAffine.Point ↦ P.xRep 0)
    (h' := logHeight₁)

variable [Northcott (logHeight₁ (K := F))]
variable [DecidableEq F]

theorem fg_point_of_finiteIndex_three
    (hindex :
      (nsmulAddMonoidHom (α := W.toAffine.Point) 3).range.FiniteIndex) :
    AddGroup.FG W.toAffine.Point := by
  let h : W.toAffine.Point → ℝ := Point.naiveHeight
  have hnonneg (P : W.toAffine.Point) : 0 ≤ h P := by
    change 0 ≤ P.naiveHeight
    rw [Point.naiveHeight_eq_logHeight P]
    positivity
  obtain ⟨C, hC⟩ := approx_parallelogram_law W
  have htranslate (G P : W.toAffine.Point) :
      h P ≤ 2 * h (G + P) + (2 * h (-G) + C) := by
    have hpar := hC (G + P) (-G)
    have hrest : 0 ≤ h ((G + P) - (-G)) := hnonneg _
    have hsum : (G + P) + (-G) = P := by abel
    rw [hsum] at hpar
    grind
  have hgrowth (P : W.toAffine.Point) :
      9 * h P - (2 * h 0 + 3 * C) ≤ h ((3 : ℕ) • P) := by
    have htwoPar := hC P P
    have htwo :
        4 * h P - (h 0 + C) ≤ h ((2 : ℕ) • P) := by
      have hsum : P + P = (2 : ℕ) • P := by abel
      have hdiff : P - P = 0 := sub_self P
      rw [hsum, hdiff] at htwoPar
      grind
    have hthreePar := hC ((2 : ℕ) • P) P
    have hsum : (2 : ℕ) • P + P = (3 : ℕ) • P := by abel
    have hdiff : (2 : ℕ) • P - P = P := by abel
    rw [hsum, hdiff] at hthreePar
    grind
  letI : Northcott h := by
    dsimp only [h]
    infer_instance
  exact
    AddCommGroup.fg_of_descent
      (n := 3) (h := h) (a := 2) (b := 9)
      (c₀ := 2 * h 0 + 3 * C)
      (c := fun G ↦ 2 * h (-G) + C)
      (by norm_num) (by norm_num) hindex
      htranslate hgrowth

end WeierstrassCurve.Affine
