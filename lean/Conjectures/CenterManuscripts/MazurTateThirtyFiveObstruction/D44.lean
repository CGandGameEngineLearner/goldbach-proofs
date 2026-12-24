import Mathlib
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.D43

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/OrderThirtyFiveTargetCubic.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open WeierstrassCurve
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.OrderThirtyFive

open WeierstrassCurve.Affine

def targetCubicFibre (X t : ℚ) : ℚ :=
  t ^ 3 - X * t ^ 2 + 28 * t + 49

def targetCubicDiscriminant (a b c d : ℚ) : ℚ :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d -
    27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

theorem targetCubicFibre_discriminant (X : ℚ) :
    targetCubicDiscriminant 1 (-X) 28 49 =
      49 * (4 * X ^ 3 + 16 * X ^ 2 - 504 * X - 3115) := by
  simp only [targetCubicDiscriminant]
  ring

theorem veluThreeCandidateTarget_completedEquation
    {X Y : ℚ}
    (hP : veluThreeCandidateTarget.toAffine.Nonsingular X Y) :
    (2 * Y + 4 * X + 7) ^ 2 =
      4 * X ^ 3 + 16 * X ^ 2 - 504 * X - 3115 := by
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  norm_num [veluThreeCandidateTarget] at hcurve
  linear_combination 4 * hcurve

theorem targetCubicFibre_discriminant_eq_square
    {X Y : ℚ}
    (hP : veluThreeCandidateTarget.toAffine.Nonsingular X Y) :
    targetCubicDiscriminant 1 (-X) 28 49 =
      (7 * (2 * Y + 4 * X + 7)) ^ 2 := by
  rw [targetCubicFibre_discriminant,
    ← veluThreeCandidateTarget_completedEquation hP]
  ring

theorem veluThreeCandidateTarget_completedOrdinate_ne_zero
    {X Y : ℚ}
    (hP : veluThreeCandidateTarget.toAffine.Nonsingular X Y) :
    2 * Y + 4 * X + 7 ≠ 0 := by
  intro hcompleted
  let P : veluThreeCandidateTarget.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some X Y hP
  have hself : P = -P := by
    dsimp only [P]
    rw [WeierstrassCurve.Affine.Point.neg_some]
    apply WeierstrassCurve.Affine.Point.some_eq_some
      veluThreeCandidateTarget
    · rfl
    · norm_num [WeierstrassCurve.Affine.negY,
        veluThreeCandidateTarget]
      linarith
  have htwo : (2 : ℕ) • P = 0 := by
    rw [two_nsmul]
    exact (add_eq_zero_iff_eq_neg).2 hself
  have hfinite : IsOfFinAddOrder P :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨2, by norm_num, htwo⟩
  have hzero := veluThreeCandidateTarget_torsion_eq_zero P hfinite
  exact WeierstrassCurve.Affine.Point.some_ne_zero hP hzero

theorem targetCubicFibre_discriminant_ne_zero
    {X Y : ℚ}
    (hP : veluThreeCandidateTarget.toAffine.Nonsingular X Y) :
    targetCubicDiscriminant 1 (-X) 28 49 ≠ 0 := by
  rw [targetCubicFibre_discriminant_eq_square hP]
  exact pow_ne_zero 2 (mul_ne_zero (by norm_num)
    (veluThreeCandidateTarget_completedOrdinate_ne_zero hP))

theorem targetCubicFibre_root_ne_zero
    {X t : ℚ} (hroot : targetCubicFibre X t = 0) : t ≠ 0 := by
  intro ht
  subst t
  norm_num [targetCubicFibre] at hroot

theorem veluThreeCandidateX_eq_of_targetCubicFibre_root
    {X t : ℚ} (hroot : targetCubicFibre X t = 0) :
    veluThreeCandidateX t = X := by
  have ht := targetCubicFibre_root_ne_zero hroot
  simp only [targetCubicFibre, veluThreeCandidateX] at hroot ⊢
  field_simp [ht]
  linear_combination hroot

theorem targetCubicFibre_derivative_at_root
    {X t : ℚ} (hroot : targetCubicFibre X t = 0) :
    3 * t ^ 2 - 2 * X * t + 28 =
      (t ^ 3 - 28 * t - 98) / t := by
  have ht := targetCubicFibre_root_ne_zero hroot
  simp only [targetCubicFibre] at hroot
  field_simp [ht]
  linear_combination 2 * hroot

theorem targetCompletedPolynomial_candidateX
    {t : ℚ} (ht : t ≠ 0) :
    4 * veluThreeCandidateX t ^ 3 +
          16 * veluThreeCandidateX t ^ 2 -
          504 * veluThreeCandidateX t - 3115 =
      (4 * t ^ 3 + 16 * t ^ 2 + 56 * t + 49) *
        ((t ^ 3 - 28 * t - 98) / t ^ 3) ^ 2 := by
  simp only [veluThreeCandidateX]
  field_simp [ht]
  ring

theorem targetCubicFibre_multiplier_ne_zero
    {X Y t : ℚ}
    (hP : veluThreeCandidateTarget.toAffine.Nonsingular X Y)
    (hroot : targetCubicFibre X t = 0) :
    t ^ 3 - 28 * t - 98 ≠ 0 := by
  intro hmult
  have ht := targetCubicFibre_root_ne_zero hroot
  have hX := veluThreeCandidateX_eq_of_targetCubicFibre_root hroot
  have htarget := veluThreeCandidateTarget_completedEquation hP
  have htransform := targetCompletedPolynomial_candidateX ht
  rw [hX] at htransform
  rw [← htarget] at htransform
  have hzero : (2 * Y + 4 * X + 7) ^ 2 = 0 := by
    rw [htransform, hmult]
    norm_num
  exact veluThreeCandidateTarget_completedOrdinate_ne_zero hP
    (sq_eq_zero_iff.mp hzero)

def targetCubicPreimageY (Y t : ℚ) : ℚ :=
  (Y * t ^ 3 + 112 * t ^ 2 + 392 * t + 343) /
    (t ^ 3 - 28 * t - 98)

theorem veluThreeCandidateY_targetCubicPreimageY
    {X Y t : ℚ}
    (hP : veluThreeCandidateTarget.toAffine.Nonsingular X Y)
    (hroot : targetCubicFibre X t = 0) :
    veluThreeCandidateY t (targetCubicPreimageY Y t) = Y := by
  have ht := targetCubicFibre_root_ne_zero hroot
  have hmult := targetCubicFibre_multiplier_ne_zero hP hroot
  simp only [veluThreeCandidateY]
  rw [div_eq_iff (pow_ne_zero 3 ht)]
  rw [show
      t ^ 3 * targetCubicPreimageY Y t -
            28 * t * targetCubicPreimageY Y t -
            98 * targetCubicPreimageY Y t =
        (t ^ 3 - 28 * t - 98) * targetCubicPreimageY Y t by
      ring]
  simp only [targetCubicPreimageY]
  rw [mul_div_cancel₀ _ hmult]
  ring

theorem veluThreeCandidate_equation_residual
    {t y : ℚ} (ht : t ≠ 0) :
    veluThreeCandidateY t y ^ 2 +
          4 * veluThreeCandidateX t * veluThreeCandidateY t y +
          7 * veluThreeCandidateY t y -
          (veluThreeCandidateX t ^ 3 -
            140 * veluThreeCandidateX t - 791) =
      ((t ^ 3 - 28 * t - 98) / t ^ 3) ^ 2 *
        (y ^ 2 + 4 * t * y + 7 * y - t ^ 3) := by
  simp only [veluThreeCandidateX, veluThreeCandidateY]
  field_simp [ht]
  ring

theorem targetCubicPreimage_nonsingular
    {X Y t : ℚ}
    (hP : veluThreeCandidateTarget.toAffine.Nonsingular X Y)
    (hroot : targetCubicFibre X t = 0) :
    threeTorsionCurve.toAffine.Nonsingular t
      (targetCubicPreimageY Y t) := by
  apply threeTorsionCurve.toAffine.equation_iff_nonsingular.mp
  rw [WeierstrassCurve.Affine.equation_iff]
  norm_num [threeTorsionCurve]
  have ht := targetCubicFibre_root_ne_zero hroot
  have hmult := targetCubicFibre_multiplier_ne_zero hP hroot
  have hX := veluThreeCandidateX_eq_of_targetCubicFibre_root hroot
  have hY := veluThreeCandidateY_targetCubicPreimageY hP hroot
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  norm_num [veluThreeCandidateTarget] at hcurve
  have hresidual := veluThreeCandidate_equation_residual
    (y := targetCubicPreimageY Y t) ht
  rw [hX, hY] at hresidual
  have hfactor :
      ((t ^ 3 - 28 * t - 98) / t ^ 3) ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (div_ne_zero hmult (pow_ne_zero 3 ht))
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ hfactor
  rw [← hresidual]
  linear_combination hcurve

theorem exists_veluThreeCandidate_preimage_of_targetCubicFibre_root
    {X Y t : ℚ}
    (hP : veluThreeCandidateTarget.toAffine.Nonsingular X Y)
    (hroot : targetCubicFibre X t = 0) :
    ∃ Q : threeTorsionCurve.toAffine.Point,
      veluThreeCandidatePointFun Q =
        WeierstrassCurve.Affine.Point.some X Y hP := by
  have ht := targetCubicFibre_root_ne_zero hroot
  let hsource := targetCubicPreimage_nonsingular hP hroot
  refine ⟨WeierstrassCurve.Affine.Point.some t
    (targetCubicPreimageY Y t) hsource, ?_⟩
  simp only [veluThreeCandidatePointFun, ht]
  apply WeierstrassCurve.Affine.Point.some_eq_some
    veluThreeCandidateTarget
  · exact veluThreeCandidateX_eq_of_targetCubicFibre_root hroot
  · exact veluThreeCandidateY_targetCubicPreimageY hP hroot

def TargetCubicFibreRoots : Prop :=
  ∀ {X Y : ℚ},
    veluThreeCandidateTarget.toAffine.Nonsingular X Y →
      ∃ t : ℚ, targetCubicFibre X t = 0

theorem targetThreeCandidateSurjective_of_cubicFibreRoots
    (hroots : TargetCubicFibreRoots) :
    TargetThreeCandidateSurjective := by
  intro P
  cases P with
  | zero =>
      exact ⟨0, veluThreeCandidatePointFun_zero⟩
  | some X Y hP =>
      obtain ⟨t, ht⟩ := hroots hP
      exact exists_veluThreeCandidate_preimage_of_targetCubicFibre_root
        hP ht

theorem exists_targetCubicFibre_root_of_candidate_preimage
    {X Y : ℚ}
    (hP : veluThreeCandidateTarget.toAffine.Nonsingular X Y)
    (hpreimage : ∃ Q : threeTorsionCurve.toAffine.Point,
      veluThreeCandidatePointFun Q =
        WeierstrassCurve.Affine.Point.some X Y hP) :
    ∃ t : ℚ, targetCubicFibre X t = 0 := by
  obtain ⟨Q, hQ⟩ := hpreimage
  cases Q with
  | zero =>
      simp only [veluThreeCandidatePointFun] at hQ
      exact (WeierstrassCurve.Affine.Point.some_ne_zero hP hQ.symm).elim
  | some t y htPoint =>
      by_cases ht : t = 0
      · simp only [veluThreeCandidatePointFun, ht] at hQ
        exact (WeierstrassCurve.Affine.Point.some_ne_zero hP hQ.symm).elim
      · have hX : veluThreeCandidateX t = X := by
          simp only [veluThreeCandidatePointFun, ht] at hQ
          exact (WeierstrassCurve.Affine.Point.some.inj hQ).1
        refine ⟨t, ?_⟩
        simp only [targetCubicFibre, veluThreeCandidateX] at hX ⊢
        field_simp [ht] at hX
        linear_combination hX

theorem targetCubicFibreRoots_iff_targetThreeCandidateSurjective :
    TargetCubicFibreRoots ↔ TargetThreeCandidateSurjective := by
  constructor
  · exact targetThreeCandidateSurjective_of_cubicFibreRoots
  · intro hsurj X Y hP
    exact exists_targetCubicFibre_root_of_candidate_preimage hP
      (hsurj (WeierstrassCurve.Affine.Point.some X Y hP))

def targetThreeDescentU (X : ℚ) : ℚ :=
  36 * X + 192

def targetThreeDescentV (X Y : ℚ) : ℚ :=
  108 * (2 * Y + 4 * X + 7)

theorem targetThreeDescent_equation
    {X Y : ℚ}
    (hP : veluThreeCandidateTarget.toAffine.Nonsingular X Y) :
    targetThreeDescentV X Y ^ 2 =
      targetThreeDescentU X ^ 3 -
        3 * (12 * targetThreeDescentU X + 1500) ^ 2 := by
  simp only [targetThreeDescentV, targetThreeDescentU]
  linear_combination
    11664 * veluThreeCandidateTarget_completedEquation hP

def targetEisensteinUnitCover (X Y Z : ℤ) : ℤ :=
  X ^ 3 - 3 * Y ^ 3 + 3000 * Z ^ 3 + 3 * X ^ 2 * Y -
    9 * X * Y ^ 2 + 24 * X ^ 2 * Z + 72 * Y ^ 2 * Z

theorem targetEisensteinUnitCover_scale (r X Y Z : ℤ) :
    targetEisensteinUnitCover (r * X) (r * Y) (r * Z) =
      r ^ 3 * targetEisensteinUnitCover X Y Z := by
  simp only [targetEisensteinUnitCover]
  ring

private theorem targetEisensteinUnitCover_modSeven_only_zero :
    ∀ X Y Z : ZMod 7,
      X ^ 3 - 3 * Y ^ 3 + 3000 * Z ^ 3 + 3 * X ^ 2 * Y -
          9 * X * Y ^ 2 + 24 * X ^ 2 * Z + 72 * Y ^ 2 * Z = 0 →
        X = 0 ∧ Y = 0 ∧ Z = 0 := by
  decide

theorem seven_dvd_targetEisensteinUnitCover_zero
    {X Y Z : ℤ}
    (hcover : targetEisensteinUnitCover X Y Z = 0) :
    (7 : ℤ) ∣ X ∧ (7 : ℤ) ∣ Y ∧ (7 : ℤ) ∣ Z := by
  have hcast := congrArg (fun n : ℤ ↦ (n : ZMod 7)) hcover
  have hmod :
      (X : ZMod 7) ^ 3 - 3 * (Y : ZMod 7) ^ 3 +
            3000 * (Z : ZMod 7) ^ 3 +
            3 * (X : ZMod 7) ^ 2 * (Y : ZMod 7) -
          9 * (X : ZMod 7) * (Y : ZMod 7) ^ 2 +
        24 * (X : ZMod 7) ^ 2 * (Z : ZMod 7) +
      72 * (Y : ZMod 7) ^ 2 * (Z : ZMod 7) = 0 := by
    simpa [targetEisensteinUnitCover] using hcast
  obtain ⟨hX, hY, hZ⟩ :=
    targetEisensteinUnitCover_modSeven_only_zero
      (X : ZMod 7) (Y : ZMod 7) (Z : ZMod 7) hmod
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd X 7).mp hX,
    (ZMod.intCast_zmod_eq_zero_iff_dvd Y 7).mp hY,
    (ZMod.intCast_zmod_eq_zero_iff_dvd Z 7).mp hZ⟩

theorem targetEisensteinUnitCover_no_nonzero_integer_solution
    (X Y Z : ℤ)
    (hcover : targetEisensteinUnitCover X Y Z = 0) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  classical
  by_contra hnonzero
  let sizes : Set ℕ :=
    {n | ∃ x y z : ℤ,
      targetEisensteinUnitCover x y z = 0 ∧
        ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
        x.natAbs + y.natAbs + z.natAbs = n}
  have hsizes : sizes.Nonempty := by
    refine ⟨X.natAbs + Y.natAbs + Z.natAbs, X, Y, Z,
      hcover, hnonzero, rfl⟩
  let n : ℕ := Nat.find hsizes
  obtain ⟨x, y, z, hxyz, hxyz0, hsize⟩ := Nat.find_spec hsizes
  obtain ⟨⟨x', hx⟩, ⟨y', hy⟩, ⟨z', hz⟩⟩ :=
    seven_dvd_targetEisensteinUnitCover_zero hxyz
  have hscaled : targetEisensteinUnitCover x' y' z' = 0 := by
    have hhom := targetEisensteinUnitCover_scale (7 : ℤ) x' y' z'
    rw [← hx, ← hy, ← hz, hxyz] at hhom
    norm_num at hhom
    exact hhom
  have hscaled0 : ¬(x' = 0 ∧ y' = 0 ∧ z' = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    have hz0 : z = 0 := by simpa using hz
    exact hxyz0 ⟨hx0, hy0, hz0⟩
  have hnew : x'.natAbs + y'.natAbs + z'.natAbs ∈ sizes :=
    ⟨x', y', z', hscaled, hscaled0, rfl⟩
  have hpositive : 0 < x'.natAbs + y'.natAbs + z'.natAbs := by
    omega
  have hfactor :
      x.natAbs + y.natAbs + z.natAbs =
        7 * (x'.natAbs + y'.natAbs + z'.natAbs) := by
    rw [hx, hy, hz]
    simp only [Int.natAbs_mul]
    norm_num
    omega
  have hless : x'.natAbs + y'.natAbs + z'.natAbs < n := by
    change x'.natAbs + y'.natAbs + z'.natAbs < Nat.find hsizes
    rw [← hsize, hfactor]
    omega
  exact (Nat.not_lt_of_ge (Nat.find_min' hsizes hnew)) hless

def targetEisensteinConjugateUnitCover (X Y Z : ℤ) : ℤ :=
  -X ^ 3 - 3 * Y ^ 3 + 3000 * Z ^ 3 + 3 * X ^ 2 * Y +
    9 * X * Y ^ 2 + 24 * X ^ 2 * Z + 72 * Y ^ 2 * Z

theorem targetEisensteinConjugateUnitCover_eq
    (X Y Z : ℤ) :
    targetEisensteinConjugateUnitCover X Y Z =
      -targetEisensteinUnitCover X (-Y) (-Z) := by
  simp only [targetEisensteinConjugateUnitCover,
    targetEisensteinUnitCover]
  ring

theorem targetEisensteinConjugateUnitCover_no_nonzero_integer_solution
    (X Y Z : ℤ)
    (hcover : targetEisensteinConjugateUnitCover X Y Z = 0) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  have hunit : targetEisensteinUnitCover X (-Y) (-Z) = 0 := by
    rw [targetEisensteinConjugateUnitCover_eq] at hcover
    linarith
  obtain ⟨hX, hY, hZ⟩ :=
    targetEisensteinUnitCover_no_nonzero_integer_solution
      X (-Y) (-Z) hunit
  exact ⟨hX, neg_eq_zero.mp hY, neg_eq_zero.mp hZ⟩

def TargetEisensteinDescentReduction : Prop :=
  ∀ {X Y : ℚ},
    veluThreeCandidateTarget.toAffine.Nonsingular X Y →
      (∃ t : ℚ, targetCubicFibre X t = 0) ∨
      (∃ A B C : ℤ,
        targetEisensteinUnitCover A B C = 0 ∧
          ¬(A = 0 ∧ B = 0 ∧ C = 0)) ∨
      ∃ A B C : ℤ,
        targetEisensteinConjugateUnitCover A B C = 0 ∧
          ¬(A = 0 ∧ B = 0 ∧ C = 0)

theorem targetCubicFibreRoots_of_eisensteinDescentReduction
    (hdescent : TargetEisensteinDescentReduction) :
    TargetCubicFibreRoots := by
  intro X Y hP
  rcases hdescent hP with hroot | hunit | hconjugate
  · exact hroot
  · obtain ⟨A, B, C, hcover, hnonzero⟩ := hunit
    exact (hnonzero
      (targetEisensteinUnitCover_no_nonzero_integer_solution
        A B C hcover)).elim
  · obtain ⟨A, B, C, hcover, hnonzero⟩ := hconjugate
    exact (hnonzero
      (targetEisensteinConjugateUnitCover_no_nonzero_integer_solution
        A B C hcover)).elim

theorem optimalQuotientModel_rank_zero_of_eisensteinDescentReduction
    (hdescent : TargetEisensteinDescentReduction) :
    Module.finrank ℤ optimalQuotientModel.toAffine.Point = 0 :=
  optimalQuotientModel_rank_zero_of_targetCandidateSurjective
    (targetThreeCandidateSurjective_of_cubicFibreRoots
      (targetCubicFibreRoots_of_eisensteinDescentReduction hdescent))

theorem optimalQuotientModel_rank_zero_of_targetCubicFibreRoots
    (hroots : TargetCubicFibreRoots) :
    Module.finrank ℤ optimalQuotientModel.toAffine.Point = 0 :=
  optimalQuotientModel_rank_zero_of_targetCandidateSurjective
    (targetThreeCandidateSurjective_of_cubicFibreRoots hroots)

theorem optimalQuotientModel_finite_of_targetCubicFibreRoots
    (hroots : TargetCubicFibreRoots) :
    Finite optimalQuotientModel.toAffine.Point :=
  optimalQuotientModel_finite_of_targetCandidateSurjective
    (targetThreeCandidateSurjective_of_cubicFibreRoots hroots)

end MazurTorsion.OrderThirtyFive
