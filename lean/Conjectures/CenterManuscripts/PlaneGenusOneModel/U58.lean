import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenModel
import Conjectures.CenterManuscripts.MazurTateOddCollision
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U30
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U39
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U50
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U51
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U53
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U55
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U57

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB29.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D86 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenFinalUnconditional.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.XOneEighteenDescent

noncomputable section

open MazurTorsion.XOneEighteenDyadicCompletionBridge
open MazurTorsion.XOneEighteenDyadicKernelSeparation
open MazurTorsion.XOneEighteenDyadicValuationCertificate
open MazurTorsion.XOneEighteenGlobalKernelEquivalence
open MazurTorsion.XOneEighteenGlobalSelmerBridge
open MazurTorsion.XOneEighteenKernelGeneratorSupport
open MazurTorsion.XOneEighteenMinimalTwoDescentModel
open MazurTorsion.XOneEighteenFinalRankZero
open MazurTorsion.XOneEighteenSelmerSieve
open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionClassNumberOne

private abbrev concreteKernelSupportCertificate :
    KernelGeneratorSupportCertificate :=
  kernelGeneratorSupportCertificate

private def descentDyadicNormKernelEquiv :
    descentDyadicNormKernel ≃* fullDyadicRelativeNorm.ker :=
  MulEquiv.ofBijective descentDyadicNormKernelHom
    descentDyadicNormKernelHom_bijective

private def minimalKernelRepresentative (mask : Fin 16) :
    descentDyadicNormKernel :=
  descentDyadicNormKernelEquiv.symm
    (dyadicKernelRepresentative concreteKernelSupportCertificate mask)

private theorem descentDyadicNormKernelHom_minimalKernelRepresentative
    (mask : Fin 16) :
    descentDyadicNormKernelHom (minimalKernelRepresentative mask) =
      dyadicKernelRepresentative concreteKernelSupportCertificate mask := by
  change descentDyadicNormKernelEquiv
      (descentDyadicNormKernelEquiv.symm
        (dyadicKernelRepresentative concreteKernelSupportCertificate mask)) =
    dyadicKernelRepresentative concreteKernelSupportCertificate mask
  exact descentDyadicNormKernelEquiv.apply_symm_apply _

private theorem minimalKernelRepresentative_squareclass (mask : Fin 16) :
    minimalDescentSquareclassEquiv
        (minimalKernelRepresentative mask : minimalDescentCurve.toAffine.M) =
      kernelRepresentative mask := by
  have h := congrArg
    (fun z : fullDyadicRelativeNorm.ker ↦
      ((z.1 : DyadicSelmerM) : Units.modPow M 2))
    (descentDyadicNormKernelHom_minimalKernelRepresentative mask)
  simpa only [descentDyadicNormKernelHom_coe,
    dyadicKernelRepresentative] using h

private theorem minimalKernelRepresentative_bijective :
    Function.Bijective minimalKernelRepresentative := by
  change Function.Bijective
    (fun mask : Fin 16 ↦ descentDyadicNormKernelEquiv.symm
      (dyadicKernelRepresentative concreteKernelSupportCertificate mask))
  exact descentDyadicNormKernelEquiv.symm.bijective.comp
    (dyadicKernelRepresentative_bijective
      compositumRingOfIntegers_isPrincipal
      dyadicValuationCertificate
      concreteKernelSupportCertificate
      kernelRepresentative_injective)

private theorem minimalKernelRepresentative_zero :
    minimalKernelRepresentative 0 = 1 := by
  apply Subtype.ext
  apply minimalDescentSquareclassEquiv.injective
  change minimalDescentSquareclassEquiv
      (minimalKernelRepresentative 0 : minimalDescentCurve.toAffine.M) =
    minimalDescentSquareclassEquiv (1 : minimalDescentCurve.toAffine.M)
  rw [minimalKernelRepresentative_squareclass,
    kernelRepresentative_zero, map_one]

private def selectedMinimalLocalKernel :
    Subgroup minimalDescentCurve.toAffine.M :=
  (localRelativeSquareclassProjection.comp
    minimalDescentSquareclassEquiv.toMonoidHom).ker

private theorem minimalDescentCurve_range_μ_le_selectedMinimalLocalKernel :
    (minimalDescentCurve.toAffine.μ).range ≤ selectedMinimalLocalKernel := by
  rintro _ ⟨P, rfl⟩
  change localRelativeSquareclassProjection
      (minimalDescentSquareclassEquiv
        (minimalDescentCurve.toAffine.μ P)) = 1
  calc
    localRelativeSquareclassProjection
          (minimalDescentSquareclassEquiv
            (minimalDescentCurve.toAffine.μ P)) =
        localMinimalSquareclassProjection
          (minimalDescentCurve.toAffine.localRes CoefficientCompletion
            (minimalDescentCurve.toAffine.μ P)) := by
      exact (DFunLike.congr_fun
        localMinimalSquareclassProjection_comp_localRes
          (minimalDescentCurve.toAffine.μ P)).symm
    _ = 1 := by
      simpa only [ofAdd_toAdd] using
        localMinimalSquareclassProjection_localRes_μ_eq_one P.toAdd

private theorem minimalKernelRepresentative_local_exclusion
    (mask : Fin 16)
    (hlocal :
      (minimalKernelRepresentative mask : minimalDescentCurve.toAffine.M) ∈
        selectedMinimalLocalKernel) :
    mask = 0 := by
  apply
    (localRelativeSquareclassProjection_kernelRepresentative_eq_one_iff
      mask).mp
  change localRelativeSquareclassProjection
      (minimalDescentSquareclassEquiv
        (minimalKernelRepresentative mask : minimalDescentCurve.toAffine.M)) =
    1 at hlocal
  simpa only [minimalKernelRepresentative_squareclass] using hlocal

theorem minimalDescentCurve_range_μ_eq_bot :
    (minimalDescentCurve.toAffine.μ).range = ⊥ := by
  apply subgroup_eq_bot_of_sixteen_representatives
    (T := (minimalDescentCurve.toAffine.μ).range)
    (global := descentDyadicNormKernel)
    (localCondition := selectedMinimalLocalKernel)
    (representative := minimalKernelRepresentative)
  · exact minimalDescentCurve_range_μ_le_descentDyadicNormKernel
  · exact minimalDescentCurve_range_μ_le_selectedMinimalLocalKernel
  · exact minimalKernelRepresentative_bijective.surjective
  · exact minimalKernelRepresentative_zero
  · exact minimalKernelRepresentative_local_exclusion

theorem no_noncuspidal_point
    (x y : ℚ) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hcurve :
      y ^ 2 =
        MazurTorsion.Kubert.orderEighteenHyperellipticPolynomial x) :
    False :=
  no_noncuspidal_point_of_minimal_range_mu_eq_bot
    minimalDescentCurve_range_μ_eq_bot x y hx0 hx1 hcurve

theorem rationalPoint_addOrderOf_ne_eighteen
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : E.toAffine.Point) :
    addOrderOf Q ≠ 18 := by
  apply
    MazurTorsion.Kubert.rationalPoint_addOrderOf_ne_eighteen_of_noNoncuspidalPoint
      E Q
  intro x y hx0 hx1 hcurve
  exact no_noncuspidal_point x y hx0 hx1 hcurve

end

end MazurTorsion.XOneEighteenDescent
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D86 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus === -/
section
theorem Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzEighteenRationalLocus : (by
  classical
  exact ∀ x y : ℚ, y^2 = x^6 - 4*x^5 + 10*x^4 - 10*x^3 + 5*x^2 - 2*x + 1 → x = 0 ∨ x = 1) := by
  intro x y h
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  by_contra hx1
  exact MazurTorsion.XOneEighteenDescent.no_noncuspidal_point x y hx hx1 h
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders === -/
section
/- Combine the level 18 and level 25 results with the level 35 and level 49
   reductions. The last two share their common library with level 18 here.
   Adaptations of the previously verified proofs use the same authors and
   license notices as in the source modules. -/
open Conjectures.CenterManuscripts


theorem Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzRemainingOrders : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, addOrderOf P ∉ ([18, 25, 35, 49] : List ℕ)) := by
  intro E _ P ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  have normalized : ∃ b c : ℚ, let W : WeierstrassCurve ℚ := ⟨1-c,-b,-b,0,0⟩
      b ≠ 0 ∧ W.Δ ≠ 0 ∧ ∃ h : W.toAffine.Nonsingular 0 0,
        addOrderOf (WeierstrassCurve.Affine.Point.some 0 0 h : W.toAffine.Point) = addOrderOf P := by
    have avoid (n : ℕ) (hp : 0 < n) (hn : n < 18) : n • P ≠ 0 := by
      intro hz
      have := Nat.le_of_dvd hp (addOrderOf_dvd_of_nsmul_eq_zero hz)
      omega
    have hd : P+P ≠ 0 := by rw [← two_nsmul]; exact avoid 2 (by decide) (by decide)
    have ht : P+P+P ≠ 0 := by
      simpa only [add_nsmul,one_nsmul,two_nsmul] using avoid (2+1) (by decide) (by decide)
    obtain ⟨b,c,u,hu,hb,h,e,he,hd',_⟩ :=
      MazurTorsion.Kubert.exists_tateNormalCurve_scaled E P hd ht
    refine ⟨b,c,hb,?_,h,(congrArg addOrderOf he.symm).trans (e.addOrderOf_eq P)⟩
    change (MazurTorsion.Kubert.tateNormalCurve b c).Δ ≠ 0
    rw [←hd']
    exact mul_ne_zero (pow_ne_zero _ hu) E.isUnit_Δ.ne_zero
  rcases ho with h18|h25|h35|h49
  · obtain ⟨x,y,h,h0,h1⟩ := MazurEighteenModel E P h18
    exact (Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzEighteenRationalLocus x y h).elim h0 h1
  · obtain ⟨b,c,hb,hΔ,h,he⟩ := normalized
    exact Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzTateTwentyFiveObstruction b c hb hΔ
      (MazurTateOddCollision 10 b c hb hΔ ⟨h,he.trans h25⟩)
  · obtain ⟨b,c,hb,hΔ,h,he⟩ := normalized
    exact Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzRO_TateThirtyFive b c hb hΔ
      (MazurTateOddCollision 15 b c hb hΔ ⟨h,he.trans h35⟩)
  · obtain ⟨x,y,h,hx⟩ := Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzRO_FortyNine E P h49
    exact hx (Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzRO_Locus49 x y h)
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders === -/
