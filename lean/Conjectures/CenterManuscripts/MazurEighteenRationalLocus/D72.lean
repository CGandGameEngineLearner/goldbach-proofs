import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D70

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenGlobalKernelEquivalence.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

namespace MazurTorsion.XOneEighteenGlobalKernelEquivalence

noncomputable section

open MazurTorsion.XOneEighteenGlobalSelmerBridge
open MazurTorsion.XOneEighteenMinimalTwoDescentModel
open MazurTorsion.XOneEighteenTwoDivisionArithmetic

private def descentDyadicSupportedHom :
    descentDyadicNormKernel →* DyadicSelmerM :=
  (minimalDescentSquareclassEquiv.toMonoidHom.comp
      descentDyadicNormKernel.subtype).codRestrict
    DyadicSelmerM fun x ↦ x.property.1

def descentDyadicNormKernelHom :
    descentDyadicNormKernel →* fullDyadicRelativeNorm.ker :=
  descentDyadicSupportedHom.codRestrict fullDyadicRelativeNorm.ker fun x ↦ by
    change relativeNormSquareclasses
      (minimalDescentSquareclassEquiv
        (x : minimalDescentCurve.toAffine.M)) = 1
    rw [relativeNorm_minimalDescentSquareclassEquiv]
    exact x.property.2

@[simp] theorem descentDyadicNormKernelHom_coe
    (x : descentDyadicNormKernel) :
    (((descentDyadicNormKernelHom x : fullDyadicRelativeNorm.ker) :
        DyadicSelmerM) : Units.modPow M 2) =
      minimalDescentSquareclassEquiv x :=
  rfl

private theorem symm_mem_descentDyadicNormKernel
    (y : fullDyadicRelativeNorm.ker) :
    minimalDescentSquareclassEquiv.symm
        ((y.1 : DyadicSelmerM) : Units.modPow M 2) ∈
      descentDyadicNormKernel := by
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · apply Subgroup.mem_comap.mpr
    change minimalDescentSquareclassEquiv
      (minimalDescentSquareclassEquiv.symm
        ((y.1 : DyadicSelmerM) : Units.modPow M 2)) ∈ DyadicSelmerM
    rw [minimalDescentSquareclassEquiv.apply_symm_apply]
    exact y.1.property
  · apply MonoidHom.mem_ker.mpr
    rw [← relativeNorm_minimalDescentSquareclassEquiv,
      minimalDescentSquareclassEquiv.apply_symm_apply]
    have hy := MonoidHom.mem_ker.mp y.property
    change relativeNormSquareclasses
      ((y.1 : DyadicSelmerM) : Units.modPow M 2) = 1 at hy
    exact hy

theorem descentDyadicNormKernelHom_bijective :
    Function.Bijective descentDyadicNormKernelHom := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply minimalDescentSquareclassEquiv.injective
    have h := congrArg
      (fun z : fullDyadicRelativeNorm.ker ↦
        ((z.1 : DyadicSelmerM) : Units.modPow M 2)) hxy
    simpa only [descentDyadicNormKernelHom_coe] using h
  · intro y
    let x : descentDyadicNormKernel :=
      ⟨minimalDescentSquareclassEquiv.symm
        ((y.1 : DyadicSelmerM) : Units.modPow M 2),
          symm_mem_descentDyadicNormKernel y⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    calc
      (((descentDyadicNormKernelHom x : fullDyadicRelativeNorm.ker) :
          DyadicSelmerM) : Units.modPow M 2) =
          minimalDescentSquareclassEquiv x :=
        descentDyadicNormKernelHom_coe x
      _ = minimalDescentSquareclassEquiv
          (minimalDescentSquareclassEquiv.symm
            ((y.1 : DyadicSelmerM) : Units.modPow M 2)) := rfl
      _ = ((y.1 : DyadicSelmerM) : Units.modPow M 2) :=
        minimalDescentSquareclassEquiv.apply_symm_apply _

end

end MazurTorsion.XOneEighteenGlobalKernelEquivalence
