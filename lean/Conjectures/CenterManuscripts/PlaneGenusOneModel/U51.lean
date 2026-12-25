import Mathlib
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.M35Bridge
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U34
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U49
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U50

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB22.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D56 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionMinkowski.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial Module NumberField

namespace MazurTorsion.XOneEighteenTwoDivisionMinkowski

noncomputable section

open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionClassNumber
open MazurTorsion.XOneEighteenTwoDivisionSmallDiscriminant
open MazurTorsion.XOneEighteenTwoDivisionIntegralModel
open MazurTorsion.XOneEighteenTwoDivisionExactSignature

private def normalizedRootPowerBasis :
    PowerBasis ℚ (AdjoinRoot normalizedPolynomial) :=
  AdjoinRoot.powerBasis normalizedPolynomial_monic.ne_zero

private theorem normalizedPolynomial_derivative_natDegree :
    normalizedPolynomial.derivative.natDegree =
      normalizedPolynomial.natDegree - 1 := by
  have hderiv : normalizedPolynomial.derivative.natDegree = 8 := by
    simp only [normalizedPolynomial, derivative_add, derivative_sub,
      derivative_mul, derivative_pow, derivative_X, derivative_ofNat,
      derivative_one, mul_one, Nat.cast_ofNat, zero_mul, sub_zero]
    compute_degree!
  rw [hderiv, normalizedPolynomial_natDegree]

private theorem normalizedRootPowerBasis_discriminant :
    Algebra.discr ℚ normalizedRootPowerBasis.basis =
      normalizedPolynomial.discr := by
  exact AdjoinRoot.discr_powerBasis_eq_discr normalizedPolynomial_monic
    normalizedPolynomial_derivative_natDegree

private def normalizedDiscriminantBasis :
    Basis (Fin normalizedRootPowerBasis.dim) ℚ M :=
  normalizedRootPowerBasis.basis.map normalizedAdjoinRootEquiv.toLinearEquiv

private theorem normalizedDiscriminantBasis_discriminant :
    Algebra.discr ℚ normalizedDiscriminantBasis = -272097792 := by
  rw [← normalizedPolynomial_discr,
    ← normalizedRootPowerBasis_discriminant]
  calc
    Algebra.discr ℚ normalizedDiscriminantBasis =
        Algebra.discr ℚ
          (normalizedAdjoinRootEquiv ∘ normalizedRootPowerBasis.basis) := by
            congr 1
    _ = Algebra.discr ℚ normalizedRootPowerBasis.basis :=
      (Algebra.discr_eq_discr_of_algEquiv normalizedRootPowerBasis.basis
        normalizedAdjoinRootEquiv).symm

private theorem normalizedDiscriminantBasis_isIntegral
    (i : Fin normalizedRootPowerBasis.dim) :
    IsIntegral ℤ (normalizedDiscriminantBasis i) := by
  rw [normalizedDiscriminantBasis, Basis.map_apply,
    normalizedRootPowerBasis.basis_eq_pow]
  change IsIntegral ℤ
    (normalizedAdjoinRootEquiv (normalizedRootPowerBasis.gen ^ (i : ℕ)))
  rw [map_pow, show normalizedRootPowerBasis.gen =
      AdjoinRoot.root normalizedPolynomial by rfl,
    normalizedAdjoinRootEquiv_root]
  exact normalizedElement_isIntegral_int.pow i

private def reindexedIntegralBasis :
    Basis (Fin normalizedRootPowerBasis.dim) ℚ M :=
  (integralBasis M).reindex
    ((integralBasis M).indexEquiv normalizedDiscriminantBasis)

private theorem reindexedIntegralBasis_discriminant :
    Algebra.discr ℚ reindexedIntegralBasis =
      (NumberField.discr M : ℚ) := by
  simp only [reindexedIntegralBasis, Basis.coe_reindex,
    Algebra.discr_reindex, NumberField.coe_discr]

private theorem changeMatrix_entry_isIntegral
    (i j : Fin normalizedRootPowerBasis.dim) :
    IsIntegral ℤ
      (reindexedIntegralBasis.toMatrix normalizedDiscriminantBasis i j) := by
  let x : NumberField.RingOfIntegers M :=
    ⟨normalizedDiscriminantBasis j,
      normalizedDiscriminantBasis_isIntegral j⟩
  let e := (integralBasis M).indexEquiv normalizedDiscriminantBasis
  have hrepr := NumberField.integralBasis_repr_apply (K := M) x (e.symm i)
  rw [Basis.toMatrix_apply]
  change IsIntegral ℤ (reindexedIntegralBasis.repr (x : M) i)
  rw [show reindexedIntegralBasis.repr (x : M) i =
      (integralBasis M).repr (x : M) (e.symm i) by
    simp only [reindexedIntegralBasis, Basis.repr_reindex_apply]
    rfl]
  rw [hrepr]
  exact isIntegral_algebraMap

theorem field_discriminant_natAbs_le :
    (NumberField.discr M).natAbs ≤ 272097792 := by
  have hchange :
      Algebra.discr ℚ normalizedDiscriminantBasis =
        (reindexedIntegralBasis.toMatrix normalizedDiscriminantBasis).det ^ 2 *
          Algebra.discr ℚ reindexedIntegralBasis := by
    nth_rw 1 [← reindexedIntegralBasis.toMatrix_map_vecMul
      normalizedDiscriminantBasis]
    rw [Algebra.discr_of_matrix_vecMul]
  rw [normalizedDiscriminantBasis_discriminant,
    reindexedIntegralBasis_discriminant] at hchange
  have hdet : IsIntegral ℤ
      (reindexedIntegralBasis.toMatrix normalizedDiscriminantBasis).det :=
    IsIntegral.det changeMatrix_entry_isIntegral
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdet
  rw [← hz] at hchange
  have hint : (-272097792 : ℤ) = z ^ 2 * NumberField.discr M := by
    apply Rat.intCast_inj.mp
    norm_num
    exact hchange
  have hdvd : NumberField.discr M ∣ (-272097792 : ℤ) := by
    exact ⟨z ^ 2, by rw [hint]; ring⟩
  simpa using Int.natAbs_le_of_dvd_ne_zero hdvd
    (by norm_num : (-272097792 : ℤ) ≠ 0)

def minkowskiBound : ℝ :=
  (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces M *
    (Nat.factorial (Module.finrank ℚ M) /
      (Module.finrank ℚ M) ^ (Module.finrank ℚ M) *
        Real.sqrt |NumberField.discr M|)

private theorem abs_discr_cast_le :
    (((|NumberField.discr M| : ℤ) : ℝ)) ≤ 272097792 := by
  have hInt : |NumberField.discr M| ≤ (272097792 : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast field_discriminant_natAbs_le
  exact_mod_cast hInt

private theorem sqrt_abs_discr_lt :
    Real.sqrt (((|NumberField.discr M| : ℤ) : ℝ)) < 16500 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 16500)]
  nlinarith [abs_discr_cast_le]

theorem minkowskiBound_lt_thirtytwo : minkowskiBound < 32 := by
  rw [minkowskiBound, nrComplexPlaces_eq_three, finrank_M_over_rat]
  norm_num [Nat.factorial]
  rw [← Int.cast_abs]
  calc
    (4 / Real.pi) ^ 3 *
        (4480 / 4782969 *
          Real.sqrt (((|NumberField.discr M| : ℤ) : ℝ))) <
      (4 / (3.14 : ℝ)) ^ 3 * (4480 / 4782969 * 16500) := by
        gcongr
        · exact Real.pi_gt_d2
        · exact sqrt_abs_discr_lt
    _ < 32 := by norm_num

end

end MazurTorsion.XOneEighteenTwoDivisionMinkowski
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D56 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.NEval7 === -/
section
/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. The diagonal exclusion uses
   the elementary parity of primitive integral homogeneous coordinates.
-/

/- MazurTorsion/Kubert/OrderSevenIsogenyDoublingCertificateEval7.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

namespace MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal

private lemma eval_28 (d : ℚ) : EvalCertificate d 28 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

theorem evalBlock7 (d : ℚ) (i : Fin 1) :
    EvalCertificate d ((i : ℚ) + 28) := by
  fin_cases i
  · (convert eval_28 d using 1; norm_num)

end MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.NEval7 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.TateThirtyFive === -/
section
theorem Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzRO_TateThirtyFive : (by
  classical
  exact ∀ b c : ℚ, let W : WeierstrassCurve ℚ := ⟨1-c,-b,-b,0,0⟩; b ≠ 0 → W.Δ ≠ 0 → let step : ℚ × ℚ → ℚ × ℚ := fun p => let m := p.2 / p.1; let x := m^2 + (1-c)*m + b - p.1; (x,b-(m+1-c)*x); let X : ℕ → ℚ := fun i => ((step^[i]) (b,b*c)).1; ¬ ((∀ i : ℕ, i ≤ 15 → X i ≠ 0) ∧ X 15 = X (15+1))) := by
  intro b c W hb hΔ step X he
  obtain ⟨u,v,hu,hv,h⟩ := X35.parameters b c hb hΔ he
  obtain ⟨x,y,hx,hxy⟩ := X35.bridge hu hv h
  exact hx (MazurTorsion.OrderThirtyFive.xZeroThirtyFive_affine_abscissa_eq_zero
    (x := x) (y := y) hxy)
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.TateThirtyFive === -/
