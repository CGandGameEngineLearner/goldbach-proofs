import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D59

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionClassNumberOne.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial Module NumberField

namespace MazurTorsion.XOneEighteenTwoDivisionClassNumberOne

noncomputable section

open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionIntegralElements
open MazurTorsion.XOneEighteenTwoDivisionMinkowski
open MazurTorsion.XOneEighteenTwoDivisionSmallPrimes
open MazurTorsion.XOneEighteenTwoDivisionPrincipalSmallPrimes
open MazurTorsion.XOneEighteenTwoDivisionTriadicLift
open NumberField Ideal RingOfIntegers

theorem compositumRingOfIntegers_isPrincipal :
    IsPrincipalIdealRing (NumberField.RingOfIntegers M) := by
  apply
    RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro p hpRange hpPrime P hP hpow
  have hfloor :
      ⌊(4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces M *
          (Nat.factorial (Module.finrank ℚ M) /
            (Module.finrank ℚ M) ^ (Module.finrank ℚ M) *
              Real.sqrt |NumberField.discr M|)⌋₊ ≤ 31 := by
    change ⌊minkowskiBound⌋₊ ≤ 31
    have hlt : ⌊minkowskiBound⌋₊ < 32 :=
      (Nat.floor_lt' (by norm_num : 32 ≠ 0)).mpr
        minkowskiBound_lt_thirtytwo
    omega
  have hpUpper : p ≤ 31 :=
    (Finset.mem_Icc.mp hpRange).2.trans hfloor
  by_cases hpTwo : p = 2
  · subst p
    rcases prime_over_two_eq_span_alpha_or_beta P hP with hAlpha | hBeta
    · rw [hAlpha]
      infer_instance
    · rw [hBeta]
      infer_instance
  by_cases hpThree : p = 3
  · subst p
    rw [compositum_prime_over_three_eq_span_rho P hP]
    infer_instance
  have hpLower : 5 ≤ p := by
    obtain ⟨k, hk⟩ := hpPrime.eq_two_or_odd'.resolve_left hpTwo
    have hpTwoLe : 2 ≤ p := hpPrime.two_le
    omega
  have hlarge := thirtyone_lt_absNorm_of_mem_primesOver p
    (Finset.mem_Icc.mpr ⟨hpLower, hpUpper⟩) hpPrime P hP
  letI : P.IsPrime := hP.1
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  rw [← Ideal.pow_inertiaDeg p P] at hlarge
  omega

theorem compositum_classNumber_eq_one :
    NumberField.classNumber M = 1 :=
  NumberField.classNumber_eq_one_iff.mpr
    compositumRingOfIntegers_isPrincipal

end

end MazurTorsion.XOneEighteenTwoDivisionClassNumberOne
