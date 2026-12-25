import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions.NaiveHeightDescent
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D30
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D32
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U33
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U42
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U45
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U46
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U60

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB18.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.X45 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/OrderThirtyFiveEisensteinDescent.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open NumberField
open Polynomial
open WeierstrassCurve
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.OrderThirtyFive

structure TargetEisensteinIntegralData (U V : ℚ) where
  d : ℤ
  m : ℤ
  n : ℤ
  b : ℤ
  d_ne_zero : d ≠ 0
  U_eq : U = (m : ℚ) / (d : ℚ) ^ 2
  V_eq : V = (n : ℚ) / (d : ℚ) ^ 3
  b_eq : b = d * (12 * m + 1500 * d ^ 2)
  norm_eq : n ^ 2 + 3 * b ^ 2 = m ^ 3

structure TargetEisensteinNormalizedIntegralData (U V : ℚ)
    extends TargetEisensteinIntegralData U V where
  d_pos : 0 < d
  m_coprime_d : IsCoprime m d
  n_coprime_d : IsCoprime n d

private theorem targetEisensteinNormalizedIntegralData_of_equation
    {U V : ℚ}
    (hcurve : V ^ 2 = U ^ 3 - 3 * (12 * U + 1500) ^ 2) :
    Nonempty (TargetEisensteinNormalizedIntegralData U V) := by
  let m : ℤ := U.num
  let q : ℕ := U.den
  let A : ℤ := m ^ 3 - 3 * (q : ℤ) * (12 * m + 1500 * q) ^ 2
  have hqpos : 0 < q := by
    dsimp only [q]
    exact U.den_pos
  have hq0Q : (q : ℚ) ≠ 0 := by positivity
  have hU : U = (m : ℚ) / (q : ℚ) := by
    simpa [m, q] using U.num_div_den.symm
  have hcurve' : V ^ 2 = (A : ℚ) / (q : ℚ) ^ 3 := by
    rw [hU] at hcurve
    dsimp only [A]
    push_cast
    field_simp [hq0Q] at hcurve ⊢
    linear_combination hcurve
  have hmq : IsCoprime m (q : ℤ) := by
    simpa [m, q] using Rat.isCoprime_num_den U
  have hAq : IsCoprime A ((q : ℤ) ^ 3) := by
    have hbase : IsCoprime A (q : ℤ) := by
      have hpow : IsCoprime (m ^ 3) (q : ℤ) := hmq.pow_left
      have h := hpow.add_mul_left_left
        (-3 * (12 * m + 1500 * (q : ℤ)) ^ 2)
      have heq : m ^ 3 + (q : ℤ) *
          (-3 * (12 * m + 1500 * (q : ℤ)) ^ 2) = A := by
        dsimp only [A]
        ring
      rw [← heq]
      exact h
    exact hbase.pow_right
  have hdenCast : (((V ^ 2).den : ℤ)) = (q : ℤ) ^ 3 := by
    rw [hcurve']
    exact Rat.den_div_eq_of_coprime (by positivity)
      (Int.isCoprime_iff_nat_coprime.mp hAq)
  have hden : V.den ^ 2 = q ^ 3 := by
    rw [Rat.den_pow] at hdenCast
    exact_mod_cast hdenCast
  have hq_dvd_vden : q ∣ V.den := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (R := ℕ) (n := 2) (by norm_num)).mp
    rw [hden]
    exact ⟨q, by ring⟩
  obtain ⟨d, hd⟩ := hq_dvd_vden
  have hq_sq : q = d ^ 2 := by
    have hmul : q ^ 2 * q = q ^ 2 * d ^ 2 := by
      calc
        q ^ 2 * q = q ^ 3 := by ring
        _ = V.den ^ 2 := hden.symm
        _ = q ^ 2 * d ^ 2 := by rw [hd]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have hdpos : 0 < d := by
    by_contra hd0
    simp only [not_lt, nonpos_iff_eq_zero] at hd0
    subst d
    norm_num at hq_sq
    exact hqpos.ne' hq_sq
  have hd0Z : (d : ℤ) ≠ 0 := by positivity
  have hd0Q : (d : ℚ) ≠ 0 := by positivity
  have hU' : U = (m : ℚ) / (d : ℚ) ^ 2 := by
    rw [hU, hq_sq]
    norm_cast
  let W : ℚ := V * (d : ℚ) ^ 3
  let B : ℤ := m ^ 3 - 3 * (d : ℤ) ^ 2 *
    (12 * m + 1500 * (d : ℤ) ^ 2) ^ 2
  have hWsq : W ^ 2 = (B : ℚ) := by
    dsimp only [W, B]
    rw [hU'] at hcurve
    field_simp [hd0Q] at hcurve
    push_cast
    linear_combination hcurve
  let p : ℤ[X] := Polynomial.X ^ 2 - Polynomial.C B
  have hp : p.Monic := by
    dsimp only [p]
    exact Polynomial.monic_X_pow_sub_C B (by norm_num)
  have hroot : Polynomial.aeval W p = 0 := by
    dsimp only [p]
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_eq_zero.mpr hWsq
  obtain ⟨n, hn, -⟩ := exists_integer_of_is_root_of_monic hp hroot
  have hV' : V = (n : ℚ) / (d : ℚ) ^ 3 := by
    dsimp only [W] at hn
    field_simp [hd0Q]
    exact hn
  let b : ℤ := (d : ℤ) * (12 * m + 1500 * (d : ℤ) ^ 2)
  have hnorm : n ^ 2 + 3 * b ^ 2 = m ^ 3 := by
    have hWsq' := hWsq
    rw [hn] at hWsq'
    have hnBcast : ((n ^ 2 : ℤ) : ℚ) = (B : ℚ) := by
      simpa using hWsq'
    have hnB : n ^ 2 = B := by exact_mod_cast hnBcast
    dsimp only [B, b] at hnB ⊢
    linear_combination hnB
  have hmd : IsCoprime m (d : ℤ) := by
    have hm_dsq : IsCoprime m ((d : ℤ) ^ 2) := by
      simpa [hq_sq] using hmq
    exact hm_dsq.of_isCoprime_of_dvd_right ⟨d, by ring⟩
  have hnd : IsCoprime n (d : ℤ) := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨-, hdzero⟩
      exact hd0Z hdzero
    · intro p hp hpn hpd
      have hpb : p ∣ b := by
        exact hpd.trans ⟨12 * m + 1500 * (d : ℤ) ^ 2, rfl⟩
      have hpm3 : p ∣ m ^ 3 := by
        rw [← hnorm]
        have hpn2 : p ∣ n ^ 2 := by
          simpa [pow_two] using hpn.mul_right n
        have hpb2 : p ∣ b ^ 2 := by
          simpa [pow_two] using hpb.mul_right b
        exact dvd_add hpn2 (hpb2.mul_left 3)
      have hpm : p ∣ m := hp.dvd_of_dvd_pow hpm3
      exact hp.not_unit (hmd.isUnit_of_dvd' hpm hpd)
  refine ⟨
    { d := d
      m := m
      n := n
      b := b
      d_ne_zero := hd0Z
      U_eq := hU'
      V_eq := hV'
      b_eq := rfl
      norm_eq := hnorm
      d_pos := by exact_mod_cast hdpos
      m_coprime_d := hmd
      n_coprime_d := hnd }⟩

theorem targetEisensteinNormalizedIntegralData
    {X Y : ℚ}
    (hP : veluThreeCandidateTarget.toAffine.Nonsingular X Y) :
    Nonempty (TargetEisensteinNormalizedIntegralData
      (targetThreeDescentU X) (targetThreeDescentV X Y)) := by
  apply targetEisensteinNormalizedIntegralData_of_equation
  exact targetThreeDescent_equation hP

theorem targetEisensteinIntegralData
    {X Y : ℚ}
    (hP : veluThreeCandidateTarget.toAffine.Nonsingular X Y) :
    Nonempty (TargetEisensteinIntegralData (targetThreeDescentU X)
      (targetThreeDescentV X Y)) := by
  obtain ⟨D⟩ := targetEisensteinNormalizedIntegralData hP
  exact ⟨D.toTargetEisensteinIntegralData⟩

end MazurTorsion.OrderThirtyFive

namespace MazurTorsion.OrderThirtyFive

open IsCyclotomicExtension.Rat.Three

variable {K : Type*} [Field K]
variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

def eisensteinSqrtNegThree : 𝓞 K :=
  2 * hζ.toInteger + 1

private theorem eisensteinSqrtNegThree_sq :
    eisensteinSqrtNegThree hζ ^ 2 = -3 := by
  have hroot := hζ.toInteger_isPrimitiveRoot.isRoot_cyclotomic
    (by norm_num)
  rw [Polynomial.cyclotomic_three] at hroot
  norm_num [Polynomial.IsRoot] at hroot
  simp only [eisensteinSqrtNegThree]
  linear_combination 4 * hroot

private theorem eisensteinNormFactor (m n : ℤ) :
    ((m : 𝓞 K) - n * eisensteinSqrtNegThree hζ) *
        ((m : 𝓞 K) + n * eisensteinSqrtNegThree hζ) =
      ((m ^ 2 + 3 * n ^ 2 : ℤ) : 𝓞 K) := by
  calc
    _ = (m : 𝓞 K) ^ 2 - (n : 𝓞 K) ^ 2 *
        eisensteinSqrtNegThree hζ ^ 2 := by ring
    _ = ((m ^ 2 + 3 * n ^ 2 : ℤ) : 𝓞 K) := by
      rw [eisensteinSqrtNegThree_sq]
      push_cast
      ring

private theorem eisensteinEtaCoords_zero_field [CharZero K]
    (hζ : IsPrimitiveRoot ζ 3) {a b : ℤ}
    (h : (a : K) + b * ζ = 0) :
    a = 0 ∧ b = 0 := by
  have hroot := hζ.isRoot_cyclotomic (by norm_num)
  rw [Polynomial.cyclotomic_three] at hroot
  norm_num [Polynomial.IsRoot] at hroot
  have hnormK : ((a ^ 2 - a * b + b ^ 2 : ℤ) : K) = 0 := by
    calc
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : K) =
          ((a : K) + b * ζ) * ((a - b : ℤ) - b * ζ) := by
            push_cast
            linear_combination (b : K) ^ 2 * hroot
      _ = 0 := by rw [h]; simp
  have hnormZ : a ^ 2 - a * b + b ^ 2 = 0 := by
    exact_mod_cast hnormK
  have hb : b = 0 := by
    nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
  subst b
  norm_num at hnormZ
  exact ⟨hnormZ, rfl⟩

private theorem eisensteinEtaCoords_zero [CharZero K] {a b : ℤ}
    (h : (a : 𝓞 K) + b * hζ.toInteger = 0) :
    a = 0 ∧ b = 0 := by
  have hK := congrArg (fun z : 𝓞 K ↦ (z : K)) h
  change (a : K) + b * ζ = 0 at hK
  exact eisensteinEtaCoords_zero_field hζ hK

theorem eisensteinEtaCoords_injective [CharZero K] {a b c d : ℤ}
    (h : (a : 𝓞 K) + b * hζ.toInteger =
      (c : 𝓞 K) + d * hζ.toInteger) :
    a = c ∧ b = d := by
  have hK := congrArg (fun z : 𝓞 K ↦ (z : K)) h
  change (a : K) + b * ζ = (c : K) + d * ζ at hK
  have hzero' : ((a - c : ℤ) : K) +
      ((b - d : ℤ) : K) * ζ = 0 := by
    push_cast
    linear_combination hK
  obtain ⟨hac, hbd⟩ :=
    eisensteinEtaCoords_zero_field (a := a - c) (b := b - d) hζ hzero'
  exact ⟨sub_eq_zero.mp hac, sub_eq_zero.mp hbd⟩

private def plusUnitReal (a b : ℤ) : ℤ :=
  a ^ 3 - 3 * a ^ 2 * b + b ^ 3

private def plusUnitEta (a b : ℤ) : ℤ :=
  a ^ 3 - 3 * a * b ^ 2 + b ^ 3

private def minusUnitReal (a b : ℤ) : ℤ :=
  3 * a ^ 2 * b - 3 * a * b ^ 2

private def minusUnitEta (a b : ℤ) : ℤ :=
  -a ^ 3 + 3 * a ^ 2 * b - b ^ 3

private theorem plusUnitNorm (a b : ℤ) :
    plusUnitReal a b ^ 2 -
        plusUnitReal a b * plusUnitEta a b +
      plusUnitEta a b ^ 2 = (a ^ 2 - a * b + b ^ 2) ^ 3 := by
  simp only [plusUnitReal, plusUnitEta]
  ring

private theorem minusUnitNorm (a b : ℤ) :
    minusUnitReal a b ^ 2 -
        minusUnitReal a b * minusUnitEta a b +
      minusUnitEta a b ^ 2 = (a ^ 2 - a * b + b ^ 2) ^ 3 := by
  simp only [minusUnitReal, minusUnitEta]
  ring

private theorem TargetEisensteinIntegralData.unitCover_solution_of_plus_coords
    {U V : ℚ} (D : TargetEisensteinIntegralData U V) (a b : ℤ)
    (hreal : D.n - D.b = plusUnitReal a b)
    (heta : -2 * D.b = plusUnitEta a b) :
    targetEisensteinUnitCover (2 * a - b) b (2 * D.d) = 0 ∧
      ¬(2 * a - b = 0 ∧ b = 0 ∧ 2 * D.d = 0) := by
  let q : ℤ := a ^ 2 - a * b + b ^ 2
  have hcubes : D.m ^ 3 = q ^ 3 := by
    calc
      D.m ^ 3 = D.n ^ 2 + 3 * D.b ^ 2 := D.norm_eq.symm
      _ = (D.n - D.b) ^ 2 -
          (D.n - D.b) * (-2 * D.b) + (-2 * D.b) ^ 2 := by ring
      _ = plusUnitReal a b ^ 2 -
          plusUnitReal a b * plusUnitEta a b +
            plusUnitEta a b ^ 2 := by rw [hreal, heta]
      _ = q ^ 3 := plusUnitNorm a b
  have hm : D.m = q :=
    (show Odd 3 by decide).pow_injective hcubes
  have heta' := heta
  rw [D.b_eq, hm] at heta'
  simp only [plusUnitEta] at heta'
  constructor
  · simp only [targetEisensteinUnitCover]
    dsimp only [q] at heta'
    linear_combination -8 * heta'
  · rintro ⟨-, -, hd⟩
    apply D.d_ne_zero
    linarith

private theorem TargetEisensteinIntegralData.conjugateUnitCover_solution_of_minus_coords
    {U V : ℚ} (D : TargetEisensteinIntegralData U V) (a b : ℤ)
    (hreal : D.n - D.b = minusUnitReal a b)
    (heta : -2 * D.b = minusUnitEta a b) :
    targetEisensteinConjugateUnitCover (2 * a - b) b (2 * D.d) = 0 ∧
      ¬(2 * a - b = 0 ∧ b = 0 ∧ 2 * D.d = 0) := by
  let q : ℤ := a ^ 2 - a * b + b ^ 2
  have hcubes : D.m ^ 3 = q ^ 3 := by
    calc
      D.m ^ 3 = D.n ^ 2 + 3 * D.b ^ 2 := D.norm_eq.symm
      _ = (D.n - D.b) ^ 2 -
          (D.n - D.b) * (-2 * D.b) + (-2 * D.b) ^ 2 := by ring
      _ = minusUnitReal a b ^ 2 -
          minusUnitReal a b * minusUnitEta a b +
            minusUnitEta a b ^ 2 := by rw [hreal, heta]
      _ = q ^ 3 := minusUnitNorm a b
  have hm : D.m = q :=
    (show Odd 3 by decide).pow_injective hcubes
  have heta' := heta
  rw [D.b_eq, hm] at heta'
  simp only [minusUnitEta] at heta'
  constructor
  · simp only [targetEisensteinConjugateUnitCover]
    dsimp only [q] at heta'
    linear_combination -8 * heta'
  · rintro ⟨-, -, hd⟩
    apply D.d_ne_zero
    linarith

private theorem oneAddEta_cube (a b : ℤ) :
    (1 + hζ.toInteger) *
        ((a : 𝓞 K) + b * hζ.toInteger) ^ 3 =
      (plusUnitReal a b : 𝓞 K) +
        plusUnitEta a b * hζ.toInteger := by
  have hroot := hζ.toInteger_isPrimitiveRoot.isRoot_cyclotomic
    (by norm_num)
  rw [Polynomial.cyclotomic_three] at hroot
  norm_num [Polynomial.IsRoot] at hroot
  have hcube := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hsq : hζ.toInteger ^ 2 = -hζ.toInteger - 1 := by
    linear_combination hroot
  have hfour : hζ.toInteger ^ 4 = hζ.toInteger := by
    rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_succ, hcube,
      one_mul]
  simp only [plusUnitReal, plusUnitEta]
  push_cast
  ring_nf
  rw [hfour, hcube, hsq]
  ring

private theorem negEta_cube (a b : ℤ) :
    -hζ.toInteger *
        ((a : 𝓞 K) + b * hζ.toInteger) ^ 3 =
      (minusUnitReal a b : 𝓞 K) +
        minusUnitEta a b * hζ.toInteger := by
  have hroot := hζ.toInteger_isPrimitiveRoot.isRoot_cyclotomic
    (by norm_num)
  rw [Polynomial.cyclotomic_three] at hroot
  norm_num [Polynomial.IsRoot] at hroot
  have hcube := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hsq : hζ.toInteger ^ 2 = -hζ.toInteger - 1 := by
    linear_combination hroot
  have hfour : hζ.toInteger ^ 4 = hζ.toInteger := by
    rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_succ, hcube,
      one_mul]
  simp only [minusUnitReal, minusUnitEta]
  push_cast
  ring_nf
  rw [hfour, hcube, hsq]
  ring

private def cubeReal (a b : ℤ) : ℤ :=
  a ^ 3 - 3 * a * b ^ 2 + b ^ 3

private def cubeEta (a b : ℤ) : ℤ :=
  3 * a ^ 2 * b - 3 * a * b ^ 2

private theorem eisensteinCube (a b : ℤ) :
    ((a : 𝓞 K) + b * hζ.toInteger) ^ 3 =
      (cubeReal a b : 𝓞 K) +
        cubeEta a b * hζ.toInteger := by
  have hroot := hζ.toInteger_isPrimitiveRoot.isRoot_cyclotomic
    (by norm_num)
  rw [Polynomial.cyclotomic_three] at hroot
  norm_num [Polynomial.IsRoot] at hroot
  have hcube := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hsq : hζ.toInteger ^ 2 = -hζ.toInteger - 1 := by
    linear_combination hroot
  simp only [cubeReal, cubeEta]
  push_cast
  ring_nf
  rw [hcube, hsq]
  ring

def TargetEisensteinIntegralData.minusFactor {U V : ℚ}
    (D : TargetEisensteinIntegralData U V) : 𝓞 K :=
  (D.n : 𝓞 K) - D.b * eisensteinSqrtNegThree hζ

def TargetEisensteinIntegralData.plusFactor {U V : ℚ}
    (D : TargetEisensteinIntegralData U V) : 𝓞 K :=
  (D.n : 𝓞 K) + D.b * eisensteinSqrtNegThree hζ

theorem TargetEisensteinIntegralData.minusFactor_coords {U V : ℚ}
    (D : TargetEisensteinIntegralData U V) :
    D.minusFactor hζ =
      ((D.n - D.b : ℤ) : 𝓞 K) +
        (-2 * D.b : ℤ) * hζ.toInteger := by
  simp only [TargetEisensteinIntegralData.minusFactor, eisensteinSqrtNegThree]
  push_cast
  ring

theorem TargetEisensteinIntegralData.plusFactor_coords {U V : ℚ}
    (D : TargetEisensteinIntegralData U V) :
    D.plusFactor hζ =
      ((D.n + D.b : ℤ) : 𝓞 K) -
        (-2 * D.b : ℤ) * hζ.toInteger := by
  simp only [TargetEisensteinIntegralData.plusFactor, eisensteinSqrtNegThree]
  push_cast
  ring

theorem TargetEisensteinIntegralData.factors_mul {U V : ℚ}
    (D : TargetEisensteinIntegralData U V) :
    D.minusFactor hζ * D.plusFactor hζ = (D.m : 𝓞 K) ^ 3 := by
  rw [TargetEisensteinIntegralData.minusFactor, TargetEisensteinIntegralData.plusFactor,
    eisensteinNormFactor]
  rw [D.norm_eq]
  push_cast
  ring

theorem TargetEisensteinIntegralData.exists_associated_cube_of_isCoprime
    [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {U V : ℚ} (D : TargetEisensteinIntegralData U V)
    (hcoprime : IsCoprime (D.minusFactor hζ) (D.plusFactor hζ)) :
    ∃ z : 𝓞 K, Associated (z ^ 3) (D.minusFactor hζ) := by
  letI : IsPrincipalIdealRing (𝓞 K) :=
    IsCyclotomicExtension.Rat.three_pid K
  exact exists_associated_pow_of_mul_eq_pow' hcoprime (D.factors_mul hζ)

theorem exists_eisenstein_integer_coords
    [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    (z : 𝓞 K) :
    ∃ a b : ℤ, z = a + b * hζ.toInteger := by
  let pb := hζ.integralPowerBasis
  have hdim : pb.dim = 2 := by
    dsimp only [pb]
    rw [hζ.integralPowerBasis_dim]
    decide
  obtain ⟨f, hfdeg, hz⟩ := pb.exists_eq_aeval z
  have hfdeg' : f.natDegree < 2 := by simpa [hdim] using hfdeg
  let a : ℤ := f.coeff 0
  let b : ℤ := f.coeff 1
  have hf : f = Polynomial.C a +
      Polynomial.C b * Polynomial.X := by
    have hsum := f.as_sum_range' 2 hfdeg'
    norm_num [Finset.sum_range_succ] at hsum
    calc
      f = Polynomial.C (f.coeff 0) +
          Polynomial.monomial 1 (f.coeff 1) := hsum
      _ = Polynomial.C a + Polynomial.C b * Polynomial.X := by
        rw [Polynomial.C_mul_X_eq_monomial]
  refine ⟨a, b, ?_⟩
  calc
    z = Polynomial.aeval pb.gen f := hz
    _ = a + b * hζ.toInteger := by
      rw [hf]
      simp only [map_add, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X]
      rw [show pb.gen = hζ.toInteger by
        exact hζ.integralPowerBasis_gen]
      have ha : (algebraMap ℤ (𝓞 K)) a = (a : 𝓞 K) := by
        simp
      have hb : (algebraMap ℤ (𝓞 K)) b = (b : 𝓞 K) := by
        simp
      rw [ha, hb]

private theorem TargetEisensteinIntegralData.exists_unitCover_solution_of_plus_cube
    [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {U V : ℚ} (D : TargetEisensteinIntegralData U V) (z : 𝓞 K)
    (hfactor : D.minusFactor hζ =
      (1 + hζ.toInteger) * z ^ 3) :
    ∃ A B C : ℤ,
      targetEisensteinUnitCover A B C = 0 ∧
        ¬(A = 0 ∧ B = 0 ∧ C = 0) := by
  obtain ⟨a, b, hz⟩ := exists_eisenstein_integer_coords hζ z
  have hcoords :
      ((D.n - D.b : ℤ) : 𝓞 K) +
          (-2 * D.b : ℤ) * hζ.toInteger =
        (plusUnitReal a b : 𝓞 K) +
          plusUnitEta a b * hζ.toInteger := by
    calc
      _ = D.minusFactor hζ := (D.minusFactor_coords hζ).symm
      _ = (1 + hζ.toInteger) * z ^ 3 := hfactor
      _ = (1 + hζ.toInteger) *
          ((a : 𝓞 K) + b * hζ.toInteger) ^ 3 := by rw [hz]
      _ = _ := oneAddEta_cube hζ a b
  obtain ⟨hreal, heta⟩ := eisensteinEtaCoords_injective hζ hcoords
  refine ⟨2 * a - b, b, 2 * D.d, ?_⟩
  exact D.unitCover_solution_of_plus_coords a b hreal heta

private theorem TargetEisensteinIntegralData.exists_conjugateUnitCover_solution_of_minus_cube
    [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {U V : ℚ} (D : TargetEisensteinIntegralData U V) (z : 𝓞 K)
    (hfactor : D.minusFactor hζ =
      -hζ.toInteger * z ^ 3) :
    ∃ A B C : ℤ,
      targetEisensteinConjugateUnitCover A B C = 0 ∧
        ¬(A = 0 ∧ B = 0 ∧ C = 0) := by
  obtain ⟨a, b, hz⟩ := exists_eisenstein_integer_coords hζ z
  have hcoords :
      ((D.n - D.b : ℤ) : 𝓞 K) +
          (-2 * D.b : ℤ) * hζ.toInteger =
        (minusUnitReal a b : 𝓞 K) +
          minusUnitEta a b * hζ.toInteger := by
    calc
      _ = D.minusFactor hζ := (D.minusFactor_coords hζ).symm
      _ = -hζ.toInteger * z ^ 3 := hfactor
      _ = -hζ.toInteger *
          ((a : 𝓞 K) + b * hζ.toInteger) ^ 3 := by rw [hz]
      _ = _ := negEta_cube hζ a b
  obtain ⟨hreal, heta⟩ := eisensteinEtaCoords_injective hζ hcoords
  refine ⟨2 * a - b, b, 2 * D.d, ?_⟩
  exact D.conjugateUnitCover_solution_of_minus_coords a b hreal heta

theorem TargetEisensteinIntegralData.exists_targetCubicFibre_root_of_cube
    [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {X V : ℚ} (D : TargetEisensteinIntegralData (targetThreeDescentU X) V)
    (z : 𝓞 K) (hfactor : D.minusFactor hζ = z ^ 3) :
    ∃ t : ℚ, targetCubicFibre X t = 0 := by
  obtain ⟨a, c, hz⟩ := exists_eisenstein_integer_coords hζ z
  have hcoords :
      ((D.n - D.b : ℤ) : 𝓞 K) +
          (-2 * D.b : ℤ) * hζ.toInteger =
        (cubeReal a c : 𝓞 K) +
          cubeEta a c * hζ.toInteger := by
    calc
      _ = D.minusFactor hζ := (D.minusFactor_coords hζ).symm
      _ = z ^ 3 := hfactor
      _ = ((a : 𝓞 K) + c * hζ.toInteger) ^ 3 := by rw [hz]
      _ = _ := eisensteinCube hζ a c
  obtain ⟨hreal, heta⟩ := eisensteinEtaCoords_injective hζ hcoords
  let q : ℤ := a ^ 2 - a * c + c ^ 2
  have hcubeNorm : D.m ^ 3 = q ^ 3 := by
    calc
      D.m ^ 3 = D.n ^ 2 + 3 * D.b ^ 2 := D.norm_eq.symm
      _ = (D.n - D.b) ^ 2 -
          (D.n - D.b) * (-2 * D.b) + (-2 * D.b) ^ 2 := by ring
      _ = cubeReal a c ^ 2 -
          cubeReal a c * cubeEta a c +
            cubeEta a c ^ 2 := by rw [hreal, heta]
      _ = q ^ 3 := by
        simp only [cubeReal, cubeEta]
        dsimp only [q]
        ring
  have hm : D.m = q :=
    (show Odd 3 by decide).pow_injective hcubeNorm
  have heta' := heta
  rw [D.b_eq, hm] at heta'
  simp only [cubeEta] at heta'
  have hden : c + 8 * D.d ≠ 0 := by
    intro hzero
    have hc : c = -8 * D.d := by linarith
    dsimp only [q] at heta'
    rw [hc] at heta'
    have hdCube : D.d ^ 3 = 0 := by nlinarith [heta']
    exact (pow_ne_zero 3 D.d_ne_zero) hdCube
  have hdQ : (D.d : ℚ) ≠ 0 := by exact_mod_cast D.d_ne_zero
  have hX :
      36 * (D.d : ℚ) ^ 2 * X - D.m +
          192 * (D.d : ℚ) ^ 2 = 0 := by
    have hU := D.U_eq
    simp only [targetThreeDescentU] at hU
    field_simp [hdQ] at hU
    calc
      _ = (36 * X + 192) * (D.d : ℚ) ^ 2 - D.m := by ring
      _ = 0 := sub_eq_zero.mpr hU
  refine ⟨-42 * (D.d : ℚ) / (c + 8 * D.d : ℤ), ?_⟩
  simp only [targetCubicFibre]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  change
    (-42 * (D.d : ℚ) / ((c : ℚ) + 8 * D.d)) ^ 3 -
        X * (-42 * (D.d : ℚ) / ((c : ℚ) + 8 * D.d)) ^ 2 +
      28 * (-42 * (D.d : ℚ) / ((c : ℚ) + 8 * D.d)) + 49 = 0
  have hdenQ' : (c : ℚ) + 8 * D.d ≠ 0 := by
    exact_mod_cast hden
  have hdenCube :
      (D.d : ℚ) * c ^ 2 * 24 + (D.d : ℚ) ^ 2 * c * 192 +
          (D.d : ℚ) ^ 3 * 512 + (c : ℚ) ^ 3 ≠ 0 := by
    intro hzero
    exact (pow_ne_zero 3 hdenQ') (by
      calc
        ((c : ℚ) + 8 * D.d) ^ 3 =
            (D.d : ℚ) * c ^ 2 * 24 + (D.d : ℚ) ^ 2 * c * 192 +
              (D.d : ℚ) ^ 3 * 512 + (c : ℚ) ^ 3 := by ring
        _ = 0 := hzero)
  rw [hm] at hX
  have hetaQ := congrArg (fun z : ℤ ↦ (z : ℚ)) heta'
  push_cast at hetaQ hX
  dsimp only [q] at hetaQ hX
  push_cast at hetaQ hX
  simp only [div_pow]
  field_simp [hdenQ', hdenCube]
  have hdenQ'' : (c : ℚ) + (D.d : ℚ) * 8 ≠ 0 := by
    intro hzero
    apply hdenQ'
    linarith
  rw [add_eq_zero_iff_eq_neg]
  rw [div_eq_iff (pow_ne_zero 3 hdenQ'')]
  linear_combination
    (-49 * ((c : ℚ) + 8 * D.d)) * hX +
      (49 / 3 : ℚ) * hetaQ

theorem TargetEisensteinIntegralData.descent_alternatives_of_associated
    [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {X V : ℚ} (D : TargetEisensteinIntegralData (targetThreeDescentU X) V)
    {z : 𝓞 K} (hassociated : Associated (z ^ 3) (D.minusFactor hζ)) :
    (∃ t : ℚ, targetCubicFibre X t = 0) ∨
      (∃ A B C : ℤ,
        targetEisensteinUnitCover A B C = 0 ∧
          ¬(A = 0 ∧ B = 0 ∧ C = 0)) ∨
      ∃ A B C : ℤ,
        targetEisensteinConjugateUnitCover A B C = 0 ∧
          ¬(A = 0 ∧ B = 0 ∧ C = 0) := by
  obtain ⟨u, hu⟩ := hassociated
  have hfactor : D.minusFactor hζ = (u : 𝓞 K) * z ^ 3 := by
    rw [← hu]
    ring
  let η : (𝓞 K)ˣ :=
    (IsPrimitiveRoot.isUnit hζ.toInteger_isPrimitiveRoot (by decide)).unit
  have hmem := IsCyclotomicExtension.Rat.Three.Units.mem hζ u
  change u ∈ [1, -1, η, -η, η ^ 2, -η ^ 2] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h <;> subst u
  all_goals
    simp only [η, Units.val_one, Units.val_neg,
      Units.val_pow_eq_pow_val,
      IsCyclotomicExtension.Rat.Three.coe_eta] at hfactor
  · left
    exact D.exists_targetCubicFibre_root_of_cube hζ z (by
      simpa only [Units.val_one, one_mul] using hfactor)
  · left
    exact D.exists_targetCubicFibre_root_of_cube hζ (-z) (by
      simpa only [Units.val_neg, Units.val_one, neg_one_mul,
        Odd.neg_pow (by decide : Odd 3)] using hfactor)
  · right; right
    exact D.exists_conjugateUnitCover_solution_of_minus_cube hζ (-z) (by
      calc
        D.minusFactor hζ = hζ.toInteger * z ^ 3 := hfactor
        _ = -hζ.toInteger * (-z) ^ 3 := by
          rw [Odd.neg_pow (by decide : Odd 3)]
          ring)
  · right; right
    exact D.exists_conjugateUnitCover_solution_of_minus_cube hζ z (by
      exact hfactor)
  · right; left
    exact D.exists_unitCover_solution_of_plus_cube hζ (-z) (by
      rw [Odd.neg_pow (by decide : Odd 3)]
      calc
        D.minusFactor hζ = hζ.toInteger ^ 2 * z ^ 3 := by
          exact hfactor
        _ = (1 + hζ.toInteger) * -z ^ 3 := by
          have hetaSq : hζ.toInteger ^ 2 =
              -hζ.toInteger - 1 := by
            simpa only [IsCyclotomicExtension.Rat.Three.coe_eta] using
              IsCyclotomicExtension.Rat.Three.eta_sq hζ
          rw [hetaSq]
          ring)
  · right; left
    exact D.exists_unitCover_solution_of_plus_cube hζ z (by
      calc
        D.minusFactor hζ = -(hζ.toInteger ^ 2) * z ^ 3 := by
          exact hfactor
        _ = (1 + hζ.toInteger) * z ^ 3 := by
          have hetaSq : hζ.toInteger ^ 2 =
              -hζ.toInteger - 1 := by
            simpa only [IsCyclotomicExtension.Rat.Three.coe_eta] using
              IsCyclotomicExtension.Rat.Three.eta_sq hζ
          rw [hetaSq]
          ring)

def TargetEisensteinAssociatedCube : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
      [IsCyclotomicExtension {3} ℚ K]
      {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
      {X Y : ℚ}
      (_hP : veluThreeCandidateTarget.toAffine.Nonsingular X Y),
    ∃ (D : TargetEisensteinNormalizedIntegralData
        (targetThreeDescentU X) (targetThreeDescentV X Y)) (z : 𝓞 K),
      Associated (z ^ 3)
        (D.toTargetEisensteinIntegralData.minusFactor hζ)

theorem targetEisensteinDescentReduction_of_associatedCube
    (hfactor : TargetEisensteinAssociatedCube) :
    TargetEisensteinDescentReduction := by
  intro X Y hP
  let K := CyclotomicField 3 ℚ
  letI : IsCyclotomicExtension {3} ℚ K :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have : NumberField K :=
    IsCyclotomicExtension.numberField {3} ℚ K
  obtain ⟨D, z, hz⟩ := hfactor K hζ hP
  exact D.toTargetEisensteinIntegralData.descent_alternatives_of_associated
    hζ hz

theorem targetCubicFibreRoots_of_associatedCube
    (hfactor : TargetEisensteinAssociatedCube) :
    TargetCubicFibreRoots :=
  targetCubicFibreRoots_of_eisensteinDescentReduction
    (targetEisensteinDescentReduction_of_associatedCube hfactor)

theorem optimalQuotientModel_rank_zero_of_associatedCube
    (hfactor : TargetEisensteinAssociatedCube) :
    Module.finrank ℤ optimalQuotientModel.toAffine.Point = 0 :=
  optimalQuotientModel_rank_zero_of_targetCubicFibreRoots
    (targetCubicFibreRoots_of_associatedCube hfactor)

theorem optimalQuotientModel_finite_of_associatedCube
    (hfactor : TargetEisensteinAssociatedCube) :
    Finite optimalQuotientModel.toAffine.Point :=
  optimalQuotientModel_finite_of_targetCubicFibreRoots
    (targetCubicFibreRoots_of_associatedCube hfactor)

end MazurTorsion.OrderThirtyFive
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.X45 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D50 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionSmallDiscriminant.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial Module

namespace MazurTorsion.XOneEighteenTwoDivisionSmallDiscriminant

noncomputable section

open MazurTorsion.XOneEighteenTwoDivisionClassNumber
open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionPrimitive

def normalizedPolynomial : Polynomial ℚ :=
  X ^ 9 - 3 * X ^ 8 + 7 * X ^ 6 - 3 * X ^ 5 - 9 * X ^ 4 +
    3 * X ^ 3 + 6 * X ^ 2 - 1

theorem normalizedPolynomial_monic : normalizedPolynomial.Monic := by
  simp only [normalizedPolynomial]
  monicity <;> norm_num

theorem normalizedPolynomial_natDegree :
    normalizedPolynomial.natDegree = 9 := by
  simp only [normalizedPolynomial]
  compute_degree!

private def discrP₀ : Polynomial ℚ := normalizedPolynomial

private def discrP₁ : Polynomial ℚ :=
  9 * X ^ 8 - 24 * X ^ 7 + 42 * X ^ 5 - 15 * X ^ 4 -
    36 * X ^ 3 + 9 * X ^ 2 + 12 * X

private def discrP₂ : Polynomial ℚ :=
  8 * X ^ 7 - 21 * X ^ 6 - 2 * X ^ 5 + 50 * X ^ 4 -
    6 * X ^ 3 - 45 * X ^ 2 - 4 * X + 9

private def discrP₃ : Polynomial ℚ :=
  3 * X ^ 6 - 34 * X ^ 5 - 14 * X ^ 4 + 34 * X ^ 3 +
    27 * X ^ 2 + 4 * X + 1

private def discrP₄ : Polynomial ℚ :=
  58 * X ^ 5 + 20 * X ^ 4 - 61 * X ^ 3 - 48 * X ^ 2 - 7 * X - 1

private def discrP₅ : Polynomial ℚ :=
  231 * X ^ 4 - 68 * X ^ 3 - 305 * X ^ 2 - 33 * X + 74

private def discrP₆ : Polynomial ℚ :=
  1681 * X ^ 3 + 586 * X ^ 2 - 1287 * X - 817

private def discrP₇ : Polynomial ℚ :=
  337 * X ^ 2 + 152 * X - 8

private def discrP₈ : Polynomial ℚ := 47 * X + 33

private def discrP₉ : Polynomial ℚ := 1

private theorem discrP₀_degree : discrP₀.natDegree = 9 := by
  simpa only [discrP₀] using normalizedPolynomial_natDegree

private theorem discrP₁_degree : discrP₁.natDegree = 8 := by
  simp only [discrP₁]
  compute_degree!

private theorem discrP₂_degree : discrP₂.natDegree = 7 := by
  simp only [discrP₂]
  compute_degree!

private theorem discrP₃_degree : discrP₃.natDegree = 6 := by
  simp only [discrP₃]
  compute_degree!

private theorem discrP₄_degree : discrP₄.natDegree = 5 := by
  simp only [discrP₄]
  compute_degree!

private theorem discrP₅_degree : discrP₅.natDegree = 4 := by
  simp only [discrP₅]
  compute_degree!

private theorem discrP₆_degree : discrP₆.natDegree = 3 := by
  simp only [discrP₆]
  compute_degree!

private theorem discrP₇_degree : discrP₇.natDegree = 2 := by
  simp only [discrP₇]
  compute_degree!

private theorem discrP₈_degree : discrP₈.natDegree = 1 := by
  simp only [discrP₈]
  compute_degree!

private theorem discrP₉_degree : discrP₉.natDegree = 0 := by
  simp only [discrP₉, natDegree_one]

private theorem discrP₁_leadingCoeff : discrP₁.leadingCoeff = 9 := by
  rw [← coeff_natDegree, discrP₁_degree]
  norm_num [discrP₁]
  simp only [coeff_X]
  norm_num

private theorem discrP₂_leadingCoeff : discrP₂.leadingCoeff = 8 := by
  rw [← coeff_natDegree, discrP₂_degree]
  norm_num [discrP₂]
  simp only [coeff_X]
  norm_num

private theorem discrP₃_leadingCoeff : discrP₃.leadingCoeff = 3 := by
  rw [← coeff_natDegree, discrP₃_degree]
  norm_num [discrP₃]
  simp only [coeff_X, coeff_one]
  norm_num

private theorem discrP₄_leadingCoeff : discrP₄.leadingCoeff = 58 := by
  rw [← coeff_natDegree, discrP₄_degree]
  norm_num [discrP₄]
  simp only [coeff_X, coeff_one]
  norm_num

private theorem discrP₅_leadingCoeff : discrP₅.leadingCoeff = 231 := by
  rw [← coeff_natDegree, discrP₅_degree]
  norm_num [discrP₅]
  simp only [coeff_X]
  norm_num

private theorem discrP₆_leadingCoeff : discrP₆.leadingCoeff = 1681 := by
  rw [← coeff_natDegree, discrP₆_degree]
  norm_num [discrP₆]
  simp only [coeff_X]
  norm_num

private theorem discrP₇_leadingCoeff : discrP₇.leadingCoeff = 337 := by
  rw [← coeff_natDegree, discrP₇_degree]
  norm_num [discrP₇]
  simp only [coeff_X]
  norm_num

private theorem discrP₈_leadingCoeff : discrP₈.leadingCoeff = 47 := by
  rw [← coeff_natDegree, discrP₈_degree]
  norm_num [discrP₈]

private theorem resultant_step {f g r q : Polynomial ℚ} {c : ℚ} {k : ℕ}
    (hf : f.natDegree = k + 2) (hg : g.natDegree = k + 1)
    (hr : r.natDegree = k) (hq : q.natDegree ≤ 1)
    (hrel : f = C c * r + g * q) :
    f.resultant g =
      g.leadingCoeff ^ 2 * c ^ (k + 1) * g.resultant r := by
  change resultant f g f.natDegree g.natDegree = _
  rw [hf, hg, hrel]
  rw [resultant_add_mul_left (f := C c * r) (g := g) (p := q)
    (m := k + 2) (n := k + 1)]
  · rw [show k + 2 = k + 2 by rfl]
    rw [resultant_add_left_deg (f := C c * r) (g := g)
      (m := k) (n := k + 1) (k := 2)]
    · rw [resultant_C_mul_left, resultant_comm]
      rw [Even.neg_one_pow (⟨k + 1, by omega⟩),
        Even.neg_one_pow (Nat.even_mul_succ_self k)]
      rw [← hg, coeff_natDegree]
      rw [← hr]
      simp only [one_mul]
      ring
    · exact (natDegree_C_mul_le c r).trans_eq hr
  · omega
  · omega

private theorem resultant_step_scaled {f g r q : Polynomial ℚ}
    {c d : ℚ} {k : ℕ}
    (hf : f.natDegree = k + 2) (hg : g.natDegree = k + 1)
    (hr : r.natDegree = k) (hq : q.natDegree ≤ 1)
    (hrel : C d * f = C c * r + g * q) (hd : d ≠ 0) :
    f.resultant g =
      g.leadingCoeff ^ 2 * (c / d) ^ (k + 1) * g.resultant r := by
  have hscaledDegree : (C d * f).natDegree = k + 2 := by
    rw [natDegree_C_mul hd, hf]
  have hstep := resultant_step hscaledDegree hg hr hq hrel
  have hscaleResultant :
      (C d * f).resultant g = d ^ (k + 1) * f.resultant g := by
    change resultant (C d * f) g (C d * f).natDegree g.natDegree = _
    rw [natDegree_C_mul hd, hf, hg, resultant_C_mul_left]
  rw [hscaleResultant] at hstep
  apply mul_left_cancel₀ (pow_ne_zero (k + 1) hd)
  calc
    d ^ (k + 1) * f.resultant g =
        g.leadingCoeff ^ 2 * c ^ (k + 1) * g.resultant r := hstep
    _ = d ^ (k + 1) *
        (g.leadingCoeff ^ 2 * (c / d) ^ (k + 1) *
          g.resultant r) := by
      rw [div_pow]
      field_simp [pow_ne_zero (k + 1) hd]

private theorem discrP₀_resultant_discrP₁ :
    discrP₀.resultant discrP₁ =
      discrP₁.leadingCoeff ^ 2 * ((-3 : ℚ) / 27) ^ 8 *
        discrP₁.resultant discrP₂ := by
  apply resultant_step_scaled
    (q := 3 * X - 1) (c := -3) (d := 27) (k := 7)
  · simpa using discrP₀_degree
  · simpa using discrP₁_degree
  · simpa using discrP₂_degree
  · compute_degree!
  · simp only [discrP₀, discrP₁, discrP₂,
      normalizedPolynomial]
    simp only [map_neg, Polynomial.C_ofNat]
    ring
  · norm_num

private theorem discrP₁_resultant_discrP₂ :
    discrP₁.resultant discrP₂ =
      discrP₂.leadingCoeff ^ 2 * ((27 : ℚ) / 64) ^ 7 *
        discrP₂.resultant discrP₃ := by
  apply resultant_step_scaled
    (q := 72 * X - 3) (c := 27) (d := 64) (k := 6)
  · simpa using discrP₁_degree
  · simpa using discrP₂_degree
  · simpa using discrP₃_degree
  · compute_degree!
  · simp only [discrP₁, discrP₂, discrP₃]
    simp only [Polynomial.C_ofNat]
    ring
  · norm_num

private theorem discrP₂_resultant_discrP₃ :
    discrP₂.resultant discrP₃ =
      discrP₃.leadingCoeff ^ 2 * ((128 : ℚ) / 9) ^ 6 *
        discrP₃.resultant discrP₄ := by
  apply resultant_step_scaled
    (q := 24 * X + 209) (c := 128) (d := 9) (k := 5)
  · simpa using discrP₂_degree
  · simpa using discrP₃_degree
  · simpa using discrP₄_degree
  · compute_degree!
  · simp only [discrP₂, discrP₃, discrP₄]
    simp only [Polynomial.C_ofNat]
    ring
  · norm_num

private theorem discrP₃_resultant_discrP₄ :
    discrP₃.resultant discrP₄ =
      discrP₄.leadingCoeff ^ 2 * ((9 : ℚ) / 1682) ^ 5 *
        discrP₄.resultant discrP₅ := by
  apply resultant_step_scaled
    (q := 87 * X - 1016) (c := 9) (d := 1682) (k := 4)
  · simpa using discrP₃_degree
  · simpa using discrP₄_degree
  · simpa using discrP₅_degree
  · compute_degree!
  · simp only [discrP₃, discrP₄, discrP₅]
    simp only [Polynomial.C_ofNat]
    ring
  · norm_num

private theorem discrP₄_resultant_discrP₅ :
    discrP₄.resultant discrP₅ =
      discrP₅.leadingCoeff ^ 2 * ((841 : ℚ) / 53361) ^ 4 *
        discrP₅.resultant discrP₆ := by
  apply resultant_step_scaled
    (q := 13398 * X + 8564) (c := 841) (d := 53361) (k := 3)
  · simpa using discrP₄_degree
  · simpa using discrP₅_degree
  · simpa using discrP₆_degree
  · compute_degree!
  · simp only [discrP₄, discrP₅, discrP₆]
    simp only [Polynomial.C_ofNat]
    ring
  · norm_num

private theorem discrP₅_resultant_discrP₆ :
    discrP₅.resultant discrP₆ =
      discrP₆.leadingCoeff ^ 2 * ((-640332 : ℚ) / 2825761) ^ 3 *
        discrP₆.resultant discrP₇ := by
  apply resultant_step_scaled
    (q := 388311 * X - 249674) (c := -640332) (d := 2825761)
      (k := 2)
  · simpa using discrP₅_degree
  · simpa using discrP₆_degree
  · simpa using discrP₇_degree
  · compute_degree!
  · simp only [discrP₅, discrP₆, discrP₇]
    simp only [map_neg, Polynomial.C_ofNat]
    norm_num
    ring
  · norm_num

private theorem discrP₆_resultant_discrP₇ :
    discrP₆.resultant discrP₇ =
      discrP₇.leadingCoeff ^ 2 * ((-2825761 : ℚ) / 113569) ^ 2 *
        discrP₇.resultant discrP₈ := by
  apply resultant_step_scaled
    (q := 566497 * X - 58030) (c := -2825761) (d := 113569)
      (k := 1)
  · simpa using discrP₆_degree
  · simpa using discrP₇_degree
  · simpa using discrP₈_degree
  · compute_degree!
  · simp only [discrP₆, discrP₇, discrP₈]
    simp only [map_neg, Polynomial.C_ofNat]
    norm_num
    ring
  · norm_num

private theorem discrP₇_resultant_discrP₈ :
    discrP₇.resultant discrP₈ =
      discrP₈.leadingCoeff ^ 2 * ((113569 : ℚ) / 2209) ^ 1 *
        discrP₈.resultant discrP₉ := by
  apply resultant_step_scaled
    (q := 15839 * X - 3977) (c := 113569) (d := 2209) (k := 0)
  · simpa using discrP₇_degree
  · simpa using discrP₈_degree
  · simpa using discrP₉_degree
  · compute_degree!
  · simp only [discrP₇, discrP₈, discrP₉]
    simp only [Polynomial.C_ofNat]
    norm_num
    ring
  · norm_num

private theorem normalizedPolynomial_derivative :
    normalizedPolynomial.derivative = discrP₁ := by
  simp only [normalizedPolynomial, discrP₁, derivative_add, derivative_sub,
    derivative_mul, derivative_pow, derivative_X, derivative_ofNat,
    Nat.cast_ofNat, mul_one, zero_mul]
  simp only [Polynomial.C_ofNat]
  norm_num
  ring

private theorem discrP₀_resultant_discrP₁_exact :
    discrP₀.resultant discrP₁ = -272097792 := by
  rw [discrP₀_resultant_discrP₁, discrP₁_resultant_discrP₂,
    discrP₂_resultant_discrP₃, discrP₃_resultant_discrP₄,
    discrP₄_resultant_discrP₅, discrP₅_resultant_discrP₆,
    discrP₆_resultant_discrP₇, discrP₇_resultant_discrP₈]
  rw [discrP₁_leadingCoeff, discrP₂_leadingCoeff,
    discrP₃_leadingCoeff, discrP₄_leadingCoeff,
    discrP₅_leadingCoeff, discrP₆_leadingCoeff,
    discrP₇_leadingCoeff, discrP₈_leadingCoeff]
  norm_num [discrP₉, resultant_C_right, discrP₈_degree]

theorem normalizedPolynomial_discr :
    normalizedPolynomial.discr = -272097792 := by
  have hdegree : 0 < normalizedPolynomial.degree :=
    natDegree_pos_iff_degree_pos.mp
      (by rw [normalizedPolynomial_natDegree]; norm_num)
  have hres := Polynomial.resultant_deriv
    (f := normalizedPolynomial) hdegree
  rw [normalizedPolynomial_natDegree,
    normalizedPolynomial_monic.leadingCoeff] at hres
  norm_num at hres
  rw [← hres, normalizedPolynomial_derivative]
  have hexact := discrP₀_resultant_discrP₁_exact
  change resultant discrP₀ discrP₁ discrP₀.natDegree
    discrP₁.natDegree = -272097792 at hexact
  rw [discrP₀_degree, discrP₁_degree] at hexact
  simpa only [discrP₀] using hexact

theorem normalizedPolynomial_discr_neg :
    normalizedPolynomial.discr < 0 := by
  rw [normalizedPolynomial_discr]
  norm_num

private def forwardNumerator : Polynomial ℚ :=
  X ^ 8 - 12 * X ^ 7 - 15 * X ^ 6 + 261 * X ^ 5 -
    243 * X ^ 4 - 1377 * X ^ 3 + 1377 * X ^ 2 - 3402 * X + 2673

def forwardPolynomial : Polynomial ℚ :=
  C (1 / 5346) * forwardNumerator

def inversePolynomial : Polynomial ℚ :=
  -X ^ 6 + 4 * X ^ 5 - 4 * X ^ 4 - 4 * X ^ 3 +
    8 * X ^ 2 - 4

def normalizedElement : M :=
  Polynomial.aeval primitiveElement forwardPolynomial

theorem normalizedElement_formula :
    normalizedElement =
      (1 / 5346 : M) * primitiveElement ^ 8 -
        (2 / 891 : M) * primitiveElement ^ 7 -
        (5 / 1782 : M) * primitiveElement ^ 6 +
        (29 / 594 : M) * primitiveElement ^ 5 -
        (1 / 22 : M) * primitiveElement ^ 4 -
        (17 / 66 : M) * primitiveElement ^ 3 +
        (17 / 66 : M) * primitiveElement ^ 2 -
        (7 / 11 : M) * primitiveElement + (1 / 2 : M) := by
  simp only [normalizedElement, forwardPolynomial, forwardNumerator, map_mul,
    aeval_C, map_add, map_sub, map_pow, map_ofNat, aeval_X]
  rw [map_div₀, map_one, map_ofNat]
  field_simp
  ring

private def primitiveCertificateLeft : Polynomial ℚ :=
  X ^ 18 - 15 * X ^ 17 + 99 * X ^ 16 - 370 * X ^ 15 +
    822 * X ^ 14 - 951 * X ^ 13 - 38 * X ^ 12 + 1860 * X ^ 11 -
    2490 * X ^ 10 + 583 * X ^ 9 + 1911 * X ^ 8 - 2079 * X ^ 7 +
    325 * X ^ 6 + 729 * X ^ 5 - 417 * X ^ 4 - 18 * X ^ 3 +
    48 * X ^ 2 + 1

private def primitiveCertificateRight : Polynomial ℚ :=
  X ^ 27 - 18 * X ^ 26 + 144 * X ^ 25 - 648 * X ^ 24 +
    1632 * X ^ 23 - 1344 * X ^ 22 - 5118 * X ^ 21 +
    18660 * X ^ 20 - 19032 * X ^ 19 - 28109 * X ^ 18 +
    100284 * X ^ 17 - 69132 * X ^ 16 - 139269 * X ^ 15 +
    291906 * X ^ 14 - 44040 * X ^ 13 - 416277 * X ^ 12 +
    389016 * X ^ 11 + 236328 * X ^ 10 - 567261 * X ^ 9 +
    87198 * X ^ 8 + 428580 * X ^ 7 - 241218 * X ^ 6 -
    178008 * X ^ 5 + 178008 * X ^ 4 + 33333 * X ^ 3 -
    66666 * X ^ 2 + 11573

private def inverseCertificate : Polynomial ℚ :=
  X ^ 39 - 29 * X ^ 38 + 393 * X ^ 37 - 3276 * X ^ 36 +
    18538 * X ^ 35 - 73551 * X ^ 34 + 199718 * X ^ 33 -
    316038 * X ^ 32 - 9396 * X ^ 31 + 1492518 * X ^ 30 -
    3811884 * X ^ 29 + 3342246 * X ^ 28 + 5571187 * X ^ 27 -
    20469077 * X ^ 26 + 20282946 * X ^ 25 + 18324779 * X ^ 24 -
    72486147 * X ^ 23 + 59978295 * X ^ 22 + 62314925 * X ^ 21 -
    176704300 * X ^ 20 + 91592559 * X ^ 19 + 166289854 * X ^ 18 -
    278593602 * X ^ 17 + 39708081 * X ^ 16 + 278712309 * X ^ 15 -
    250996431 * X ^ 14 - 79815546 * X ^ 13 + 259471817 * X ^ 12 -
    96550462 * X ^ 11 - 117315852 * X ^ 10 + 114862674 * X ^ 9 +
    6336218 * X ^ 8 - 51676242 * X ^ 7 + 16470556 * X ^ 6 +
    9620757 * X ^ 5 - 6095061 * X ^ 4 - 229751 * X ^ 3 +
    551578 * X ^ 2 + 5346 * X + 2327

private abbrev NormalizedAdjoinRoot := AdjoinRoot normalizedPolynomial

private abbrev normalizedRoot : NormalizedAdjoinRoot :=
  AdjoinRoot.root normalizedPolynomial

private theorem normalizedRoot_root :
    Polynomial.aeval normalizedRoot normalizedPolynomial = 0 := by
  rw [aeval_def, AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.eval₂_root normalizedPolynomial

private theorem primitive_change_identity :
    primitivePolynomial.comp inversePolynomial =
      -primitiveCertificateLeft * primitiveCertificateRight *
        normalizedPolynomial := by
  simp only [primitivePolynomial, inversePolynomial, primitiveCertificateLeft,
    primitiveCertificateRight, normalizedPolynomial, add_comp, sub_comp,
    mul_comp, pow_comp, X_comp, ofNat_comp]
  ring

private theorem inverse_change_identity :
    forwardPolynomial.comp inversePolynomial - X =
      C (1 / 5346) * inverseCertificate * normalizedPolynomial := by
  have hnumerator :
      forwardNumerator.comp inversePolynomial - 5346 * X =
        inverseCertificate * normalizedPolynomial := by
    simp only [forwardNumerator, inversePolynomial, inverseCertificate,
      normalizedPolynomial, add_comp, sub_comp, mul_comp, pow_comp, X_comp,
      ofNat_comp]
    ring
  have hc : C (1 / 5346 : ℚ) * (5346 : Polynomial ℚ) = 1 := by
    change C (1 / 5346 : ℚ) * C (5346 : ℚ) = C (1 : ℚ)
    rw [← C_mul]
    norm_num
  have hscaled := congrArg
    (fun p : Polynomial ℚ ↦ C (1 / 5346) * p) hnumerator
  rw [mul_sub, ← mul_assoc, hc, one_mul] at hscaled
  simpa only [forwardPolynomial, mul_comp, C_comp, mul_assoc] using hscaled

private theorem primitive_of_inverse_root :
    Polynomial.aeval (Polynomial.aeval normalizedRoot inversePolynomial)
      primitivePolynomial = 0 := by
  rw [← Polynomial.aeval_comp, primitive_change_identity]
  simp only [map_mul, normalizedRoot_root, mul_zero]

private theorem forward_of_inverse_root :
    Polynomial.aeval
      (Polynomial.aeval normalizedRoot inversePolynomial) forwardPolynomial =
        normalizedRoot := by
  have h := congrArg (Polynomial.aeval normalizedRoot) inverse_change_identity
  simp only [map_sub, Polynomial.aeval_comp, aeval_X, map_mul, aeval_C,
    normalizedRoot_root, mul_zero] at h
  exact sub_eq_zero.mp h

def primitiveToNormalizedHom :
    AdjoinRoot primitivePolynomial →ₐ[ℚ] AdjoinRoot normalizedPolynomial :=
  AdjoinRoot.liftAlgHom primitivePolynomial
    (Algebra.ofId ℚ (AdjoinRoot normalizedPolynomial))
    (Polynomial.aeval normalizedRoot inversePolynomial) (by
      rw [Algebra.toRingHom_ofId, ← aeval_def]
      exact primitive_of_inverse_root)

@[simp]
theorem primitiveToNormalizedHom_root :
    primitiveToNormalizedHom (AdjoinRoot.root primitivePolynomial) =
      Polynomial.aeval normalizedRoot inversePolynomial := by
  exact AdjoinRoot.liftAlgHom_root primitivePolynomial _ _ _

private theorem primitiveToNormalizedHom_forward :
    primitiveToNormalizedHom
        (Polynomial.aeval (AdjoinRoot.root primitivePolynomial)
          forwardPolynomial) = normalizedRoot := by
  rw [← Polynomial.aeval_algHom_apply, primitiveToNormalizedHom_root]
  exact forward_of_inverse_root

private instance normalizedAdjoinRootNontrivial :
    Nontrivial (AdjoinRoot normalizedPolynomial) := by
  apply AdjoinRoot.nontrivial
  rw [degree_eq_natDegree normalizedPolynomial_monic.ne_zero,
    normalizedPolynomial_natDegree]
  norm_num

private theorem primitiveToNormalizedHom_injective :
    Function.Injective primitiveToNormalizedHom := by
  exact RingHom.injective primitiveToNormalizedHom.toRingHom

private theorem primitiveToNormalizedHom_surjective :
    Function.Surjective primitiveToNormalizedHom := by
  apply (AlgHom.range_eq_top primitiveToNormalizedHom).mp
  rw [← top_le_iff, ← AdjoinRoot.adjoinRoot_eq_top]
  apply Algebra.adjoin_le
  rw [Set.singleton_subset_iff]
  exact (AlgHom.mem_range primitiveToNormalizedHom).2
    ⟨Polynomial.aeval (AdjoinRoot.root primitivePolynomial)
      forwardPolynomial, primitiveToNormalizedHom_forward⟩

def primitiveToNormalizedEquiv :
    AdjoinRoot primitivePolynomial ≃ₐ[ℚ] AdjoinRoot normalizedPolynomial :=
  AlgEquiv.ofBijective primitiveToNormalizedHom
    ⟨primitiveToNormalizedHom_injective,
      primitiveToNormalizedHom_surjective⟩

@[simp]
theorem primitiveToNormalizedEquiv_root :
    primitiveToNormalizedEquiv (AdjoinRoot.root primitivePolynomial) =
      Polynomial.aeval normalizedRoot inversePolynomial := by
  exact primitiveToNormalizedHom_root

private theorem primitiveToNormalizedEquiv_symm_root :
    primitiveToNormalizedEquiv.symm normalizedRoot =
      Polynomial.aeval (AdjoinRoot.root primitivePolynomial)
        forwardPolynomial := by
  apply primitiveToNormalizedEquiv.injective
  rw [primitiveToNormalizedEquiv.apply_symm_apply]
  exact primitiveToNormalizedHom_forward.symm

private def primitivePresentationHom :
    AdjoinRoot primitivePolynomial →ₐ[ℚ] M :=
  AdjoinRoot.liftAlgHom primitivePolynomial (Algebra.ofId ℚ M)
    primitiveElement (by
      rw [Algebra.toRingHom_ofId, ← aeval_def]
      exact primitiveElement_root)

@[simp]
private theorem primitivePresentationHom_root :
    primitivePresentationHom (AdjoinRoot.root primitivePolynomial) =
      primitiveElement := by
  exact AdjoinRoot.liftAlgHom_root primitivePolynomial _ _ _

private theorem primitivePresentationHom_injective :
    Function.Injective primitivePresentationHom := by
  exact RingHom.injective primitivePresentationHom.toRingHom

private theorem primitivePresentationHom_surjective :
    Function.Surjective primitivePresentationHom := by
  apply (AlgHom.range_eq_top primitivePresentationHom).mp
  rw [← top_le_iff, ← primitiveElement_adjoin_eq_top]
  apply Algebra.adjoin_le
  rw [Set.singleton_subset_iff]
  exact (AlgHom.mem_range primitivePresentationHom).2
    ⟨AdjoinRoot.root primitivePolynomial, primitivePresentationHom_root⟩

private def primitivePresentationEquiv :
    AdjoinRoot primitivePolynomial ≃ₐ[ℚ] M :=
  AlgEquiv.ofBijective primitivePresentationHom
    ⟨primitivePresentationHom_injective,
      primitivePresentationHom_surjective⟩

@[simp]
private theorem primitivePresentationEquiv_root :
    primitivePresentationEquiv (AdjoinRoot.root primitivePolynomial) =
      primitiveElement := by
  exact primitivePresentationHom_root

def normalizedAdjoinRootEquiv :
    AdjoinRoot normalizedPolynomial ≃ₐ[ℚ] M :=
  primitiveToNormalizedEquiv.symm.trans primitivePresentationEquiv

@[simp]
theorem normalizedAdjoinRootEquiv_root :
    normalizedAdjoinRootEquiv normalizedRoot = normalizedElement := by
  rw [normalizedAdjoinRootEquiv, AlgEquiv.trans_apply,
    primitiveToNormalizedEquiv_symm_root]
  rw [← Polynomial.aeval_algHom_apply, primitivePresentationEquiv_root]
  rfl

theorem normalizedElement_root :
    Polynomial.aeval normalizedElement normalizedPolynomial = 0 := by
  rw [← normalizedAdjoinRootEquiv_root,
    Polynomial.aeval_algHom_apply, normalizedRoot_root, map_zero]

theorem normalizedElement_reconstruction :
    Polynomial.aeval normalizedElement inversePolynomial =
      primitiveElement := by
  rw [← normalizedAdjoinRootEquiv_root,
    Polynomial.aeval_algHom_apply]
  change primitivePresentationEquiv
      (primitiveToNormalizedEquiv.symm
        (Polynomial.aeval normalizedRoot inversePolynomial)) =
    primitiveElement
  rw [← primitiveToNormalizedEquiv_root,
    primitiveToNormalizedEquiv.symm_apply_apply,
    primitivePresentationEquiv_root]

theorem primitiveElement_mem_normalized_adjoin :
    primitiveElement ∈
      Algebra.adjoin ℚ ({normalizedElement} : Set M) := by
  rw [← normalizedElement_reconstruction]
  exact Polynomial.aeval_mem_adjoin_singleton ℚ normalizedElement

theorem normalizedElement_adjoin_eq_top :
    Algebra.adjoin ℚ ({normalizedElement} : Set M) = ⊤ := by
  apply le_antisymm le_top
  rw [← primitiveElement_adjoin_eq_top]
  exact Algebra.adjoin_le
    (Set.singleton_subset_iff.mpr primitiveElement_mem_normalized_adjoin)

theorem normalizedElement_isIntegral :
    IsIntegral ℚ normalizedElement :=
  ⟨normalizedPolynomial, normalizedPolynomial_monic,
    normalizedElement_root⟩

def normalizedPowerBasis : PowerBasis ℚ M :=
  PowerBasis.ofAdjoinEqTop normalizedElement_isIntegral
    normalizedElement_adjoin_eq_top

@[simp]
theorem normalizedPowerBasis_gen :
    normalizedPowerBasis.gen = normalizedElement := by
  rw [normalizedPowerBasis, PowerBasis.ofAdjoinEqTop_gen]

theorem normalizedElement_minpoly_natDegree :
    (minpoly ℚ normalizedElement).natDegree = 9 := by
  calc
    (minpoly ℚ normalizedElement).natDegree = normalizedPowerBasis.dim := by
      simpa only [normalizedPowerBasis_gen] using
        normalizedPowerBasis.natDegree_minpoly
    _ = Module.finrank ℚ M := normalizedPowerBasis.finrank.symm
    _ = 9 := finrank_M_over_rat

theorem normalizedElement_minpoly :
    minpoly ℚ normalizedElement = normalizedPolynomial := by
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic normalizedElement_isIntegral)
    normalizedPolynomial_monic
    (minpoly.dvd ℚ normalizedElement normalizedElement_root)
    (by rw [normalizedPolynomial_natDegree,
      normalizedElement_minpoly_natDegree])).symm

theorem normalizedPolynomial_irreducible :
    Irreducible normalizedPolynomial := by
  rw [← normalizedElement_minpoly]
  exact minpoly.irreducible normalizedElement_isIntegral

instance normalizedPolynomial_irreducibleFact :
    Fact (Irreducible normalizedPolynomial) :=
  ⟨normalizedPolynomial_irreducible⟩

end

end MazurTorsion.XOneEighteenTwoDivisionSmallDiscriminant
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D50 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D44 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenDyadicLocalImage.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial

namespace MazurTorsion.XOneEighteenDyadicLocalImage

noncomputable section

def cubicPolynomial128 : Polynomial (ZMod 128) :=
  X ^ 3 - 3 * X - 1

abbrev CubicResidue128 := AdjoinRoot cubicPolynomial128

def cubicPolynomial2 : Polynomial (ZMod 2) :=
  X ^ 3 - 3 * X - 1

abbrev CubicResidue2 := AdjoinRoot cubicPolynomial2

private theorem cubicPolynomial128_monic : cubicPolynomial128.Monic := by
  simp only [cubicPolynomial128]
  monicity <;> norm_num

private theorem cubicPolynomial128_natDegree :
    cubicPolynomial128.natDegree = 3 := by
  simp only [cubicPolynomial128]
  compute_degree!

private theorem cubicPolynomial2_monic : cubicPolynomial2.Monic := by
  simp only [cubicPolynomial2]
  monicity <;> norm_num

private theorem cubicPolynomial2_irreducible :
    Irreducible cubicPolynomial2 := by
  have hdegree : cubicPolynomial2.natDegree = 3 := by
    simp only [cubicPolynomial2]
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (p := cubicPolynomial2) ?_ ?_
  · rw [hdegree]
    norm_num
  · intro z
    unfold Polynomial.IsRoot
    simp only [cubicPolynomial2, eval_sub, eval_pow, eval_X,
      eval_mul, eval_ofNat, eval_one]
    fin_cases z <;> decide

private instance cubicPolynomial2_irreducibleFact :
    Fact (Irreducible cubicPolynomial2) :=
  ⟨cubicPolynomial2_irreducible⟩

private def reduceBase : ZMod 128 →+* ZMod 2 :=
  ZMod.castHom (by norm_num : 2 ∣ 128) (ZMod 2)

private theorem cubicPolynomial_map_reduceBase :
    cubicPolynomial128.map reduceBase = cubicPolynomial2 := by
  norm_num [cubicPolynomial128, cubicPolynomial2, reduceBase]

def reduce : CubicResidue128 →+* CubicResidue2 :=
  AdjoinRoot.map reduceBase cubicPolynomial128 cubicPolynomial2
    (by rw [cubicPolynomial_map_reduceBase])

@[simp]
private theorem reduce_mk (p : Polynomial (ZMod 128)) :
    reduce (AdjoinRoot.mk cubicPolynomial128 p) =
      AdjoinRoot.mk cubicPolynomial2 (p.map reduceBase) := by
  exact AdjoinRoot.map_mk _ _ _

private theorem reduce_surjective : Function.Surjective reduce := by
  intro z
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨q, hq⟩ := Polynomial.map_surjective reduceBase
    (ZMod.castHom_surjective (by norm_num : 2 ∣ 128)) p
  refine ⟨AdjoinRoot.mk cubicPolynomial128 q, ?_⟩
  rw [reduce_mk, hq]

private theorem base_eq_two_mul_of_reduce_eq_zero :
    ∀ a : ZMod 128, reduceBase a = 0 → ∃ b : ZMod 128, a = 2 * b := by
  decide +kernel

private theorem eq_two_mul_of_reduce_eq_zero
    (z : CubicResidue128) (hz : reduce z = 0) :
    ∃ w : CubicResidue128, z = 2 * w := by
  classical
  induction z using AdjoinRoot.induction_on with
  | ih q =>
      let r := q %ₘ cubicPolynomial128
      have hredq :
          AdjoinRoot.mk cubicPolynomial2 (q.map reduceBase) = 0 := by
        simpa only [reduce_mk] using hz
      have hdvd : cubicPolynomial2 ∣ q.map reduceBase :=
        AdjoinRoot.mk_eq_zero.mp hredq
      have hrmap : r.map reduceBase = 0 := by
        dsimp only [r]
        rw [Polynomial.map_modByMonic reduceBase cubicPolynomial128_monic,
          cubicPolynomial_map_reduceBase]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd
          cubicPolynomial2_monic).2 hdvd
      have hcoeff (n : ℕ) : reduceBase (r.coeff n) = 0 := by
        have h := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff n) hrmap
        simpa only [coeff_map, coeff_zero] using h
      choose b hb using fun n ↦
        base_eq_two_mul_of_reduce_eq_zero (r.coeff n) (hcoeff n)
      let s : Polynomial (ZMod 128) :=
        ∑ n ∈ r.support, C (b n) * X ^ n
      have hrs : r = C 2 * s := by
        rw [Polynomial.as_sum_support_C_mul_X_pow r]
        simp only [s, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        rw [hb n, map_mul]
        ring
      refine ⟨AdjoinRoot.mk cubicPolynomial128 s, ?_⟩
      calc
        AdjoinRoot.mk cubicPolynomial128 q =
            AdjoinRoot.mk cubicPolynomial128 r := by
              symm
              simpa only [r, AdjoinRoot.modByMonicHom_mk] using
                AdjoinRoot.mk_leftInverse cubicPolynomial128_monic
                  (AdjoinRoot.mk cubicPolynomial128 q)
        _ = AdjoinRoot.mk cubicPolynomial128 (C 2 * s) := by rw [← hrs]
        _ = 2 * AdjoinRoot.mk cubicPolynomial128 s := by
          simp only [map_mul, AdjoinRoot.mk_C]
          rw [map_ofNat]

private theorem algebraMap_ne_zero {a : ZMod 128} (ha : a ≠ 0) :
    algebraMap (ZMod 128) CubicResidue128 a ≠ 0 := by
  rw [AdjoinRoot.algebraMap_eq]
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt cubicPolynomial128_monic
  · simpa only [C_ne_zero]
  · simp only [natDegree_C, cubicPolynomial128_natDegree]
    norm_num

private theorem isUnit_of_reduce_ne_zero {z : CubicResidue128}
    (hz : reduce z ≠ 0) : IsUnit z := by
  obtain ⟨w, hw⟩ := reduce_surjective ((reduce z)⁻¹ : CubicResidue2)
  have hker : reduce (1 - z * w) = 0 := by
    rw [map_sub, map_one, map_mul, hw]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ hz).symm
  obtain ⟨q, hq⟩ := eq_two_mul_of_reduce_eq_zero (1 - z * w) hker
  have hnil : IsNilpotent (1 - z * w) := by
    refine ⟨7, ?_⟩
    rw [hq]
    calc
      (2 * q) ^ 7 = 128 * q ^ 7 := by ring
      _ = 0 := by
        rw [← map_ofNat (algebraMap (ZMod 128) CubicResidue128) 128]
        have h128 : (128 : ZMod 128) = 0 := by decide
        rw [h128, map_zero, zero_mul]
  have hzw : IsUnit (z * w) := by
    simpa only [sub_sub_cancel] using hnil.isUnit_one_sub
  exact (IsUnit.mul_iff.mp hzw).1

private theorem isUnit_or_eq_two_mul (z : CubicResidue128) :
    IsUnit z ∨ ∃ w : CubicResidue128, z = 2 * w := by
  by_cases hz : reduce z = 0
  · exact Or.inr (eq_two_mul_of_reduce_eq_zero z hz)
  · exact Or.inl (isUnit_of_reduce_ne_zero hz)

private theorem scalar_four_ne_zero : (4 : CubicResidue128) ≠ 0 := by
  rw [← map_ofNat (algebraMap (ZMod 128) CubicResidue128) 4]
  exact algebraMap_ne_zero (by decide)

private theorem scalar_eight_ne_zero : (8 : CubicResidue128) ≠ 0 := by
  rw [← map_ofNat (algebraMap (ZMod 128) CubicResidue128) 8]
  exact algebraMap_ne_zero (by decide)

private theorem scalar_sixteen_ne_zero : (16 : CubicResidue128) ≠ 0 := by
  rw [← map_ofNat (algebraMap (ZMod 128) CubicResidue128) 16]
  exact algebraMap_ne_zero (by decide)

private theorem scalar_thirtytwo_ne_zero : (32 : CubicResidue128) ≠ 0 := by
  rw [← map_ofNat (algebraMap (ZMod 128) CubicResidue128) 32]
  exact algebraMap_ne_zero (by decide)

private theorem scalar_sixtyfour_ne_zero : (64 : CubicResidue128) ≠ 0 := by
  rw [← map_ofNat (algebraMap (ZMod 128) CubicResidue128) 64]
  exact algebraMap_ne_zero (by decide)

private theorem eq_zero_of_mul_unit_eq_zero {a u : CubicResidue128}
    (hu : IsUnit u) (h : a * u = 0) : a = 0 := by
  obtain ⟨U, rfl⟩ := hu
  calc
    a = (a * (U : CubicResidue128)) *
        (↑(U⁻¹) : CubicResidue128) := by simp
    _ = 0 := by rw [h, zero_mul]

private theorem not_isUnit_of_mul_eq_zero {a u : CubicResidue128}
    (ha : a ≠ 0) (h : a * u = 0) : ¬ IsUnit u := by
  intro hu
  exact ha (eq_zero_of_mul_unit_eq_zero hu h)

private theorem eq_thirtytwo_mul_of_four_mul_eq_zero
    (z : CubicResidue128) (hz : 4 * z = 0) :
    ∃ w : CubicResidue128, z = 32 * w := by
  have hnz : ¬ IsUnit z :=
    not_isUnit_of_mul_eq_zero scalar_four_ne_zero hz
  obtain ⟨z₁, hz₁⟩ := (isUnit_or_eq_two_mul z).resolve_left hnz
  have h₁ : 8 * z₁ = 0 := by rw [hz₁] at hz; linear_combination hz
  have hnz₁ : ¬ IsUnit z₁ :=
    not_isUnit_of_mul_eq_zero scalar_eight_ne_zero h₁
  obtain ⟨z₂, hz₂⟩ := (isUnit_or_eq_two_mul z₁).resolve_left hnz₁
  have h₂ : 16 * z₂ = 0 := by rw [hz₂] at h₁; linear_combination h₁
  have hnz₂ : ¬ IsUnit z₂ :=
    not_isUnit_of_mul_eq_zero scalar_sixteen_ne_zero h₂
  obtain ⟨z₃, hz₃⟩ := (isUnit_or_eq_two_mul z₂).resolve_left hnz₂
  have h₃ : 32 * z₃ = 0 := by rw [hz₃] at h₂; linear_combination h₂
  have hnz₃ : ¬ IsUnit z₃ :=
    not_isUnit_of_mul_eq_zero scalar_thirtytwo_ne_zero h₃
  obtain ⟨z₄, hz₄⟩ := (isUnit_or_eq_two_mul z₃).resolve_left hnz₃
  have h₄ : 64 * z₄ = 0 := by rw [hz₄] at h₃; linear_combination h₃
  have hnz₄ : ¬ IsUnit z₄ :=
    not_isUnit_of_mul_eq_zero scalar_sixtyfour_ne_zero h₄
  obtain ⟨z₅, hz₅⟩ := (isUnit_or_eq_two_mul z₄).resolve_left hnz₄
  refine ⟨z₅, ?_⟩
  rw [hz₁, hz₂, hz₃, hz₄, hz₅]
  ring

private theorem eq_eight_mul_of_sixteen_mul_eq_zero
    (z : CubicResidue128) (hz : 16 * z = 0) :
    ∃ w : CubicResidue128, z = 8 * w := by
  have hnz : ¬ IsUnit z :=
    not_isUnit_of_mul_eq_zero scalar_sixteen_ne_zero hz
  obtain ⟨z₁, hz₁⟩ := (isUnit_or_eq_two_mul z).resolve_left hnz
  have h₁ : 32 * z₁ = 0 := by rw [hz₁] at hz; linear_combination hz
  have hnz₁ : ¬ IsUnit z₁ :=
    not_isUnit_of_mul_eq_zero scalar_thirtytwo_ne_zero h₁
  obtain ⟨z₂, hz₂⟩ := (isUnit_or_eq_two_mul z₁).resolve_left hnz₁
  have h₂ : 64 * z₂ = 0 := by rw [hz₂] at h₁; linear_combination h₁
  have hnz₂ : ¬ IsUnit z₂ :=
    not_isUnit_of_mul_eq_zero scalar_sixtyfour_ne_zero h₂
  obtain ⟨z₃, hz₃⟩ := (isUnit_or_eq_two_mul z₂).resolve_left hnz₂
  refine ⟨z₃, ?_⟩
  rw [hz₁, hz₂, hz₃]
  ring

private theorem scalar_one_twenty_eight_eq_zero :
    (128 : CubicResidue128) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 128) CubicResidue128) 128]
  have h128 : (128 : ZMod 128) = 0 := by decide
  rw [h128, map_zero]

private theorem reduce_ne_zero_of_isUnit {z : CubicResidue128}
    (hz : IsUnit z) : reduce z ≠ 0 :=
  (hz.map reduce).ne_zero

private theorem reduce_two_eq_zero :
    reduce (2 : CubicResidue128) = 0 := by
  rw [map_ofNat]
  rw [← map_ofNat (algebraMap (ZMod 2) CubicResidue2) 2]
  have htwo : (2 : ZMod 2) = 0 := by decide
  rw [htwo, map_zero]

private theorem reduce_four_eq_zero :
    reduce (4 : CubicResidue128) = 0 := by
  rw [show (4 : CubicResidue128) = 2 * 2 by ring, map_mul,
    reduce_two_eq_zero, zero_mul]

private theorem reduce_eight_eq_zero :
    reduce (8 : CubicResidue128) = 0 := by
  rw [show (8 : CubicResidue128) = 2 * 4 by ring, map_mul,
    reduce_two_eq_zero, zero_mul]

private theorem reduce_thirtytwo_eq_zero :
    reduce (32 : CubicResidue128) = 0 := by
  rw [show (32 : CubicResidue128) = 2 * 16 by ring, map_mul,
    reduce_two_eq_zero, zero_mul]

private theorem isSquare_of_eq_sq_add_eight_mul
    {x z a : CubicResidue128} (hz : IsUnit z)
    (hx : x = z ^ 2 + 8 * a) : IsSquare x := by
  let u₀ : CubicResidue128 := ↑(hz.unit⁻¹)
  have hzu₀ : z * u₀ = 1 := by
    dsimp only [u₀]
    calc
      z * (↑(hz.unit⁻¹) : CubicResidue128) =
          (↑hz.unit : CubicResidue128) *
            (↑(hz.unit⁻¹) : CubicResidue128) := by
              rw [hz.unit_spec]
      _ = 1 := by simp
  let z₁ : CubicResidue128 := z + 4 * a * u₀
  let a₁ : CubicResidue128 := -(a ^ 2 * u₀ ^ 2)
  have hx₁ : x = z₁ ^ 2 + 16 * a₁ := by
    rw [hx]
    dsimp only [z₁, a₁]
    linear_combination -8 * a * hzu₀
  have hz₁ : IsUnit z₁ := by
    apply isUnit_of_reduce_ne_zero
    have hzred := reduce_ne_zero_of_isUnit hz
    dsimp only [z₁]
    simpa only [map_add, map_mul, reduce_four_eq_zero, zero_mul,
      zero_add, add_zero] using hzred
  let u₁ : CubicResidue128 := ↑(hz₁.unit⁻¹)
  have hz₁u₁ : z₁ * u₁ = 1 := by
    dsimp only [u₁]
    calc
      z₁ * (↑(hz₁.unit⁻¹) : CubicResidue128) =
          (↑hz₁.unit : CubicResidue128) *
            (↑(hz₁.unit⁻¹) : CubicResidue128) := by
              rw [hz₁.unit_spec]
      _ = 1 := by simp
  let z₂ : CubicResidue128 := z₁ + 8 * a₁ * u₁
  let a₂ : CubicResidue128 := -(a₁ ^ 2 * u₁ ^ 2)
  have hx₂ : x = z₂ ^ 2 + 64 * a₂ := by
    rw [hx₁]
    dsimp only [z₂, a₂]
    linear_combination -16 * a₁ * hz₁u₁
  have hz₂ : IsUnit z₂ := by
    apply isUnit_of_reduce_ne_zero
    have hz₁red := reduce_ne_zero_of_isUnit hz₁
    dsimp only [z₂]
    simpa only [map_add, map_mul, reduce_eight_eq_zero, zero_mul,
      zero_add, add_zero] using hz₁red
  let u₂ : CubicResidue128 := ↑(hz₂.unit⁻¹)
  have hz₂u₂ : z₂ * u₂ = 1 := by
    dsimp only [u₂]
    calc
      z₂ * (↑(hz₂.unit⁻¹) : CubicResidue128) =
          (↑hz₂.unit : CubicResidue128) *
            (↑(hz₂.unit⁻¹) : CubicResidue128) := by
              rw [hz₂.unit_spec]
      _ = 1 := by simp
  let z₃ : CubicResidue128 := z₂ + 32 * a₂ * u₂
  have hx₃ : x = z₃ ^ 2 := by
    rw [hx₂]
    dsimp only [z₃]
    linear_combination -64 * a₂ * hz₂u₂ -
      8 * a₂ ^ 2 * u₂ ^ 2 * scalar_one_twenty_eight_eq_zero
  exact ⟨z₃, by simpa only [pow_two] using hx₃⟩

private theorem quadratic_factor_eq_square (x : CubicResidue128) :
    x ^ 2 + 62 * x + 65 = (x + 31) ^ 2 := by
  linear_combination -7 * scalar_one_twenty_eight_eq_zero

private theorem eq_two_mul_of_sq_eq_mul_sq_of_eq_two_mul
    {x y t u : CubicResidue128} (hcurve : y ^ 2 = x * t ^ 2)
    (ht : t = 2 * u) :
    ∃ v : CubicResidue128, y = 2 * v := by
  have htred : reduce t = 0 := by
    rw [ht, map_mul, reduce_two_eq_zero, zero_mul]
  have hyredsq : reduce y ^ 2 = 0 := by
    rw [← map_pow, hcurve, map_mul, map_pow, htred]
    ring
  have hyred : reduce y = 0 := sq_eq_zero_iff.mp hyredsq
  exact eq_two_mul_of_reduce_eq_zero y hyred

private theorem isUnit_of_add_thirtyone_eq_two_mul
    {x u : CubicResidue128} (hx : x + 31 = 2 * u) :
    IsUnit x := by
  apply isUnit_of_reduce_ne_zero
  intro hxred
  have hred := congrArg reduce hx
  rw [map_add, hxred, map_mul, reduce_two_eq_zero, zero_mul] at hred
  have hthirtyone : reduce (31 : CubicResidue128) = 1 := by
    rw [show (31 : CubicResidue128) = 1 + 2 * 15 by ring,
      map_add, map_one, map_mul, reduce_two_eq_zero, zero_mul, add_zero]
  rw [hthirtyone, zero_add] at hred
  exact one_ne_zero hred

private theorem isSquare_of_unit_scaled_congruence
    {x v u a : CubicResidue128} (hx : IsUnit x) (hu : IsUnit u)
    (hcong : v ^ 2 - x * u ^ 2 = 8 * a) :
    IsSquare x := by
  let uInv : CubicResidue128 := ↑(hu.unit⁻¹)
  have huuInv : u * uInv = 1 := by
    dsimp only [uInv]
    calc
      u * (↑(hu.unit⁻¹) : CubicResidue128) =
          (↑hu.unit : CubicResidue128) *
            (↑(hu.unit⁻¹) : CubicResidue128) := by
              rw [hu.unit_spec]
      _ = 1 := by simp
  let z : CubicResidue128 := v * uInv
  let b : CubicResidue128 := -(a * uInv ^ 2)
  have hxz : x = z ^ 2 + 8 * b := by
    dsimp only [z, b]
    linear_combination -uInv ^ 2 * hcong -
      x * (u * uInv + 1) * huuInv
  have hz : IsUnit z := by
    apply isUnit_of_reduce_ne_zero
    intro hzred
    have hxred := reduce_ne_zero_of_isUnit hx
    apply hxred
    have hred := congrArg reduce hxz
    rw [map_add, map_pow, hzred, zero_pow (by norm_num : 2 ≠ 0),
      map_mul, reduce_eight_eq_zero, zero_mul, add_zero] at hred
    exact hred
  exact isSquare_of_eq_sq_add_eight_mul hz hxz

private theorem isSquare_of_shift_valuation_one
    {x y u : CubicResidue128}
    (hcurve : y ^ 2 = x * (x + 31) ^ 2)
    (hshift : x + 31 = 2 * u) (hu : IsUnit u) :
    IsSquare x := by
  obtain ⟨v, hv⟩ :=
    eq_two_mul_of_sq_eq_mul_sq_of_eq_two_mul hcurve hshift
  have hfour : 4 * (v ^ 2 - x * u ^ 2) = 0 := by
    rw [hv, hshift] at hcurve
    linear_combination hcurve
  obtain ⟨a, ha⟩ :=
    eq_thirtytwo_mul_of_four_mul_eq_zero
      (v ^ 2 - x * u ^ 2) hfour
  have ha8 : v ^ 2 - x * u ^ 2 = 8 * (4 * a) := by
    rw [ha]
    ring
  exact isSquare_of_unit_scaled_congruence
    (isUnit_of_add_thirtyone_eq_two_mul hshift) hu ha8

private theorem isSquare_of_shift_valuation_two
    {x y u : CubicResidue128}
    (hcurve : y ^ 2 = x * (x + 31) ^ 2)
    (hshift : x + 31 = 4 * u) (hu : IsUnit u) :
    IsSquare x := by
  have hshift2 : x + 31 = 2 * (2 * u) := by rw [hshift]; ring
  obtain ⟨y₁, hy₁⟩ :=
    eq_two_mul_of_sq_eq_mul_sq_of_eq_two_mul hcurve hshift2
  have hfour : 4 * (y₁ ^ 2 - 4 * x * u ^ 2) = 0 := by
    rw [hy₁, hshift] at hcurve
    linear_combination hcurve
  obtain ⟨a₁, ha₁⟩ :=
    eq_thirtytwo_mul_of_four_mul_eq_zero
      (y₁ ^ 2 - 4 * x * u ^ 2) hfour
  have hy₁redsq : reduce y₁ ^ 2 = 0 := by
    have hred := congrArg reduce ha₁
    simpa only [map_sub, map_pow, map_mul, reduce_four_eq_zero,
      reduce_thirtytwo_eq_zero, zero_mul, sub_zero] using hred
  have hy₁red : reduce y₁ = 0 := sq_eq_zero_iff.mp hy₁redsq
  obtain ⟨v, hv⟩ := eq_two_mul_of_reduce_eq_zero y₁ hy₁red
  have hsixteen : 16 * (v ^ 2 - x * u ^ 2) = 0 := by
    rw [hy₁, hv, hshift] at hcurve
    linear_combination hcurve
  obtain ⟨a, ha⟩ :=
    eq_eight_mul_of_sixteen_mul_eq_zero
      (v ^ 2 - x * u ^ 2) hsixteen
  exact isSquare_of_unit_scaled_congruence
    (isUnit_of_add_thirtyone_eq_two_mul hshift2) hu ha

private theorem isSquare_of_shift_divisible_by_eight
    {x u : CubicResidue128} (hshift : x + 31 = 8 * u) :
    IsSquare x := by
  have hx : x = (1 : CubicResidue128) ^ 2 + 8 * (u - 4) := by
    linear_combination hshift
  exact isSquare_of_eq_sq_add_eight_mul isUnit_one hx

theorem integral_cubic_mod128 :
    ∀ X Y : CubicResidue128,
      Y ^ 2 = X * (X ^ 2 + 62 * X + 65) → IsSquare X := by
  intro x y hcurve
  have hcurve' : y ^ 2 = x * (x + 31) ^ 2 := by
    rw [← quadratic_factor_eq_square]
    exact hcurve
  rcases isUnit_or_eq_two_mul (x + 31) with hunit | ⟨u, hshift⟩
  · let uInv : CubicResidue128 := ↑(hunit.unit⁻¹)
    have huuInv : (x + 31) * uInv = 1 := by
      dsimp only [uInv]
      calc
        (x + 31) * (↑(hunit.unit⁻¹) : CubicResidue128) =
            (↑hunit.unit : CubicResidue128) *
              (↑(hunit.unit⁻¹) : CubicResidue128) := by
                rw [hunit.unit_spec]
        _ = 1 := by simp
    refine ⟨y * uInv, ?_⟩
    have hroot : x = (y * uInv) ^ 2 := by
      linear_combination -uInv ^ 2 * hcurve' -
        x * ((x + 31) * uInv + 1) * huuInv
    simpa only [pow_two] using hroot
  · rcases isUnit_or_eq_two_mul u with hu | ⟨u₂, hu₂⟩
    · exact isSquare_of_shift_valuation_one hcurve' hshift hu
    · have hshift4 : x + 31 = 4 * u₂ := by rw [hshift, hu₂]; ring
      rcases isUnit_or_eq_two_mul u₂ with hu₂unit | ⟨u₃, hu₃⟩
      · exact isSquare_of_shift_valuation_two hcurve' hshift4 hu₂unit
      · exact isSquare_of_shift_divisible_by_eight (by
          rw [hshift4, hu₃]
          ring)

theorem integral_cubic_mod128_exists
    (X Y : CubicResidue128)
    (hcurve : Y ^ 2 = X * (X ^ 2 + 62 * X + 65)) :
    ∃ Z : CubicResidue128, Z ^ 2 = X := by
  obtain ⟨Z, hZ⟩ := integral_cubic_mod128 X Y hcurve
  exact ⟨Z, by simpa only [pow_two] using hZ.symm⟩

theorem square_reduction_of_normalized_curve
    {R : Type*} [CommRing R] (reduction : R →+* CubicResidue128)
    {X Y : R} (hcurve : Y ^ 2 = X * (X ^ 2 + 62 * X + 65)) :
    IsSquare (reduction X) := by
  apply integral_cubic_mod128 (reduction X) (reduction Y)
  simpa only [map_pow, map_mul, map_add, map_ofNat] using
    congrArg reduction hcurve

end

end MazurTorsion.XOneEighteenDyadicLocalImage
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D44 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D84 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenQuotientReductionAtSeventeen.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial WeierstrassCurve
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.XOneEighteenQuotientReductionAtSeventeen

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField Ideal RingOfIntegers UniqueFactorizationMonoid
open MazurTorsion.XOneEighteenRealCubicQuotient
open MazurTorsion.XOneEighteenQuotientFiniteClassification
open MazurTorsion.XOneEighteenQuotientMod17
open MazurTorsion.XOneEighteenTwoDivisionSmallPrimes

private instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

def coefficientLinearFactorInt : Polynomial ℤ := X - C 3

def coefficientLinearFactor : Polynomial (ZMod 17) := X - C 3

theorem coefficientLinearFactorInt_map :
    coefficientLinearFactorInt.map (Int.castRingHom (ZMod 17)) =
      coefficientLinearFactor := by
  simp only [coefficientLinearFactorInt, coefficientLinearFactor,
    Polynomial.map_sub, Polynomial.map_X]
  rw [Polynomial.map_C]
  norm_num

private theorem coefficient_not_dvd_exponent_seventeen :
    ¬ 17 ∣ NumberField.RingOfIntegers.exponent coefficientInteger := by
  rw [RingOfIntegers.not_dvd_exponent_iff]
  have hspan : Ideal.span {(81 : ℤ)} ≤
      Ideal.comap (algebraMap ℤ (𝓞 K))
        (conductor ℤ coefficientInteger) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact coefficient_discriminant_mem_conductor
  exact ((Ideal.isCoprime_span_singleton_iff (81 : ℤ) 17).mpr
    (by norm_num)).codisjoint.mono_left hspan

theorem coefficientLinearFactor_mem_monicFactors :
    coefficientLinearFactor ∈
      RingOfIntegers.monicFactorsMod coefficientInteger 17 := by
  change coefficientLinearFactor ∈
    (normalizedFactors
      ((minpoly ℤ coefficientInteger).map
        (Int.castRingHom (ZMod 17)))).toFinset
  rw [Multiset.mem_toFinset, coefficientInteger_minpoly,
    coefficientPolynomialInt_map_zmod]
  apply (Polynomial.mem_normalizedFactors_iff (by
    have hmonic : (coefficientPolynomialMod 17).Monic := by
      simp only [coefficientPolynomialMod]
      monicity <;> norm_num
    exact hmonic.ne_zero)).2
  refine ⟨irreducible_X_sub_C 3, monic_X_sub_C 3, ?_⟩
  rw [coefficientLinearFactor, Polynomial.dvd_iff_isRoot]
  unfold Polynomial.IsRoot
  simp only [coefficientPolynomialMod, eval_sub, eval_pow, eval_X,
    eval_mul, eval_ofNat, eval_one]
  decide

theorem coefficientLinearFactorInt_mem_monicFactors :
    coefficientLinearFactorInt.map (Int.castRingHom (ZMod 17)) ∈
      RingOfIntegers.monicFactorsMod coefficientInteger 17 := by
  rw [coefficientLinearFactorInt_map]
  exact coefficientLinearFactor_mem_monicFactors

def coefficientPrimeSeventeenIdeal : Ideal (𝓞 K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      coefficient_not_dvd_exponent_seventeen).symm
    ⟨coefficientLinearFactorInt.map (Int.castRingHom (ZMod 17)),
      coefficientLinearFactorInt_mem_monicFactors⟩

theorem coefficientPrimeSeventeen_mem_primesOver :
    coefficientPrimeSeventeenIdeal ∈
      Ideal.primesOver (Ideal.span {(17 : ℤ)}) (𝓞 K) :=
  ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
      coefficient_not_dvd_exponent_seventeen).symm
    ⟨coefficientLinearFactorInt.map (Int.castRingHom (ZMod 17)),
      coefficientLinearFactorInt_mem_monicFactors⟩).property

private instance coefficientPrimeSeventeenIdeal_isPrime :
    coefficientPrimeSeventeenIdeal.IsPrime :=
  coefficientPrimeSeventeen_mem_primesOver.1

private instance coefficientPrimeSeventeenIdeal_liesOver :
    coefficientPrimeSeventeenIdeal.LiesOver
      (Ideal.span {(17 : ℤ)}) :=
  coefficientPrimeSeventeen_mem_primesOver.2

def coefficientPrimeSeventeen : HeightOneSpectrum (𝓞 K) :=
  .ofPrime (Ideal.prime_of_mem_primesOver
    (by norm_num) coefficientPrimeSeventeen_mem_primesOver)

@[simp] theorem coefficientPrimeSeventeen_asIdeal :
    coefficientPrimeSeventeen.asIdeal = coefficientPrimeSeventeenIdeal :=
  rfl

theorem coefficientPrimeSeventeenIdeal_eq_span :
    coefficientPrimeSeventeenIdeal =
      Ideal.span {(17 : 𝓞 K),
        Polynomial.aeval coefficientInteger coefficientLinearFactorInt} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    coefficient_not_dvd_exponent_seventeen
    coefficientLinearFactorInt_mem_monicFactors

noncomputable def residueSeventeenRingEquiv :
    (𝓞 K ⧸ coefficientPrimeSeventeen.asIdeal) ≃+* ZMod 17 :=
  (Ideal.quotEquivOfEq coefficientPrimeSeventeen_asIdeal).trans <|
    (Ideal.quotEquivOfEq coefficientPrimeSeventeenIdeal_eq_span).trans <|
      (RingOfIntegers.ZModXQuotSpanEquivQuotSpanPair
          coefficient_not_dvd_exponent_seventeen
          coefficientLinearFactorInt_mem_monicFactors).symm.trans <|
        (Ideal.quotEquivOfEq (congrArg (fun f ↦ Ideal.span {f})
          coefficientLinearFactorInt_map)).trans <|
          (Polynomial.quotientSpanXSubCAlgEquiv
            (3 : ZMod 17)).toRingEquiv

noncomputable def residueSeventeenAlgEquiv :
    (𝓞 K ⧸ coefficientPrimeSeventeen.asIdeal) ≃ₐ[ℤ] ZMod 17 :=
  AlgEquiv.ofRingEquiv (f := residueSeventeenRingEquiv) fun z ↦ by
    exact map_intCast residueSeventeenRingEquiv z

theorem residueSeventeen_coefficientInteger :
    residueSeventeenAlgEquiv
        (Ideal.Quotient.mk coefficientPrimeSeventeen.asIdeal
          coefficientInteger) = 3 := by
  have hgenerator :
      Polynomial.aeval coefficientInteger coefficientLinearFactorInt ∈
        coefficientPrimeSeventeenIdeal := by
    rw [coefficientPrimeSeventeenIdeal_eq_span]
    exact Ideal.subset_span (by simp)
  have hsub : coefficientInteger - 3 ∈
      coefficientPrimeSeventeen.asIdeal := by
    rw [coefficientPrimeSeventeen_asIdeal]
    simpa only [coefficientLinearFactorInt, aeval_sub, aeval_X,
      aeval_C, map_ofNat] using hgenerator
  have hquot :
      Ideal.Quotient.mk coefficientPrimeSeventeen.asIdeal
          coefficientInteger =
        Ideal.Quotient.mk coefficientPrimeSeventeen.asIdeal 3 := by
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact hsub
  rw [hquot]
  exact map_ofNat residueSeventeenAlgEquiv 3

noncomputable instance coefficientResidueSeventeen_decidableEq :
    DecidableEq (𝓞 K ⧸ coefficientPrimeSeventeen.asIdeal) :=
  residueSeventeenAlgEquiv.toEquiv.decidableEq

private theorem coefficientPolynomialMod_seventeen_ne_zero :
    coefficientPolynomialMod 17 ≠ 0 := by
  have hmonic : (coefficientPolynomialMod 17).Monic := by
    simp only [coefficientPolynomialMod]
    monicity <;> norm_num
  exact hmonic.ne_zero

theorem coefficientLinearFactor_multiplicity :
    multiplicity coefficientLinearFactor (coefficientPolynomialMod 17) = 1 := by
  have hroot : Polynomial.IsRoot (coefficientPolynomialMod 17) (3 : ZMod 17) := by
    unfold Polynomial.IsRoot
    simp only [coefficientPolynomialMod, eval_sub, eval_pow, eval_X,
      eval_mul, eval_ofNat, eval_one]
    decide
  have hderivative :
      ¬ Polynomial.IsRoot (derivative (coefficientPolynomialMod 17))
        (3 : ZMod 17) := by
    norm_num [Polynomial.IsRoot, coefficientPolynomialMod,
      derivative_sub, derivative_pow, derivative_X, derivative_mul,
      derivative_ofNat, derivative_one]
    decide
  have hpos :
      0 < (coefficientPolynomialMod 17).rootMultiplicity (3 : ZMod 17) :=
    (Polynomial.rootMultiplicity_pos coefficientPolynomialMod_seventeen_ne_zero).2 hroot
  have hle :
      (coefficientPolynomialMod 17).rootMultiplicity (3 : ZMod 17) ≤ 1 := by
    by_contra h
    have hgt : 1 <
        (coefficientPolynomialMod 17).rootMultiplicity (3 : ZMod 17) := by
      omega
    exact hderivative
      ((Polynomial.one_lt_rootMultiplicity_iff_isRoot
        coefficientPolynomialMod_seventeen_ne_zero).mp hgt).2
  have hrootMultiplicity :
      (coefficientPolynomialMod 17).rootMultiplicity (3 : ZMod 17) = 1 := by
    omega
  have hm := Polynomial.rootMultiplicity_eq_multiplicity
    (coefficientPolynomialMod 17) (3 : ZMod 17)
  rw [if_neg coefficientPolynomialMod_seventeen_ne_zero] at hm
  rw [coefficientLinearFactor]
  exact hm.symm.trans hrootMultiplicity

theorem coefficientPrimeSeventeen_ramificationIdx :
    coefficientPrimeSeventeenIdeal.ramificationIdx ℤ = 1 := by
  rw [coefficientPrimeSeventeenIdeal]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    coefficient_not_dvd_exponent_seventeen
    coefficientLinearFactorInt_mem_monicFactors]
  rw [coefficientInteger_minpoly, coefficientPolynomialInt_map_zmod,
    coefficientLinearFactorInt_map]
  exact coefficientLinearFactor_multiplicity

theorem seventeen_not_mem_prime_pow_sixteen :
    (17 : 𝓞 K) ∉ coefficientPrimeSeventeen.asIdeal ^ (17 - 1) := by
  rw [show 17 - 1 = 16 by norm_num, coefficientPrimeSeventeen_asIdeal]
  intro hmem
  have hdvd : coefficientPrimeSeventeenIdeal ^ 16 ∣
      Ideal.span {(17 : 𝓞 K)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hmem
  have hspan_ne : Ideal.span {(17 : 𝓞 K)} ≠ ⊥ := by
    simpa only [ne_eq, Ideal.span_singleton_eq_bot] using
      (show (17 : 𝓞 K) ≠ 0 by norm_num)
  have hfinite : FiniteMultiplicity coefficientPrimeSeventeenIdeal
      (Ideal.span {(17 : 𝓞 K)}) :=
    FiniteMultiplicity.of_prime_left
      (Ideal.prime_of_mem_primesOver (by norm_num)
        coefficientPrimeSeventeen_mem_primesOver) hspan_ne
  have hle : 16 ≤ multiplicity coefficientPrimeSeventeenIdeal
      (Ideal.span {(17 : 𝓞 K)}) :=
    hfinite.le_multiplicity_of_pow_dvd hdvd
  have hmap :
      (Ideal.span {(17 : ℤ)}).map (algebraMap ℤ (𝓞 K)) =
        Ideal.span {(17 : 𝓞 K)} := by
    simp [Ideal.map_span]
  have hram := IsDedekindDomain.ramificationIdx_eq_multiplicity
    (Ideal.span {(17 : ℤ)}) coefficientPrimeSeventeenIdeal
    (map_ne_bot_of_ne_bot (by norm_num))
  rw [hmap, coefficientPrimeSeventeen_ramificationIdx] at hram
  omega

def integralRationalModelK : WeierstrassCurve (𝓞 K) :=
  integralRationalModel.map (algebraMap ℤ (𝓞 K))

theorem integralRationalModelK_map_K :
    integralRationalModelK.map (algebraMap (𝓞 K) K) =
      rationalModel := by
  rw [integralRationalModelK, WeierstrassCurve.map_map,
    ← IsScalarTower.algebraMap_eq ℤ (𝓞 K) K]
  exact integralRationalModel_map_K

theorem integralRationalModelK_discriminant :
    integralRationalModelK.Δ = (-1062882 : 𝓞 K) := by
  rw [integralRationalModelK, WeierstrassCurve.map_Δ,
    integralRationalModel_discriminant]
  norm_num

instance integralRationalModelK_red_isElliptic :
    (WeierstrassCurve.Affine.redCurve coefficientPrimeSeventeen
      integralRationalModelK).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  change
    (integralRationalModelK.map
      (algebraMap (𝓞 K)
        (𝓞 K ⧸ coefficientPrimeSeventeen.asIdeal))).Δ ≠ 0
  rw [WeierstrassCurve.map_Δ, integralRationalModelK_discriminant]
  rw [Ne, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem, coefficientPrimeSeventeen_asIdeal]
  intro hmem
  have hbase : (-1062882 : ℤ) ∈ Ideal.span {(17 : ℤ)} := by
    rw [coefficientPrimeSeventeenIdeal.over_def
      (Ideal.span {(17 : ℤ)})]
    change algebraMap ℤ (𝓞 K) (-1062882 : ℤ) ∈
      coefficientPrimeSeventeenIdeal
    simpa using hmem
  rw [Ideal.mem_span_singleton] at hbase
  norm_num at hbase

private theorem integralRationalModelK_map_K_affine :
    (integralRationalModelK.map (algebraMap (𝓞 K) K)).toAffine =
      rationalModel.toAffine := by
  rw [integralRationalModelK_map_K]

private theorem redCurve_eq_integerBaseChange :
    WeierstrassCurve.Affine.redCurve coefficientPrimeSeventeen
        integralRationalModelK =
      ((integralRationalModel.toAffine ⁄
          (𝓞 K ⧸ coefficientPrimeSeventeen.asIdeal)) :
        WeierstrassCurve _).toAffine := by
  change
    (integralRationalModel.map (algebraMap ℤ (𝓞 K))).map
        (algebraMap (𝓞 K)
          (𝓞 K ⧸ coefficientPrimeSeventeen.asIdeal)) =
      integralRationalModel.map
        (algebraMap ℤ
          (𝓞 K ⧸ coefficientPrimeSeventeen.asIdeal))
  rw [WeierstrassCurve.map_map,
    IsScalarTower.algebraMap_eq ℤ (𝓞 K)
      (𝓞 K ⧸ coefficientPrimeSeventeen.asIdeal)]

private theorem integerBaseChange_modSeventeen :
    ((integralRationalModel.toAffine ⁄ (ZMod 17)) :
      WeierstrassCurve _).toAffine =
        rationalModelModSeventeen.toAffine := by
  ext <;> decide +kernel

noncomputable def reducedPointEquiv :
    (WeierstrassCurve.Affine.redCurve coefficientPrimeSeventeen
        integralRationalModelK).Point ≃+
      rationalModelModSeventeen.toAffine.Point :=
  (WeierstrassCurve.Affine.Point.congr redCurve_eq_integerBaseChange).trans <|
    (WeierstrassCurve.Affine.Point.mapEquiv
      (W' := integralRationalModel.toAffine)
      residueSeventeenAlgEquiv).trans <|
        WeierstrassCurve.Affine.Point.congr integerBaseChange_modSeventeen

noncomputable instance reducedPoint_finite :
    Finite (WeierstrassCurve.Affine.redCurve coefficientPrimeSeventeen
      integralRationalModelK).Point :=
  .of_equiv rationalModelModSeventeen.toAffine.Point
    reducedPointEquiv.symm.toEquiv

theorem card_reducedCurve_seventeen :
    Nat.card (WeierstrassCurve.Affine.redCurve coefficientPrimeSeventeen
      integralRationalModelK).Point = 21 := by
  calc
    Nat.card (WeierstrassCurve.Affine.redCurve coefficientPrimeSeventeen
        integralRationalModelK).Point =
        Fintype.card rationalModelModSeventeen.toAffine.Point :=
      (Nat.card_congr reducedPointEquiv.toEquiv).trans
        Nat.card_eq_fintype_card
    _ = 21 := card_rationalModelModSeventeen

theorem seventeen_mem_prime :
    (17 : 𝓞 K) ∈ coefficientPrimeSeventeen.asIdeal := by
  rw [coefficientPrimeSeventeen_asIdeal]
  change algebraMap ℤ (𝓞 K) (17 : ℤ) ∈ coefficientPrimeSeventeenIdeal
  rw [← Ideal.mem_of_liesOver (P := coefficientPrimeSeventeenIdeal)
    (p := Ideal.span {(17 : ℤ)})]
  exact Ideal.mem_span_singleton_self 17

noncomputable def rationalModelReduction :
    rationalModel.toAffine.Point →+
      (WeierstrassCurve.Affine.redCurve coefficientPrimeSeventeen
        integralRationalModelK).Point :=
  WeierstrassCurve.Affine.redHom coefficientPrimeSeventeen
    integralRationalModelK_map_K_affine

set_option maxRecDepth 3000 in
theorem rationalModelReduction_injective
    [Finite rationalModel.toAffine.Point] :
    Function.Injective rationalModelReduction := by
  intro P Q hPQ
  apply sub_eq_zero.mp
  have hred :
      WeierstrassCurve.Affine.red coefficientPrimeSeventeen
          integralRationalModelK_map_K_affine (P - Q) = 0 := by
    change rationalModelReduction (P - Q) = 0
    rw [map_sub, hPQ, sub_self]
  exact WeierstrassCurve.Affine.eq_zero_of_isOfFinAddOrder_of_red_eq_zero
    coefficientPrimeSeventeen integralRationalModelK_map_K_affine
    (by norm_num) seventeen_mem_prime
    seventeen_not_mem_prime_pow_sixteen
    (isOfFinAddOrder_of_finite (P - Q)) hred

noncomputable def quotientReduction :
    quotientCurve.toAffine.Point →+
      (WeierstrassCurve.Affine.redCurve coefficientPrimeSeventeen
        integralRationalModelK).Point :=
  rationalModelReduction.comp
    MazurTorsion.XOneEighteenQuotientTwoDescentModel.quotientToRationalEquiv.toAddMonoidHom

theorem quotientReduction_injective
    [Finite quotientCurve.toAffine.Point] :
    Function.Injective quotientReduction := by
  letI : Finite rationalModel.toAffine.Point :=
    Finite.of_equiv quotientCurve.toAffine.Point
      MazurTorsion.XOneEighteenQuotientTwoDescentModel.quotientToRationalEquiv.toEquiv
  exact rationalModelReduction_injective.comp
    MazurTorsion.XOneEighteenQuotientTwoDescentModel.quotientToRationalEquiv.injective

theorem quotient_point_card_dvd_twentyOne
    [Finite quotientCurve.toAffine.Point] :
    Nat.card quotientCurve.toAffine.Point ∣ 21 := by
  rw [← card_reducedCurve_seventeen]
  exact AddSubgroup.card_dvd_of_injective quotientReduction
    quotientReduction_injective

theorem no_noncuspidal_point_of_finite_quotient
    [Finite quotientCurve.toAffine.Point]
    (x y : ℚ) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hcurve :
      y ^ 2 = MazurTorsion.Kubert.orderEighteenHyperellipticPolynomial x) :
    False :=
  no_noncuspidal_point_of_point_card_dvd_twentyOne
    quotient_point_card_dvd_twentyOne x y hx0 hx1 hcurve

end

end MazurTorsion.XOneEighteenQuotientReductionAtSeventeen
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D84 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D46 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenDescentAlgebraEquiv.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial WeierstrassCurve
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.XOneEighteenDescentAlgebraEquiv

noncomputable section

open MazurTorsion.XOneEighteenQuotientTwoDescentModel
open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionClassNumber

abbrev K := MazurTorsion.XOneEighteenRealCubicQuotient.K

theorem recover_s_in_compositum :
    (4 * descentRootInM ^ 2 - 11 * descentRootInM + 70) / 27 = s := by
  have hquarter : algebraMap K M (1 / 4 : K) = (1 / 4 : M) := by
    simp only [div_eq_mul_inv, one_mul, map_inv₀, map_ofNat]
  simp only [descentRootInM, relativeTwoDivisionZ]
  rw [hquarter]
  field_simp
  linear_combination 9 * (s - 4) * s_cubic

private theorem descentRootInM_adjoin_eq_top :
    IntermediateField.adjoin K {descentRootInM} = ⊤ := by
  let L : IntermediateField K M :=
    IntermediateField.adjoin K {descentRootInM}
  have hz : descentRootInM ∈ L :=
    IntermediateField.mem_adjoin_simple_self K descentRootInM
  have hs : s ∈ L := by
    rw [← recover_s_in_compositum]
    exact L.div_mem
      (L.add_mem
        (L.sub_mem
          (L.mul_mem (L.natCast_mem 4) (L.pow_mem hz 2))
          (L.mul_mem (L.natCast_mem 11) hz))
        (L.natCast_mem 70))
      (L.natCast_mem 27)
  apply top_unique
  intro x _hx
  have hadjoin :
      Algebra.adjoin K ({s} : Set M) ≤
        L.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hs)
  have hsTop : Algebra.adjoin K ({s} : Set M) = ⊤ := by
    change Algebra.adjoin K
      ({AdjoinRoot.root relativePolynomial} : Set M) = ⊤
    exact AdjoinRoot.adjoinRoot_eq_top
  rw [hsTop] at hadjoin
  change x ∈ L
  exact hadjoin (show x ∈ (⊤ : Subalgebra K M) from trivial)

theorem descentPolynomial_irreducible :
    Irreducible descentCurve.toAffine.f := by
  have hroot : Polynomial.aeval descentRootInM descentCurve.toAffine.f = 0 := by
    rw [← Polynomial.eval_map_algebraMap]
    exact descentRootInM_isRoot
  have hdegree : (minpoly K descentRootInM).natDegree = 3 := by
    have h :=
      (Field.primitive_element_iff_minpoly_natDegree_eq
        K descentRootInM).mp descentRootInM_adjoin_eq_top
    simpa only [finrank_M_over_K] using h
  have hint : IsIntegral K descentRootInM := IsIntegral.of_finite K descentRootInM
  have hdvd : minpoly K descentRootInM ∣ descentCurve.toAffine.f :=
    minpoly.dvd K descentRootInM hroot
  have heq : descentCurve.toAffine.f = minpoly K descentRootInM :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hint) descentCurve.toAffine.monic_f hdvd (by
        rw [hdegree, descentCurve.toAffine.natDegree_f])
  rw [heq]
  exact minpoly.irreducible hint

private instance descentPolynomial_irreducibleFact :
    Fact (Irreducible descentCurve.toAffine.f) :=
  ⟨descentPolynomial_irreducible⟩

private theorem descentPolynomial_cleared :
    C (4 : K) * descentCurve.toAffine.f =
      C (4 : K) * X ^ 3 - C (3 : K) * X ^ 2 +
        C (102 : K) * X + C (5 : K) := by
  rw [descentCurve_f, mul_add, mul_add, mul_sub]
  simp only [← mul_assoc, ← C_mul]
  norm_num

def genericRoot : descentCurve.toAffine.A :=
  AdjoinRoot.root descentCurve.toAffine.f

set_option maxHeartbeats 2500000 in
theorem genericRoot_cubic :
    4 * genericRoot ^ 3 - 3 * genericRoot ^ 2 +
        102 * genericRoot + 5 = 0 := by
  have hroot : Polynomial.aeval genericRoot descentCurve.toAffine.f = 0 := by
    rw [aeval_def]
    exact AdjoinRoot.eval₂_root descentCurve.toAffine.f
  have h := congrArg (Polynomial.aeval genericRoot)
    descentPolynomial_cleared
  simp only [map_mul, map_sub, map_add, map_pow, aeval_X,
    map_ofNat, hroot, mul_zero] at h
  simpa only [aeval_C, map_ofNat] using h.symm

def recoveredS : descentCurve.toAffine.A :=
  (4 * genericRoot ^ 2 - 11 * genericRoot + 70) / 27

theorem recoveredS_cubic : recoveredS ^ 3 = 3 * recoveredS + 10 := by
  have h := genericRoot_cubic
  let N : descentCurve.toAffine.A :=
    4 * genericRoot ^ 2 - 11 * genericRoot + 70
  have hN : N ^ 3 - 3 * 27 ^ 2 * N - 10 * 27 ^ 3 = 0 := by
    dsimp only [N]
    linear_combination
      (16 * genericRoot ^ 3 - 120 * genericRoot ^ 2 +
        705 * genericRoot - 1384) * h
  have h27 : (27 : descentCurve.toAffine.A) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero (algebraMap K descentCurve.toAffine.A)).mpr
        (by norm_num : (27 : K) ≠ 0)
  change (N / 27) ^ 3 = 3 * (N / 27) + 10
  field_simp [h27]
  linear_combination hN

private theorem recoveredS_isRoot :
    Polynomial.aeval recoveredS relativePolynomial = 0 := by
  simp only [relativePolynomial, map_sub, map_pow, aeval_X,
    map_mul, map_ofNat]
  linear_combination recoveredS_cubic

def toCompositumHom : descentCurve.toAffine.A →ₐ[K] M :=
  AdjoinRoot.liftAlgHom descentCurve.toAffine.f (Algebra.ofId K M)
    descentRootInM (by
      rw [Algebra.toRingHom_ofId, ← aeval_def]
      rw [← Polynomial.eval_map_algebraMap]
      exact descentRootInM_isRoot)

@[simp]
theorem toCompositumHom_genericRoot :
    toCompositumHom genericRoot = descentRootInM := by
  exact AdjoinRoot.liftAlgHom_root descentCurve.toAffine.f _ _ _

def fromCompositumHom : M →ₐ[K] descentCurve.toAffine.A :=
  AdjoinRoot.liftAlgHom relativePolynomial
    (Algebra.ofId K descentCurve.toAffine.A) recoveredS (by
      rw [Algebra.toRingHom_ofId, ← aeval_def]
      exact recoveredS_isRoot)

@[simp]
theorem fromCompositumHom_s : fromCompositumHom s = recoveredS := by
  exact AdjoinRoot.liftAlgHom_root relativePolynomial _ _ _

private theorem recover_genericRoot :
    algebraMap K descentCurve.toAffine.A (1 / 4 : K) *
        (3 * recoveredS ^ 2 - 6 * recoveredS - 5) = genericRoot := by
  have hquarter :
      algebraMap K descentCurve.toAffine.A (1 / 4 : K) =
        (1 / 4 : descentCurve.toAffine.A) := by
    simp only [div_eq_mul_inv, one_mul, map_inv₀, map_ofNat]
  rw [hquarter]
  have h := genericRoot_cubic
  let N : descentCurve.toAffine.A :=
    4 * genericRoot ^ 2 - 11 * genericRoot + 70
  have hN :
      3 * N ^ 2 - 6 * 27 * N - 5 * 27 ^ 2 -
          4 * 27 ^ 2 * genericRoot = 0 := by
    dsimp only [N]
    linear_combination 3 * (4 * genericRoot - 19) * h
  have h4 : (4 : descentCurve.toAffine.A) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero (algebraMap K descentCurve.toAffine.A)).mpr
        (by norm_num : (4 : K) ≠ 0)
  have h27 : (27 : descentCurve.toAffine.A) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero (algebraMap K descentCurve.toAffine.A)).mpr
        (by norm_num : (27 : K) ≠ 0)
  change (1 / 4 : descentCurve.toAffine.A) *
      (3 * (N / 27) ^ 2 - 6 * (N / 27) - 5) = genericRoot
  field_simp [h4, h27]
  linear_combination hN

private theorem to_from :
    toCompositumHom.comp fromCompositumHom = AlgHom.id K M := by
  apply AdjoinRoot.algHom_ext
  change toCompositumHom (fromCompositumHom s) = s
  rw [fromCompositumHom_s]
  simpa only [recoveredS, map_div₀, map_add,
    map_sub, map_mul, map_pow,
    map_ofNat, toCompositumHom_genericRoot] using
      recover_s_in_compositum

private theorem from_to :
    fromCompositumHom.comp toCompositumHom =
      AlgHom.id K descentCurve.toAffine.A := by
  apply AdjoinRoot.algHom_ext
  change fromCompositumHom (toCompositumHom genericRoot) = genericRoot
  rw [toCompositumHom_genericRoot]
  simpa only [descentRootInM, relativeTwoDivisionZ, map_div₀,
    map_add, map_sub, map_mul, map_pow,
    map_inv₀, map_ofNat, fromCompositumHom_s,
    AlgHom.commutes] using recover_genericRoot

def descentAlgebraEquiv : descentCurve.toAffine.A ≃ₐ[K] M :=
  AlgEquiv.ofAlgHom toCompositumHom fromCompositumHom to_from from_to

@[simp]
theorem descentAlgebraEquiv_genericRoot :
    descentAlgebraEquiv genericRoot = descentRootInM := by
  exact toCompositumHom_genericRoot

def descentSquareclassEquiv :
    descentCurve.toAffine.M ≃* Units.modPow M 2 :=
  Units.modPow.congr descentAlgebraEquiv.toMulEquiv 2

end

end MazurTorsion.XOneEighteenDescentAlgebraEquiv
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D46 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D76 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenQuotientRankZero.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.XOneEighteenQuotientRankZero

noncomputable section

open MazurTorsion.XOneEighteenQuotientTwoDescentModel
open MazurTorsion.XOneEighteenRealCubicQuotient

abbrev descentDoublingRange :
    AddSubgroup descentCurve.toAffine.Point :=
  (nsmulAddMonoidHom (α := descentCurve.toAffine.Point) 2).range

theorem descentDoublingRange_eq_top_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    descentDoublingRange = ⊤ := by
  apply top_unique
  intro P _
  have hmemRange :
      WeierstrassCurve.Affine.μ
          (W := descentCurve.toAffine) (.ofAdd P) ∈
        (WeierstrassCurve.Affine.μ
          (W := descentCurve.toAffine)).range :=
    ⟨.ofAdd P, rfl⟩
  rw [hμ] at hmemRange
  have hmemKer :
      .ofAdd P ∈
        (WeierstrassCurve.Affine.μ
          (W := descentCurve.toAffine)).ker := by
    simpa only [MonoidHom.mem_ker, Subgroup.mem_bot] using hmemRange
  rw [WeierstrassCurve.Affine.ker_μ_eq] at hmemKer
  change P ∈
    (nsmulAddMonoidHom
      (α := descentCurve.toAffine.Point) 2).range
  simpa only [Multiplicative.mem_toSubgroup, toAdd_ofAdd] using hmemKer

theorem descent_doubling_finiteIndex_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    descentDoublingRange.FiniteIndex := by
  rw [descentDoublingRange_eq_top_of_range_mu_eq_bot hμ]
  infer_instance

theorem descent_point_fg_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    AddGroup.FG descentCurve.toAffine.Point :=
  WeierstrassCurve.Affine.fg_point_of_finiteIndex_two descentCurve
    (descent_doubling_finiteIndex_of_range_mu_eq_bot hμ)

theorem descent_point_rank_zero_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    Module.finrank ℤ descentCurve.toAffine.Point = 0 := by
  letI : AddGroup.FG descentCurve.toAffine.Point :=
    descent_point_fg_of_range_mu_eq_bot hμ
  have hformula :=
    AddSubgroup.index_range_nsmul_of_fg
      descentCurve.toAffine.Point (by norm_num : (2 : ℕ) ≠ 0)
  have hrange :
      (nsmulAddMonoidHom
        (α := descentCurve.toAffine.Point) 2).range = ⊤ :=
    descentDoublingRange_eq_top_of_range_mu_eq_bot hμ
  rw [hrange] at hformula
  have hformula' :
      1 = 2 ^ Module.finrank ℤ descentCurve.toAffine.Point *
        Nat.card
          (nsmulAddMonoidHom
            (α := descentCurve.toAffine.Point) 2).ker := by
    simpa only [AddSubgroup.index_top] using hformula
  have hpow : 2 ^ Module.finrank ℤ descentCurve.toAffine.Point = 1 :=
    Nat.dvd_one.mp ⟨_, hformula'⟩
  simpa using hpow

theorem descent_point_finite_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    Finite descentCurve.toAffine.Point := by
  letI : AddGroup.FG descentCurve.toAffine.Point :=
    descent_point_fg_of_range_mu_eq_bot hμ
  letI : Module.Finite ℤ descentCurve.toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr
      (descent_point_fg_of_range_mu_eq_bot hμ)
  have hmoduleTorsion :
      Module.IsTorsion ℤ descentCurve.toAffine.Point :=
    (Module.finrank_eq_zero_iff_isTorsion (R := ℤ)).mp
      (descent_point_rank_zero_of_range_mu_eq_bot hμ)
  exact AddCommGroup.finite_of_fg_torsion descentCurve.toAffine.Point
    (AddMonoid.isTorsion_iff_isTorsion_int.mpr hmoduleTorsion)

theorem quotient_point_finite_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    Finite quotientCurve.toAffine.Point := by
  letI : Finite descentCurve.toAffine.Point :=
    descent_point_finite_of_range_mu_eq_bot hμ
  exact Finite.of_equiv descentCurve.toAffine.Point
    quotientToDescentEquiv.symm.toEquiv

theorem quotient_point_fg_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    AddGroup.FG quotientCurve.toAffine.Point := by
  letI : Finite quotientCurve.toAffine.Point :=
    quotient_point_finite_of_range_mu_eq_bot hμ
  infer_instance

theorem quotient_point_rank_zero_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    Module.finrank ℤ quotientCurve.toAffine.Point = 0 := by
  calc
    Module.finrank ℤ quotientCurve.toAffine.Point =
        Module.finrank ℤ descentCurve.toAffine.Point :=
      quotientToDescentEquiv.toIntLinearEquiv.finrank_eq
    _ = 0 := descent_point_rank_zero_of_range_mu_eq_bot hμ

end

end MazurTorsion.XOneEighteenQuotientRankZero
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D76 === -/
