import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U42
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U43
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U44

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB16.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.X43 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/OrderThirtyFiveThreeDescent.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open WeierstrassCurve
open scoped WeierstrassCurve.Affine
open Polynomial

namespace MazurTorsion.OrderThirtyFive

open WeierstrassCurve.Affine

theorem veluThreeDualCandidateY_eq_cube
    {X Y : ℚ}
    (hP : veluThreeCandidateTarget.toAffine.Nonsingular X Y) :
    veluThreeDualCandidateY X Y =
      ((Y - 28) / veluThreeDualCandidateKernel X) ^ 3 := by
  let K : ℚ := 3 * X + 16
  let A : ℚ := X ^ 3 - 252 * X - 1771
  let B : ℚ := X ^ 3 + 16 * X ^ 2 + 252 * X + 2198
  let Z : ℚ := 2 * Y + 4 * X + 7
  have hkernel := veluThreeDualCandidateKernel_ne_zero hP
  have hK : K ≠ 0 := by
    simpa only [K, veluThreeDualCandidateKernel] using hkernel
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  norm_num [veluThreeCandidateTarget] at hcurve
  change ((Z * (B / K ^ 3) - 4 * (A / K ^ 2) - 7) / 2) =
    ((Y - 28) / K) ^ 3
  field_simp [hK]
  dsimp only [A, B, K, Z]
  linear_combination 2 * (4 * X - Y + 91) * hcurve

def threeCoverTargetX (t u : ℚ) : ℚ :=
  3 * t ^ 2 + 3 * t * u - 4 * t + 3 * u ^ 2 + 4 * u

def threeCoverTargetY (t u : ℚ) : ℚ :=
  28 + t * (3 * threeCoverTargetX t u + 16)

theorem threeCoverTarget_equation
    {t u : ℚ}
    (hcover : u ^ 3 = t ^ 3 + 4 * t * u + 7) :
    veluThreeCandidateTarget.toAffine.Equation
      (threeCoverTargetX t u) (threeCoverTargetY t u) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  norm_num [veluThreeCandidateTarget]
  dsimp only [threeCoverTargetX, threeCoverTargetY]
  linear_combination
    -(54 * t ^ 3 + 81 * t ^ 2 * u + 81 * t * u ^ 2 +
      108 * t * u + 27 * u ^ 3 + 108 * u ^ 2 + 144 * u + 253) *
        hcover

noncomputable def threeCoverTargetPoint
    {t u : ℚ}
    (hcover : u ^ 3 = t ^ 3 + 4 * t * u + 7) :
    veluThreeCandidateTarget.toAffine.Point :=
  .some (threeCoverTargetX t u) (threeCoverTargetY t u)
    (veluThreeCandidateTarget.toAffine.equation_iff_nonsingular.mp
      (threeCoverTarget_equation hcover))

theorem veluThreeDualCandidateX_threeCoverTargetX
    {t u : ℚ}
    (hcover : u ^ 3 = t ^ 3 + 4 * t * u + 7) :
    veluThreeDualCandidateX (threeCoverTargetX t u) = t * u := by
  let X : ℚ := threeCoverTargetX t u
  let K : ℚ := 3 * X + 16
  let A : ℚ := X ^ 3 - 252 * X - 1771
  let htarget : veluThreeCandidateTarget.toAffine.Nonsingular
      (threeCoverTargetX t u) (threeCoverTargetY t u) :=
    veluThreeCandidateTarget.toAffine.equation_iff_nonsingular.mp
      (threeCoverTarget_equation hcover)
  have hkernel := veluThreeDualCandidateKernel_ne_zero htarget
  have hK : K ≠ 0 := by
    simpa only [K, X, veluThreeDualCandidateKernel] using hkernel
  change A / K ^ 2 = t * u
  field_simp [hK]
  dsimp only [A, K, X, threeCoverTargetX] at hcover ⊢
  linear_combination
    -(27 * t ^ 3 - 108 * t ^ 2 + 144 * t - 27 * u ^ 3 -
      108 * u ^ 2 - 144 * u - 253) * hcover

theorem veluThreeDualCandidateY_threeCoverTarget
    {t u : ℚ}
    (hcover : u ^ 3 = t ^ 3 + 4 * t * u + 7) :
    veluThreeDualCandidateY
        (threeCoverTargetX t u) (threeCoverTargetY t u) = t ^ 3 := by
  let htarget : veluThreeCandidateTarget.toAffine.Nonsingular
      (threeCoverTargetX t u) (threeCoverTargetY t u) :=
    veluThreeCandidateTarget.toAffine.equation_iff_nonsingular.mp
      (threeCoverTarget_equation hcover)
  rw [veluThreeDualCandidateY_eq_cube htarget]
  have hkernel := veluThreeDualCandidateKernel_ne_zero htarget
  have hkernel' :
      3 * threeCoverTargetX t u + 16 ≠ 0 := by
    simpa only [veluThreeDualCandidateKernel] using hkernel
  have ht :
      (threeCoverTargetY t u - 28) /
          veluThreeDualCandidateKernel (threeCoverTargetX t u) = t := by
    simp only [threeCoverTargetY, veluThreeDualCandidateKernel]
    field_simp [hkernel']
    ring
  rw [ht]

theorem exists_dualCandidate_preimage_of_Y_eq_cube
    {x y t : ℚ}
    (hP : threeTorsionCurve.toAffine.Nonsingular x y)
    (ht : t ≠ 0)
    (hy : y = t ^ 3) :
    ∃ Q : veluThreeCandidateTarget.toAffine.Point,
      veluThreeDualCandidatePointFun Q =
        WeierstrassCurve.Affine.Point.some x y hP := by
  let u : ℚ := x / t
  have hxu : x = t * u := by
    dsimp only [u]
    field_simp [ht]
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  norm_num [threeTorsionCurve] at hcurve
  have hfactor :
      t ^ 3 * (t ^ 3 + 4 * t * u + 7) = t ^ 3 * u ^ 3 := by
    calc
      t ^ 3 * (t ^ 3 + 4 * t * u + 7) =
          y ^ 2 + 4 * x * y + 7 * y := by rw [hy, hxu]; ring
      _ = x ^ 3 := hcurve
      _ = t ^ 3 * u ^ 3 := by rw [hxu]; ring
  have hcover : u ^ 3 = t ^ 3 + 4 * t * u + 7 := by
    exact (mul_left_cancel₀ (pow_ne_zero 3 ht) hfactor).symm
  refine ⟨threeCoverTargetPoint hcover, ?_⟩
  simp only [threeCoverTargetPoint, veluThreeDualCandidatePointFun,
    veluThreeDualCandidatePoint,
    WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · rw [veluThreeDualCandidateX_threeCoverTargetX hcover]
    exact hxu.symm
  · rw [veluThreeDualCandidateY_threeCoverTarget hcover]
    exact hy.symm

theorem addY_threeTorsionOrigin
    {x y : ℚ}
    (hP : threeTorsionCurve.toAffine.Nonsingular x y)
    (hx : x ≠ 0) :
    threeTorsionCurve.toAffine.addY x 0 y
        (threeTorsionCurve.toAffine.slope x 0 y 0) =
      -49 * y / x ^ 3 := by
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  norm_num [threeTorsionCurve] at hcurve
  rw [threeTorsionCurve.toAffine.slope_of_X_ne hx]
  simp only [WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.negY, threeTorsionCurve]
  field_simp [hx]
  linear_combination -x ^ 3 * (4 * x + y - 7) * hcurve

theorem addY_neg_threeTorsionOrigin
    {x y : ℚ}
    (hP : threeTorsionCurve.toAffine.Nonsingular x y)
    (hx : x ≠ 0) :
    threeTorsionCurve.toAffine.addY x 0 y
        (threeTorsionCurve.toAffine.slope x 0 y (-7)) =
      -7 * (y + 4 * x + 7) ^ 2 / x ^ 3 := by
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  norm_num [threeTorsionCurve] at hcurve
  rw [threeTorsionCurve.toAffine.slope_of_X_ne hx]
  simp only [WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.negY, threeTorsionCurve]
  field_simp [hx]
  linear_combination -x ^ 3 * (4 * x + y + 7) * hcurve

theorem addY_neg_threeTorsionOrigin_cubeClass
    {x y : ℚ}
    (hP : threeTorsionCurve.toAffine.Nonsingular x y)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    threeTorsionCurve.toAffine.addY x 0 y
        (threeTorsionCurve.toAffine.slope x 0 y (-7)) =
      -7 * y * (x / y) ^ 3 := by
  rw [addY_neg_threeTorsionOrigin hP hx]
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  norm_num [threeTorsionCurve] at hcurve
  field_simp [hx, hy]
  linear_combination
    -(x ^ 3 + 4 * x * y + y ^ 2 + 7 * y) * hcurve

private theorem cubeclass_of_gcd_dvd_seven
    {A B C : ℤ}
    (hA : A ≠ 0) (hprod : A * B = C ^ 3)
    (hgcd : GCDMonoid.gcd A B ∣ (7 : ℤ)) :
    ∃ d : ℤ, A = d ^ 3 ∨ A = 7 * d ^ 3 ∨ A = 49 * d ^ 3 := by
  let g : ℤ := GCDMonoid.gcd A B
  have hgA : g ∣ A := GCDMonoid.gcd_dvd_left A B
  have hgB : g ∣ B := GCDMonoid.gcd_dvd_right A B
  have hg0 : g ≠ 0 := by
    intro hz
    rw [hz] at hgA
    exact hA (zero_dvd_iff.mp hgA)
  have hgpos : 0 < g :=
    lt_of_le_of_ne (Int.gcd_nonneg A B) (Ne.symm hg0)
  have hdivNat : g.natAbs ∣ 7 := by
    simpa using Int.natAbs_dvd_natAbs.mpr hgcd
  have hgleNat : g.natAbs ≤ 7 := Nat.le_of_dvd (by norm_num) hdivNat
  have hgle : g ≤ 7 := by
    have : (g.natAbs : ℤ) ≤ 7 := by exact_mod_cast hgleNat
    simpa [Int.natCast_natAbs, abs_of_pos hgpos] using this
  have hgval : g = 1 ∨ g = 7 := by
    interval_cases g <;> norm_num at hdivNat
    all_goals simp
  rcases hgval with hg | hg
  · have hab : IsCoprime A B := by
      apply (gcd_isUnit_iff A B).mp
      rw [← show g = GCDMonoid.gcd A B from rfl, hg]
      exact isUnit_one
    obtain ⟨d, hd⟩ :=
      Int.eq_pow_of_mul_eq_pow_odd_left (k := 3) hab (by norm_num) hprod
    exact ⟨d, Or.inl hd⟩
  · have hsevenA : (7 : ℤ) ∣ A := by simpa [hg] using hgA
    have hsevenB : (7 : ℤ) ∣ B := by simpa [hg] using hgB
    have hsevenC : (7 : ℤ) ∣ C := by
      have hsevenC3 : (7 : ℤ) ∣ C ^ 3 := by
        rw [← hprod]
        exact dvd_mul_of_dvd_left hsevenA B
      have hprime7 : Prime (7 : ℤ) :=
        Int.prime_iff_natAbs_prime.mpr (by norm_num)
      exact hprime7.dvd_of_dvd_pow hsevenC3
    let a : ℤ := A / 7
    let b : ℤ := B / 7
    let c : ℤ := C / 7
    have hga : 7 * a = A := by
      exact EuclideanDomain.mul_div_cancel' (by norm_num) hsevenA
    have hgb : 7 * b = B := by
      exact EuclideanDomain.mul_div_cancel' (by norm_num) hsevenB
    have hgc : 7 * c = C := by
      exact EuclideanDomain.mul_div_cancel' (by norm_num) hsevenC
    have hab : a * b = 7 * c ^ 3 := by
      apply mul_left_cancel₀ (show (49 : ℤ) ≠ 0 by norm_num)
      calc
        49 * (a * b) = A * B := by rw [← hga, ← hgb]; ring
        _ = C ^ 3 := hprod
        _ = 49 * (7 * c ^ 3) := by rw [← hgc]; ring
    have habcop : IsCoprime a b := by
      simpa [g, hg] using
        (isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg0 :
          IsCoprime (A / g) (B / g))
    have hsevenab : (7 : ℤ) ∣ a * b := by
      rw [hab]
      exact dvd_mul_right 7 (c ^ 3)
    have hprime7 : Prime (7 : ℤ) :=
      Int.prime_iff_natAbs_prime.mpr (by norm_num)
    rcases hprime7.dvd_mul.mp hsevenab with hsevena | hsevenb
    · obtain ⟨a', ha'⟩ := hsevena
      have ha'div : a' ∣ a := ⟨7, by rw [ha']; ring⟩
      have ha'bcube : a' * b = c ^ 3 := by
        apply mul_left_cancel₀ (show (7 : ℤ) ≠ 0 by norm_num)
        calc
          7 * (a' * b) = a * b := by rw [ha']; ring
          _ = 7 * c ^ 3 := hab
      have ha'b : IsCoprime a' b :=
        habcop.of_isCoprime_of_dvd_left ha'div
      obtain ⟨d, hd⟩ :=
        Int.eq_pow_of_mul_eq_pow_odd_left (k := 3) ha'b (by norm_num) ha'bcube
      refine ⟨d, Or.inr (Or.inr ?_)⟩
      rw [← hga, ha', hd]
      ring
    · obtain ⟨b', hb'⟩ := hsevenb
      have hb'div : b' ∣ b := ⟨7, by rw [hb']; ring⟩
      have hab'cube : a * b' = c ^ 3 := by
        apply mul_left_cancel₀ (show (7 : ℤ) ≠ 0 by norm_num)
        calc
          7 * (a * b') = a * b := by rw [hb']; ring
          _ = 7 * c ^ 3 := hab
      have hab' : IsCoprime a b' :=
        habcop.of_isCoprime_of_dvd_right hb'div
      obtain ⟨d, hd⟩ :=
        Int.eq_pow_of_mul_eq_pow_odd_left (k := 3) hab' (by norm_num) hab'cube
      refine ⟨d, Or.inr (Or.inl ?_)⟩
      rw [← hga, hd]

private theorem integral_scaled_abscissa
    {x y : ℚ}
    (hP : threeTorsionCurve.toAffine.Nonsingular x y) :
    ∃ U : ℤ, (y.den : ℚ) * x = U := by
  let r : ℤ := y.num
  let s : ℤ := y.den
  let u : ℚ := (s : ℚ) * x
  let p : ℤ[X] :=
    Polynomial.X ^ 3 -
      (Polynomial.C (4 * r * s) * Polynomial.X +
        Polynomial.C (r ^ 2 * s + 7 * r * s ^ 2))
  have hs : (s : ℚ) ≠ 0 := by
    dsimp [s]
    exact_mod_cast y.den_ne_zero
  have hy : y = (r : ℚ) / (s : ℚ) := by
    simpa [r, s] using y.num_div_den.symm
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  norm_num [threeTorsionCurve] at hcurve
  have hu :
      u ^ 3 - (4 * r * s : ℤ) * u -
          (r ^ 2 * s + 7 * r * s ^ 2 : ℤ) = 0 := by
    rw [hy] at hcurve
    dsimp only [u]
    push_cast
    field_simp [hs] at hcurve
    linear_combination -(s : ℚ) * hcurve
  have hp : p.Monic := by
    dsimp only [p]
    apply Polynomial.monic_X_pow_sub
    compute_degree
    norm_num
  have hroot : Polynomial.aeval u p = 0 := by
    dsimp only [p]
    simp only [map_sub, map_add, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C, map_pow]
    norm_num at hu ⊢
    linear_combination hu
  obtain ⟨U, hU, -⟩ := exists_integer_of_is_root_of_monic hp hroot
  exact ⟨U, by simpa [u, s] using hU⟩

private theorem common_divisor_source_dvd_seven
    {r s U T d : ℤ}
    (hrs : IsCoprime r s)
    (hT : T = r + 4 * U + 7 * s)
    (hcurve : r * s * T = U ^ 3)
    (hdr : d ∣ r) (hdT : d ∣ T) :
    d ∣ (7 : ℤ) := by
  have hds : IsCoprime d s :=
    hrs.of_isCoprime_of_dvd_left hdr
  have hdU3 : d ∣ U ^ 3 := by
    rw [← hcurve]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdr s) T
  have hdlin : d ∣ 4 * U + 7 * s := by
    have hsub : d ∣ T - r := hdT.sub hdr
    convert hsub using 1
    rw [hT]
    ring
  have hd343s3 : d ∣ 343 * s ^ 3 := by
    have hid :
        (4 * U + 7 * s) *
            (16 * U ^ 2 - 28 * U * s + 49 * s ^ 2) =
          64 * U ^ 3 + 343 * s ^ 3 := by ring
    have hdsum : d ∣ 64 * U ^ 3 + 343 * s ^ 3 := by
      rw [← hid]
      exact dvd_mul_of_dvd_left hdlin _
    obtain ⟨a, ha⟩ := hdsum
    obtain ⟨b, hb⟩ : d ∣ 64 * U ^ 3 := by
      simpa [mul_comm] using dvd_mul_of_dvd_right hdU3 64
    refine ⟨a - b, ?_⟩
    linear_combination ha - hb
  have hd343 : d ∣ (343 : ℤ) :=
    hds.pow_right.dvd_of_dvd_mul_right hd343s3
  by_cases hd0 : d = 0
  · subst d
    norm_num at hd343
  have hdabs : d.natAbs ∣ 343 := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd343
  have hdabs' : d.natAbs ∣ 7 ^ 3 := by
    norm_num at hdabs ⊢
    exact hdabs
  obtain ⟨k, hk, hkval⟩ :=
    (Nat.dvd_prime_pow Nat.prime_seven).mp hdabs'
  have hnot49 : ¬ (49 : ℤ) ∣ d := by
    intro h49d
    have h49r : (49 : ℤ) ∣ r := h49d.trans hdr
    have h49T : (49 : ℤ) ∣ T := h49d.trans hdT
    have h2401U3 : (2401 : ℤ) ∣ U ^ 3 := by
      obtain ⟨r', hr'⟩ := h49r
      obtain ⟨T', hT'⟩ := h49T
      refine ⟨r' * s * T', ?_⟩
      rw [← hcurve, hr', hT']
      ring
    have h7U : (7 : ℤ) ∣ U := by
      apply Int.Prime.dvd_pow' Nat.prime_seven
      exact (show (7 : ℤ) ∣ 2401 by norm_num).trans h2401U3
    obtain ⟨u, hu⟩ := h7U
    obtain ⟨q, hq⟩ := h2401U3
    have huCube : u ^ 3 = 7 * q := by
      apply mul_left_cancel₀ (show (343 : ℤ) ≠ 0 by norm_num)
      calc
        343 * u ^ 3 = U ^ 3 := by rw [hu]; ring
        _ = 2401 * q := hq
        _ = 343 * (7 * q) := by ring
    have h7u : (7 : ℤ) ∣ u := by
      apply Int.Prime.dvd_pow' Nat.prime_seven
      exact ⟨q, huCube⟩
    obtain ⟨u', hu'⟩ := h7u
    have h49U : (49 : ℤ) ∣ U := by
      refine ⟨u', ?_⟩
      rw [hu, hu']
      ring
    have h49lin : (49 : ℤ) ∣ 4 * U + 7 * s := by
      have hsub : (49 : ℤ) ∣ T - r := h49T.sub h49r
      convert hsub using 1
      rw [hT]
      ring
    have h49sevenS : (49 : ℤ) ∣ 7 * s := by
      obtain ⟨a, ha⟩ := h49lin
      obtain ⟨b, hb⟩ : (49 : ℤ) ∣ 4 * U := by
        simpa [mul_comm] using dvd_mul_of_dvd_right h49U 4
      refine ⟨a - b, ?_⟩
      linear_combination ha - hb
    obtain ⟨q, hq⟩ := h49sevenS
    have h7s : (7 : ℤ) ∣ s := by
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ (show (7 : ℤ) ≠ 0 by norm_num)
      calc
        7 * s = 49 * q := hq
        _ = 7 * (7 * q) := by ring
    have h7r : (7 : ℤ) ∣ r :=
      (show (7 : ℤ) ∣ 49 by norm_num).trans h49r
    have hunit : IsUnit (7 : ℤ) :=
      hrs.isUnit_of_dvd' h7r h7s
    rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h
  have hklt : k < 2 := by
    by_contra hknot
    have hk2 : 2 ≤ k := by omega
    have h49abs : 49 ∣ d.natAbs := by
      rw [hkval]
      simpa using (pow_dvd_pow (7 : ℕ) hk2)
    apply hnot49
    have h49cast : (49 : ℤ) ∣ (d.natAbs : ℤ) := by
      exact_mod_cast h49abs
    simpa [Int.natCast_natAbs] using h49cast
  have hkcases : k = 0 ∨ k = 1 := by omega
  rcases hkcases with rfl | rfl
  · have hdabs1 : d.natAbs = 1 := by simpa using hkval
    have hdunit : IsUnit d := by
      exact Int.isUnit_iff.mpr (Int.natAbs_eq_iff.mp hdabs1)
    exact hdunit.dvd
  · have hdseven : d.natAbs = 7 := by simpa using hkval
    have hdval : d = 7 ∨ d = -7 := by
      simpa using (Int.natAbs_eq_iff.mp hdseven)
    rcases hdval with rfl | rfl
    · exact dvd_rfl
    · norm_num

private theorem source_factor_coprime_denominator
    {r s U T : ℤ}
    (hrs : IsCoprime r s) (hs0 : s ≠ 0)
    (hT : T = r + 4 * U + 7 * s)
    (hcurve : r * s * T = U ^ 3) :
    IsCoprime T s := by
  apply isCoprime_of_prime_dvd
  · exact fun h ↦ hs0 h.2
  · intro p hp hpT hps
    have hpU3 : p ∣ U ^ 3 := by
      rw [← hcurve]
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right hps r) T
    have hpU : p ∣ U := hp.dvd_of_dvd_pow hpU3
    have hp4U : p ∣ 4 * U := by
      simpa [mul_comm] using dvd_mul_of_dvd_right hpU 4
    have hp7s : p ∣ 7 * s :=
      dvd_mul_of_dvd_right hps 7
    have hpr : p ∣ r := by
      obtain ⟨a, ha⟩ := hpT
      obtain ⟨b, hb⟩ := hp4U
      obtain ⟨c, hc⟩ := hp7s
      refine ⟨a - b - c, ?_⟩
      calc
        r = T - 4 * U - 7 * s := by rw [hT]; ring
        _ = p * (a - b - c) := by rw [ha, hb, hc]; ring
    exact hp.not_unit (hrs.isUnit_of_dvd' hpr hps)

private theorem scaled_source_equation
    {x y : ℚ}
    (hP : threeTorsionCurve.toAffine.Nonsingular x y)
    {U : ℤ} (hU : (y.den : ℚ) * x = U) :
    y.num * (y.den : ℤ) *
        (y.num + 4 * U + 7 * (y.den : ℤ)) = U ^ 3 := by
  let r : ℤ := y.num
  let s : ℤ := y.den
  have hs : (s : ℚ) ≠ 0 := by
    dsimp [s]
    exact_mod_cast y.den_ne_zero
  have hy : y = (r : ℚ) / (s : ℚ) := by
    simpa [r, s] using y.num_div_den.symm
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  norm_num [threeTorsionCurve] at hcurve
  have hQ :
      ((r * s * (r + 4 * U + 7 * s) : ℤ) : ℚ) =
        ((U ^ 3 : ℤ) : ℚ) := by
    rw [hy] at hcurve
    have hU' : (s : ℚ) * x = (U : ℚ) := by
      simpa [s] using hU
    push_cast
    field_simp [hs] at hcurve
    rw [← hU']
    linear_combination (s : ℚ) * hcurve
  exact_mod_cast hQ

def SourceThreeCubeClassBound : Prop :=
  ∀ {x y : ℚ},
    threeTorsionCurve.toAffine.Nonsingular x y → x ≠ 0 →
      ∃ t : ℚ, t ≠ 0 ∧
        (y = t ^ 3 ∨ y = 7 * t ^ 3 ∨ y = 49 * t ^ 3)

theorem sourceThreeCubeClassBound : SourceThreeCubeClassBound := by
  intro x y hP hx
  have hy0 : y ≠ 0 := by
    intro hy
    have hcurve := hP.1
    rw [WeierstrassCurve.Affine.equation_iff] at hcurve
    norm_num [threeTorsionCurve, hy] at hcurve
    exact hx (eq_zero_of_pow_eq_zero hcurve.symm)
  obtain ⟨U, hU⟩ := integral_scaled_abscissa hP
  let r : ℤ := y.num
  let s : ℤ := y.den
  let T : ℤ := r + 4 * U + 7 * s
  have hr0 : r ≠ 0 := by
    dsimp only [r]
    exact Rat.num_ne_zero.mpr hy0
  have hs0 : s ≠ 0 := by
    dsimp only [s]
    exact_mod_cast y.den_ne_zero
  have hrs : IsCoprime r s := by
    simpa [r, s] using Rat.isCoprime_num_den y
  have hT : T = r + 4 * U + 7 * s := rfl
  have hcurve : r * s * T = U ^ 3 := by
    simpa [r, s, T] using scaled_source_equation hP hU
  have hTs : IsCoprime T s :=
    source_factor_coprime_denominator hrs hs0 hT hcurve
  have hRTs : IsCoprime (r * T) s := hrs.mul_left hTs
  have hprod : (r * T) * s = U ^ 3 := by
    calc
      (r * T) * s = r * s * T := by ring
      _ = U ^ 3 := hcurve
  obtain ⟨e, he⟩ := Int.eq_pow_of_mul_eq_pow_odd_left (k := 3) hRTs.symm
    (by norm_num) (by simpa [mul_comm] using hprod)
  obtain ⟨w, hw⟩ :=
    Int.eq_pow_of_mul_eq_pow_odd_left (k := 3) hRTs (by norm_num) hprod
  have hgcd : GCDMonoid.gcd r T ∣ (7 : ℤ) :=
    common_divisor_source_dvd_seven hrs hT hcurve
      (GCDMonoid.gcd_dvd_left r T)
      (GCDMonoid.gcd_dvd_right r T)
  have he0 : e ≠ 0 := by
    intro hezero
    rw [hezero] at he
    norm_num at he
    exact hs0 he
  have hy : y = (r : ℚ) / (s : ℚ) := by
    simpa [r, s] using y.num_div_den.symm
  obtain ⟨d, hd | hd | hd⟩ :=
    cubeclass_of_gcd_dvd_seven hr0 hw hgcd
  · have hd0 : d ≠ 0 := by
      intro hdzero
      rw [hdzero] at hd
      norm_num at hd
      exact hr0 hd
    refine ⟨(d : ℚ) / (e : ℚ), div_ne_zero (by exact_mod_cast hd0)
      (by exact_mod_cast he0), Or.inl ?_⟩
    rw [hy, hd, he]
    push_cast
    field_simp [he0]
  · have hd0 : d ≠ 0 := by
      intro hdzero
      rw [hdzero] at hd
      norm_num at hd
      exact hr0 hd
    refine ⟨(d : ℚ) / (e : ℚ), div_ne_zero (by exact_mod_cast hd0)
      (by exact_mod_cast he0), Or.inr (Or.inl ?_)⟩
    rw [hy, hd, he]
    push_cast
    field_simp [he0]
  · have hd0 : d ≠ 0 := by
      intro hdzero
      rw [hdzero] at hd
      norm_num at hd
      exact hr0 hd
    refine ⟨(d : ℚ) / (e : ℚ), div_ne_zero (by exact_mod_cast hd0)
      (by exact_mod_cast he0), Or.inr (Or.inr ?_)⟩
    rw [hy, hd, he]
    push_cast
    field_simp [he0]

def TargetThreeCandidateSurjective : Prop :=
  Function.Surjective veluThreeCandidatePointFun

theorem exists_eq_three_nsmul_of_Y_eq_cube
    (htarget : TargetThreeCandidateSurjective)
    {x y t : ℚ}
    (hP : threeTorsionCurve.toAffine.Nonsingular x y)
    (ht : t ≠ 0) (hy : y = t ^ 3) :
    ∃ R : threeTorsionCurve.toAffine.Point,
      WeierstrassCurve.Affine.Point.some x y hP = (3 : ℕ) • R := by
  obtain ⟨Q, hQ⟩ := exists_dualCandidate_preimage_of_Y_eq_cube hP ht hy
  obtain ⟨R, hR⟩ := htarget Q
  refine ⟨R, ?_⟩
  calc
    WeierstrassCurve.Affine.Point.some x y hP =
        veluThreeDualCandidatePointFun Q := hQ.symm
    _ = veluThreeDualCandidatePointFun
          (veluThreeCandidatePointFun R) := by rw [hR]
    _ = (3 : ℕ) • R :=
      veluThreeDualCandidatePointFun_candidate R

private theorem two_nsmul_threeTorsionOrigin_eq_neg :
    (2 : ℕ) • threeTorsionOrigin = -threeTorsionOrigin := by
  have hthree : (3 : ℕ) • threeTorsionOrigin = 0 := by
    rw [← addOrderOf_threeTorsionOrigin]
    exact addOrderOf_nsmul_eq_zero threeTorsionOrigin
  calc
    (2 : ℕ) • threeTorsionOrigin =
        (3 : ℕ) • threeTorsionOrigin - threeTorsionOrigin := by abel
    _ = -threeTorsionOrigin := by rw [hthree]; simp

theorem threeCosetBound_of_descent_inputs
    (hsource : SourceThreeCubeClassBound)
    (htarget : TargetThreeCandidateSurjective) :
    ThreeCosetBound := by
  intro P
  cases P with
  | zero =>
      refine ⟨⟨0, by norm_num⟩, 0, ?_⟩
      simp [normalizedThreeRepresentative]
      rfl
  | some x y hP =>
      by_cases hx : x = 0
      · have hcandidate :
            veluThreeCandidatePointFun
              (WeierstrassCurve.Affine.Point.some x y hP) = 0 := by
          simp [veluThreeCandidatePointFun, hx]
          rfl
        rcases
            (veluThreeCandidatePointFun_eq_zero_iff
              (WeierstrassCurve.Affine.Point.some x y hP)).mp hcandidate with
          hzero | horigin | hnegOrigin
        · exact (WeierstrassCurve.Affine.Point.some_ne_zero hP hzero).elim
        · refine ⟨⟨1, by norm_num⟩, 0, ?_⟩
          simpa [normalizedThreeRepresentative] using horigin
        · refine ⟨⟨2, by norm_num⟩, 0, ?_⟩
          rw [hnegOrigin, normalizedThreeRepresentative]
          norm_num
          exact two_nsmul_threeTorsionOrigin_eq_neg.symm
      · obtain ⟨t, ht, hy | hy | hy⟩ := hsource hP hx
        · obtain ⟨R, hR⟩ :=
            exists_eq_three_nsmul_of_Y_eq_cube htarget hP ht hy
          refine ⟨⟨0, by norm_num⟩, R, ?_⟩
          simpa [normalizedThreeRepresentative] using hR
        · have hT : threeTorsionCurve.toAffine.Nonsingular 0 0 := by
            apply threeTorsionCurve.toAffine.equation_iff_nonsingular.mp
            norm_num [WeierstrassCurve.Affine.equation_iff,
              threeTorsionCurve]
          let x' : ℚ := threeTorsionCurve.toAffine.addX x 0
            (threeTorsionCurve.toAffine.slope x 0 y 0)
          let y' : ℚ := threeTorsionCurve.toAffine.addY x 0 y
            (threeTorsionCurve.toAffine.slope x 0 y 0)
          have hP' : threeTorsionCurve.toAffine.Nonsingular x' y' :=
            nonsingular_add hP hT (fun hxy => hx hxy.1)
          let t' : ℚ := -7 * t / x
          have ht' : t' ≠ 0 := by
            dsimp only [t']
            exact div_ne_zero (mul_ne_zero (by norm_num) ht) hx
          have hy' : y' = t' ^ 3 := by
            dsimp only [y', t']
            rw [addY_threeTorsionOrigin hP hx, hy]
            field_simp [hx]
            ring
          obtain ⟨R, hR⟩ :=
            exists_eq_three_nsmul_of_Y_eq_cube htarget hP' ht' hy'
          have hsum :
              WeierstrassCurve.Affine.Point.some x y hP +
                  threeTorsionOrigin = (3 : ℕ) • R := by
            calc
              WeierstrassCurve.Affine.Point.some x y hP +
                    threeTorsionOrigin =
                  WeierstrassCurve.Affine.Point.some x' y' hP' := by
                rw [threeTorsionOrigin]
                exact WeierstrassCurve.Affine.Point.add_of_X_ne hx
              _ = (3 : ℕ) • R := hR
          refine ⟨⟨2, by norm_num⟩, R, ?_⟩
          rw [normalizedThreeRepresentative]
          norm_num
          rw [two_nsmul_threeTorsionOrigin_eq_neg]
          calc
            WeierstrassCurve.Affine.Point.some x y hP =
                -threeTorsionOrigin +
                  (WeierstrassCurve.Affine.Point.some x y hP +
                    threeTorsionOrigin) := by abel
            _ = -threeTorsionOrigin + (3 : ℕ) • R := by rw [hsum]
        · have hnegT : threeTorsionCurve.toAffine.Nonsingular 0 (-7) := by
            apply threeTorsionCurve.toAffine.equation_iff_nonsingular.mp
            norm_num [WeierstrassCurve.Affine.equation_iff,
              threeTorsionCurve]
          let x' : ℚ := threeTorsionCurve.toAffine.addX x 0
            (threeTorsionCurve.toAffine.slope x 0 y (-7))
          let y' : ℚ := threeTorsionCurve.toAffine.addY x 0 y
            (threeTorsionCurve.toAffine.slope x 0 y (-7))
          have hP' : threeTorsionCurve.toAffine.Nonsingular x' y' :=
            nonsingular_add hP hnegT (fun hxy => hx hxy.1)
          have hy0 : y ≠ 0 := by rw [hy]; positivity
          let t' : ℚ := -7 * t * x / y
          have ht' : t' ≠ 0 := by
            dsimp only [t']
            exact div_ne_zero
              (mul_ne_zero (mul_ne_zero (by norm_num) ht) hx) hy0
          have hy' : y' = t' ^ 3 := by
            dsimp only [y', t']
            rw [addY_neg_threeTorsionOrigin_cubeClass hP hx hy0, hy]
            field_simp [hy0]
            ring
          obtain ⟨R, hR⟩ :=
            exists_eq_three_nsmul_of_Y_eq_cube htarget hP' ht' hy'
          have hsum :
              WeierstrassCurve.Affine.Point.some x y hP +
                  -threeTorsionOrigin = (3 : ℕ) • R := by
            calc
              WeierstrassCurve.Affine.Point.some x y hP +
                    -threeTorsionOrigin =
                  WeierstrassCurve.Affine.Point.some x' y' hP' := by
                rw [threeTorsionOrigin,
                  WeierstrassCurve.Affine.Point.neg_some]
                norm_num [WeierstrassCurve.Affine.negY,
                  threeTorsionCurve]
                exact WeierstrassCurve.Affine.Point.add_of_X_ne hx
              _ = (3 : ℕ) • R := hR
          refine ⟨⟨1, by norm_num⟩, R, ?_⟩
          rw [normalizedThreeRepresentative]
          norm_num
          calc
            WeierstrassCurve.Affine.Point.some x y hP =
                threeTorsionOrigin +
                  (WeierstrassCurve.Affine.Point.some x y hP +
                    -threeTorsionOrigin) := by abel
            _ = threeTorsionOrigin + (3 : ℕ) • R := by rw [hsum]

theorem threeCosetBound_of_targetCandidateSurjective
    (htarget : TargetThreeCandidateSurjective) :
    ThreeCosetBound :=
  threeCosetBound_of_descent_inputs sourceThreeCubeClassBound htarget

theorem targetThreeCandidateSurjective_of_finite
    [Finite veluThreeCandidateTarget.toAffine.Point] :
    TargetThreeCandidateSurjective := by
  intro P
  have hPzero : P = 0 :=
    veluThreeCandidateTarget_torsion_eq_zero P
      (isOfFinAddOrder_of_finite P)
  refine ⟨0, ?_⟩
  rw [veluThreeCandidatePointFun_zero, hPzero]

theorem optimalQuotientModel_rank_zero_of_three_descent_inputs
    (hsource : SourceThreeCubeClassBound)
    (htarget : TargetThreeCandidateSurjective) :
    Module.finrank ℤ optimalQuotientModel.toAffine.Point = 0 :=
  optimalQuotientModel_point_rank_zero_of_cosetBound
    (threeCosetBound_of_descent_inputs hsource htarget)

theorem optimalQuotientModel_finite_of_three_descent_inputs
    (hsource : SourceThreeCubeClassBound)
    (htarget : TargetThreeCandidateSurjective) :
    Finite optimalQuotientModel.toAffine.Point :=
  optimalQuotientModel_point_finite_of_cosetBound
    (threeCosetBound_of_descent_inputs hsource htarget)

theorem optimalQuotientModel_rank_zero_of_targetCandidateSurjective
    (htarget : TargetThreeCandidateSurjective) :
    Module.finrank ℤ optimalQuotientModel.toAffine.Point = 0 :=
  optimalQuotientModel_point_rank_zero_of_cosetBound
    (threeCosetBound_of_targetCandidateSurjective htarget)

theorem optimalQuotientModel_finite_of_targetCandidateSurjective
    (htarget : TargetThreeCandidateSurjective) :
    Finite optimalQuotientModel.toAffine.Point :=
  optimalQuotientModel_point_finite_of_cosetBound
    (threeCosetBound_of_targetCandidateSurjective htarget)

end MazurTorsion.OrderThirtyFive
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.X43 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D45 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionClassNumber.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial Module
open scoped Matrix

namespace MazurTorsion.XOneEighteenTwoDivisionClassNumber

noncomputable section

open MazurTorsion.XOneEighteenTwoDivisionArithmetic

private theorem coefficientPolynomial_monic : Q.cubicPolynomial.Monic := by
  simp only [Q.cubicPolynomial,
    MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial]
  monicity <;> norm_num

private def coefficientPowerBasis : PowerBasis ℚ Q.K :=
  AdjoinRoot.powerBasis' coefficientPolynomial_monic

private theorem twoDivisionPolynomial_monic : twoDivisionPolynomial.Monic := by
  simp only [twoDivisionPolynomial]
  monicity <;> norm_num

private def twoDivisionPowerBasis : PowerBasis ℚ F :=
  AdjoinRoot.powerBasis' twoDivisionPolynomial_monic

private theorem coefficientPowerBasis_minpolyGen :
    coefficientPowerBasis.minpolyGen = Q.cubicPolynomial := by
  rw [PowerBasis.minpolyGen_eq]
  have hroot : Polynomial.aeval Q.tau Q.cubicPolynomial = 0 := by
    simp only [Q.cubicPolynomial,
      MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial,
      map_sub, map_pow, aeval_X, map_mul, map_ofNat, map_one]
    linear_combination Q.tau_cubic
  exact (minpoly.eq_of_irreducible_of_monic Q.cubicPolynomial_irreducible
    hroot coefficientPolynomial_monic).symm

private theorem twoDivisionPowerBasis_minpolyGen :
    twoDivisionPowerBasis.minpolyGen = twoDivisionPolynomial := by
  rw [PowerBasis.minpolyGen_eq]
  have hroot : Polynomial.aeval sigma twoDivisionPolynomial = 0 := by
    simp only [twoDivisionPolynomial, map_sub, map_pow, aeval_X,
      map_mul, map_ofNat]
    linear_combination sigma_cubic
  exact (minpoly.eq_of_irreducible_of_monic twoDivisionPolynomial_irreducible
    hroot twoDivisionPolynomial_monic).symm

private theorem coefficientPowerBasis_dim : coefficientPowerBasis.dim = 3 := by
  rw [coefficientPowerBasis, AdjoinRoot.powerBasis'_dim]
  simp only [MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial]
  compute_degree!

private theorem twoDivisionPowerBasis_dim : twoDivisionPowerBasis.dim = 3 := by
  rw [twoDivisionPowerBasis, AdjoinRoot.powerBasis'_dim]
  exact twoDivisionPolynomial_natDegree

private theorem norm_cubic_derivative
    {L : Type*} [CommRing L] [Algebra ℚ L]
    (pb : PowerBasis ℚ L) (hdim : pb.dim = 3) (d : ℚ)
    (hmin : pb.minpolyGen = X ^ 3 - 3 * X - C d) :
    Algebra.norm ℚ (3 * pb.gen ^ 2 - 3) = 27 * (d ^ 2 - 4) := by
  rw [Algebra.norm_eq_matrix_det pb.basis]
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  rw [pb.leftMulMatrix, hmin]
  let e : Fin pb.dim ≃ Fin 3 := finCongr hdim
  let companion : Matrix (Fin pb.dim) (Fin pb.dim) ℚ :=
    fun i j ↦ if (j : ℕ) + 1 = pb.dim then
      -(X ^ 3 - 3 * X - C d).coeff i
    else if (i : ℕ) = j + 1 then 1 else 0
  change Matrix.det
    (algebraMap ℚ (Matrix (Fin pb.dim) (Fin pb.dim) ℚ) 3 *
        companion ^ 2 -
      algebraMap ℚ (Matrix (Fin pb.dim) (Fin pb.dim) ℚ) 3) = _
  have hcompanion :
      Matrix.reindexAlgEquiv ℚ ℚ e companion =
        !![0, 0, d; 1, 0, 3; 0, 1, 0] := by
    ext i j
    change companion (e.symm i) (e.symm j) = _
    fin_cases i <;> fin_cases j <;>
      simp [companion, e, hdim, coeff_sub, coeff_X_pow, coeff_X]
  conv_lhs => rw [← Matrix.det_reindexAlgEquiv ℚ (R := ℚ) e]
  rw [map_sub, map_mul, map_pow]
  rw [(Matrix.reindexAlgEquiv ℚ ℚ e).commutes 3, hcompanion]
  rw [Matrix.det_fin_three]
  simp [Matrix.algebraMap_matrix_apply, Matrix.mul_apply, pow_two]
  ring

private theorem coefficientPowerBasis_discriminant :
    Algebra.discr ℚ coefficientPowerBasis.basis = 81 := by
  rw [Algebra.discr_powerBasis_eq_norm]
  rw [coefficientPowerBasis.finrank, coefficientPowerBasis_dim,
    ← PowerBasis.minpolyGen_eq, coefficientPowerBasis_minpolyGen]
  simp only [Q.cubicPolynomial,
    MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial,
    derivative_sub, derivative_pow, derivative_X, derivative_mul,
    derivative_ofNat, derivative_one, mul_one, Nat.cast_ofNat,
    zero_mul, sub_zero]
  rw [show coefficientPowerBasis.gen = Q.tau by rfl]
  have hnorm := norm_cubic_derivative coefficientPowerBasis
    coefficientPowerBasis_dim 1 (by
      simpa only [Q.cubicPolynomial,
        MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial,
        C_1] using coefficientPowerBasis_minpolyGen)
  rw [show coefficientPowerBasis.gen = Q.tau by rfl] at hnorm
  norm_num at hnorm ⊢
  rw [map_ofNat]
  rw [hnorm]
  norm_num

private theorem twoDivisionPowerBasis_discriminant :
    Algebra.discr ℚ twoDivisionPowerBasis.basis = -2592 := by
  rw [Algebra.discr_powerBasis_eq_norm]
  rw [twoDivisionPowerBasis.finrank, twoDivisionPowerBasis_dim,
    ← PowerBasis.minpolyGen_eq, twoDivisionPowerBasis_minpolyGen]
  simp only [twoDivisionPolynomial, derivative_sub, derivative_pow,
    derivative_X, derivative_mul, derivative_ofNat, mul_one,
    Nat.cast_ofNat, zero_mul, sub_zero]
  rw [show twoDivisionPowerBasis.gen = sigma by rfl]
  have hnorm := norm_cubic_derivative twoDivisionPowerBasis
    twoDivisionPowerBasis_dim 10 (by
      simpa only [twoDivisionPolynomial, Polynomial.C_ofNat] using
        twoDivisionPowerBasis_minpolyGen)
  rw [show twoDivisionPowerBasis.gen = sigma by rfl] at hnorm
  norm_num at hnorm ⊢
  rw [map_ofNat]
  rw [hnorm]

private theorem coefficientField_finrank : Module.finrank ℚ Q.K = 3 := by
  rw [coefficientPowerBasis.finrank, coefficientPowerBasis_dim]

private theorem relativePolynomial_eq_map :
    twoDivisionPolynomial.map (algebraMap ℚ Q.K) = relativePolynomial := by
  norm_num [twoDivisionPolynomial, relativePolynomial]

theorem relativePolynomial_irreducible : Irreducible relativePolynomial := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [relativePolynomial_natDegree]
    norm_num
  · intro x hx
    have hxroot : Polynomial.aeval x twoDivisionPolynomial = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, relativePolynomial_eq_map]
      exact hx
    have hxroot' :
        Polynomial.aeval x (minpoly ℚ twoDivisionPowerBasis.gen) = 0 := by
      rw [← PowerBasis.minpolyGen_eq,
        twoDivisionPowerBasis_minpolyGen]
      exact hxroot
    let φ : F →ₐ[ℚ] Q.K := twoDivisionPowerBasis.lift x hxroot'
    have hφinj : Function.Injective φ := φ.toRingHom.injective
    have hfinrank : Module.finrank ℚ F = Module.finrank ℚ Q.K := by
      rw [finrank_F_over_rat, coefficientField_finrank]
    have hφsurj : Function.Surjective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        hfinrank).mp hφinj
    let e : F ≃ₐ[ℚ] Q.K := AlgEquiv.ofBijective φ ⟨hφinj, hφsurj⟩
    let mappedBasis : Basis (Fin twoDivisionPowerBasis.dim) ℚ Q.K :=
      twoDivisionPowerBasis.basis.map e.toLinearEquiv
    have hmapped_discriminant :
        Algebra.discr ℚ mappedBasis = -2592 := by
      rw [← twoDivisionPowerBasis_discriminant]
      calc
        Algebra.discr ℚ mappedBasis = Algebra.discr ℚ
            (e ∘ twoDivisionPowerBasis.basis) := by
          congr 1
        _ = Algebra.discr ℚ twoDivisionPowerBasis.basis :=
          (Algebra.discr_eq_discr_of_algEquiv
            twoDivisionPowerBasis.basis e).symm
    let coefficientBasis' : Basis (Fin twoDivisionPowerBasis.dim) ℚ Q.K :=
      coefficientPowerBasis.basis.reindex
        (coefficientPowerBasis.basis.indexEquiv mappedBasis)
    have hcoefficient_discriminant :
        Algebra.discr ℚ coefficientBasis' = 81 := by
      dsimp [coefficientBasis']
      rw [Basis.coe_reindex,
        Algebra.discr_reindex, coefficientPowerBasis_discriminant]
    have hchange :
        Algebra.discr ℚ mappedBasis =
          (coefficientBasis'.toMatrix mappedBasis).det ^ 2 *
            Algebra.discr ℚ coefficientBasis' := by
      convert! Algebra.discr_of_matrix_vecMul coefficientBasis'
        (coefficientBasis'.toMatrix mappedBasis) using 1
      rw [Basis.toMatrix_map_vecMul]
    rw [hmapped_discriminant, hcoefficient_discriminant] at hchange
    have hsquare :
        0 ≤ (coefficientBasis'.toMatrix mappedBasis).det ^ 2 := sq_nonneg _
    nlinarith

instance relativePolynomial_irreducibleFact :
    Fact (Irreducible relativePolynomial) :=
  ⟨relativePolynomial_irreducible⟩

instance compositumNumberField : NumberField M :=
  letI : Module.Finite Q.K M :=
    (AdjoinRoot.powerBasis' relativePolynomial_monic).finite
  NumberField.of_module_finite Q.K M

theorem finrank_M_over_rat : Module.finrank ℚ M = 9 := by
  rw [← Module.finrank_mul_finrank ℚ Q.K M, finrank_M_over_K,
    coefficientField_finrank]

end

end MazurTorsion.XOneEighteenTwoDivisionClassNumber
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D45 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D79 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenQuotientFiniteClassification.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.XOneEighteenQuotientFiniteClassification

noncomputable section

open MazurTorsion.XOneEighteenRealCubicQuotient
open MazurTorsion.XOneEighteenQuotientSevenTorsion
open MazurTorsion.XOneEighteenQuotientThreeTorsion
open MazurTorsion.XOneEighteenFinalQuotientFibers

theorem point_card_eq_seven [Finite quotientCurve.toAffine.Point]
    (hcard : Nat.card quotientCurve.toAffine.Point ∣ 21) :
    Nat.card quotientCurve.toAffine.Point = 7 := by
  have hseven : 7 ∣ Nat.card quotientCurve.toAffine.Point := by
    rw [← addOrderOf_generator]
    exact addOrderOf_dvd_natCard generator
  have hnotThree : ¬3 ∣ Nat.card quotientCurve.toAffine.Point := by
    intro hthree
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨P, hP⟩ :=
      exists_prime_addOrderOf_dvd_card' (G := quotientCurve.toAffine.Point)
        3 hthree
    have hsmul : (3 : ℕ) • P = 0 := by
      rw [← hP]
      exact addOrderOf_nsmul_eq_zero P
    have hzero := eq_zero_of_three_nsmul_eq_zero P hsmul
    rw [hzero, addOrderOf_zero] at hP
    norm_num at hP
  obtain ⟨k, hk⟩ := hseven
  have hkdiv : k ∣ 3 := by
    rw [hk] at hcard
    apply (mul_dvd_mul_iff_left (by norm_num : (7 : ℕ) ≠ 0)).mp
    simpa using hcard
  rcases (Nat.dvd_prime Nat.prime_three).mp hkdiv with hkone | hkthree
  · simpa [hkone] using hk
  · exfalso
    apply hnotThree
    rw [hk, hkthree]
    norm_num

theorem generatorMultiples_bijective
    [Finite quotientCurve.toAffine.Point]
    (hcard : Nat.card quotientCurve.toAffine.Point ∣ 21) :
    Function.Bijective
      (fun i : Fin 7 ↦ (i : ℕ) • generator) := by
  have hinj : Function.Injective
      (fun i : Fin 7 ↦ (i : ℕ) • generator) := by
    intro i j hij
    apply Fin.ext
    have hfinite : IsOfFinAddOrder generator := by
      rw [isOfFinAddOrder_iff_nsmul_eq_zero]
      exact ⟨7, by norm_num, seven_nsmul_generator⟩
    rw [hfinite.nsmul_eq_nsmul_iff_modEq, addOrderOf_generator] at hij
    exact Nat.ModEq.eq_of_lt_of_lt hij i.isLt j.isLt
  apply hinj.bijective_of_nat_card_le
  rw [Nat.card_fin, point_card_eq_seven hcard]

theorem point_eq_visible_multiple
    [Finite quotientCurve.toAffine.Point]
    (hcard : Nat.card quotientCurve.toAffine.Point ∣ 21)
    (P : quotientCurve.toAffine.Point) :
    P = 0 ∨ P = generator ∨ P = pointTwo ∨ P = pointThree ∨
      P = pointFour ∨ P = -pointTwo ∨ P = -generator := by
  obtain ⟨i, rfl⟩ := (generatorMultiples_bijective hcard).2 P
  fin_cases i <;>
    simp [one_nsmul generator, two_nsmul_generator_eq_pointTwo,
      three_nsmul_generator_eq_pointThree,
      four_nsmul_generator_eq_pointFour,
      five_nsmul_generator_eq_neg_pointTwo,
      six_nsmul_generator_eq_neg_generator]

theorem no_noncuspidal_point_of_point_card_dvd_twentyOne
    [Finite quotientCurve.toAffine.Point]
    (hcard : Nat.card quotientCurve.toAffine.Point ∣ 21)
    (x y : ℚ) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hcurve :
      y ^ 2 = MazurTorsion.Kubert.orderEighteenHyperellipticPolynomial x) :
    False := by
  have havoid := quotientX_not_mem_torsion_abscissas x hx0 hx1
  have hcases := point_eq_visible_multiple hcard (quotientPoint x y hcurve)
  rcases hcases with hzero | hgen | htwo | hthree | hfour | hfive | hsix
  · exact WeierstrassCurve.Affine.Point.some_ne_zero _ hzero
  · apply havoid.1
    have hcoords : quotientX x = (1 : K) ∧ quotientY x y = 0 := by
      simpa only [quotientPoint, generator,
        WeierstrassCurve.Affine.Point.some.injEq] using hgen
    exact hcoords.1
  · apply havoid.2.1
    have hcoords :
        quotientX x = 3 - tau ^ 2 ∧ quotientY x y = 2 - tau ^ 2 := by
      simpa only [quotientPoint, pointTwo,
        WeierstrassCurve.Affine.Point.some.injEq] using htwo
    exact hcoords.1
  · apply havoid.2.2
    have hcoords :
        quotientX x = 1 - tau ∧ quotientY x y = -tau ^ 2 + tau := by
      simpa only [quotientPoint, pointThree,
        WeierstrassCurve.Affine.Point.some.injEq] using hthree
    exact hcoords.1
  · apply havoid.2.2
    have hcoords : quotientX x = 1 - tau ∧ quotientY x y = -tau := by
      simpa only [quotientPoint, pointFour,
        WeierstrassCurve.Affine.Point.some.injEq] using hfour
    exact hcoords.1
  · apply havoid.2.1
    have hcoords : quotientX x = 3 - tau ^ 2 ∧
        quotientY x y = quotientCurve.toAffine.negY
          (3 - tau ^ 2) (2 - tau ^ 2) := by
      simpa only [quotientPoint, pointTwo,
        WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq] using hfive
    exact hcoords.1
  · apply havoid.1
    have hcoords : quotientX x = (1 : K) ∧
        quotientY x y = quotientCurve.toAffine.negY 1 0 := by
      simpa only [quotientPoint, generator,
        WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq] using hsix
    exact hcoords.1

end

end MazurTorsion.XOneEighteenQuotientFiniteClassification
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D79 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D42 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionNorms.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

namespace MazurTorsion.XOneEighteenTwoDivisionArithmetic

noncomputable section

private theorem tau_pow_four : Q.tau ^ 4 = 3 * Q.tau ^ 2 + Q.tau := by
  calc
    Q.tau ^ 4 = Q.tau * Q.tau ^ 3 := by ring
    _ = Q.tau * (3 * Q.tau + 1) := by rw [Q.tau_cubic]
    _ = 3 * Q.tau ^ 2 + Q.tau := by ring

private theorem tau_pow_five :
    Q.tau ^ 5 = Q.tau ^ 2 + 9 * Q.tau + 3 := by
  calc
    Q.tau ^ 5 = Q.tau * Q.tau ^ 4 := by ring
    _ = Q.tau * (3 * Q.tau ^ 2 + Q.tau) := by rw [tau_pow_four]
    _ = 3 * Q.tau ^ 3 + Q.tau ^ 2 := by ring
    _ = Q.tau ^ 2 + 9 * Q.tau + 3 := by rw [Q.tau_cubic]; ring

private theorem tau_pow_six :
    Q.tau ^ 6 = 9 * Q.tau ^ 2 + 6 * Q.tau + 1 := by
  calc
    Q.tau ^ 6 = (Q.tau ^ 3) ^ 2 := by ring
    _ = (3 * Q.tau + 1) ^ 2 := by rw [Q.tau_cubic]
    _ = 9 * Q.tau ^ 2 + 6 * Q.tau + 1 := by ring

theorem norm_alpha : Algebra.norm Q.K alpha = 2 := by
  rw [alpha, norm_quadraticElement]
  field_simp
  ring_nf
  simp only [tau_pow_six, tau_pow_five, tau_pow_four, Q.tau_cubic]
  ring

theorem norm_beta : Algebra.norm Q.K beta = 2 * Q.tau + 2 := by
  rw [beta, norm_quadraticElement]
  field_simp
  ring_nf
  simp only [tau_pow_six, tau_pow_five, tau_pow_four, Q.tau_cubic]
  ring

theorem norm_rho : Algebra.norm Q.K rho = -3 := by
  rw [rho, norm_quadraticElement]
  field_simp
  ring_nf
  simp only [tau_pow_six, tau_pow_four, Q.tau_cubic]
  ring

theorem norm_h1 : Algebra.norm Q.K h1 = 1 := by
  rw [h1, norm_quadraticElement]
  field_simp
  ring_nf
  simp only [tau_pow_six, tau_pow_five, tau_pow_four, Q.tau_cubic]
  ring

theorem norm_h2 : Algebra.norm Q.K h2 = 1 := by
  rw [h2, norm_quadraticElement]
  field_simp
  ring_nf
  simp only [tau_pow_six, tau_pow_five, tau_pow_four, Q.tau_cubic]
  ring

theorem norm_h3 : Algebra.norm Q.K h3 = 4 := by
  rw [h3, norm_quadraticElement]
  field_simp
  ring_nf
  simp only [tau_pow_six, tau_pow_four, Q.tau_cubic]
  ring

theorem norm_h4 :
    Algebra.norm Q.K h4 = 4 * (-Q.tau ^ 2 + Q.tau + 4) := by
  rw [h4, norm_quadraticElement]
  field_simp
  ring_nf
  simp only [tau_pow_six, tau_pow_four]
  ring

theorem four_mul_neg_tau_sq_add_tau_add_four_eq_square :
    4 * (-Q.tau ^ 2 + Q.tau + 4) = (2 * (Q.tau ^ 2 - 2)) ^ 2 := by
  rw [show (2 * (Q.tau ^ 2 - 2)) ^ 2 =
    4 * Q.tau ^ 4 - 16 * Q.tau ^ 2 + 16 by ring, tau_pow_four]
  ring

theorem norm_h4_eq_square :
    Algebra.norm Q.K h4 = (2 * (Q.tau ^ 2 - 2)) ^ 2 := by
  rw [norm_h4, four_mul_neg_tau_sq_add_tau_add_four_eq_square]

theorem kernel_generators_have_square_norm :
    (∃ z : Q.K, Algebra.norm Q.K h1 = z ^ 2) ∧
      (∃ z : Q.K, Algebra.norm Q.K h2 = z ^ 2) ∧
      (∃ z : Q.K, Algebra.norm Q.K h3 = z ^ 2) ∧
      (∃ z : Q.K, Algebra.norm Q.K h4 = z ^ 2) := by
  refine ⟨⟨1, by simpa using norm_h1⟩, ?_⟩
  refine ⟨⟨1, by simpa using norm_h2⟩, ?_⟩
  refine ⟨⟨2, ?_⟩, ⟨2 * (Q.tau ^ 2 - 2), norm_h4_eq_square⟩⟩
  rw [norm_h3]
  norm_num

end

end MazurTorsion.XOneEighteenTwoDivisionArithmetic
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D42 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.NEval2 === -/
section
/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. The diagonal exclusion uses
   the elementary parity of primitive integral homogeneous coordinates.
-/

/- MazurTorsion/Kubert/OrderSevenIsogenyDoublingCertificateEval2.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

namespace MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal

private lemma eval_8 (d : ℚ) : EvalCertificate d 8 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_9 (d : ℚ) : EvalCertificate d 9 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_10 (d : ℚ) : EvalCertificate d 10 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_11 (d : ℚ) : EvalCertificate d 11 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

theorem evalBlock2 (d : ℚ) (i : Fin 4) :
    EvalCertificate d ((i : ℚ) + 8) := by
  fin_cases i
  · (convert eval_8 d using 1; norm_num)
  · (convert eval_9 d using 1; norm_num)
  · (convert eval_10 d using 1; norm_num)
  · (convert eval_11 d using 1; norm_num)

end MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.NEval2 === -/
