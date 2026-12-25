import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U43
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U45
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U59
import Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzVC

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB17.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D47 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionSmallPrimes.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial Module
open scoped Matrix

namespace MazurTorsion.XOneEighteenTwoDivisionSmallPrimes

noncomputable section

open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionClassNumber
open NumberField Ideal RingOfIntegers UniqueFactorizationMonoid

theorem coefficientPolynomial_monic : Q.cubicPolynomial.Monic := by
  simp only [Q.cubicPolynomial,
    MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial]
  monicity <;> norm_num

def coefficientPowerBasis : PowerBasis ℚ Q.K :=
  AdjoinRoot.powerBasis' coefficientPolynomial_monic

theorem twoDivisionPolynomial_monic : twoDivisionPolynomial.Monic := by
  simp only [twoDivisionPolynomial]
  monicity <;> norm_num

def twoDivisionPowerBasis : PowerBasis ℚ F :=
  AdjoinRoot.powerBasis' twoDivisionPolynomial_monic

theorem coefficientPowerBasis_minpolyGen :
    coefficientPowerBasis.minpolyGen = Q.cubicPolynomial := by
  rw [PowerBasis.minpolyGen_eq]
  have hroot : Polynomial.aeval Q.tau Q.cubicPolynomial = 0 := by
    simp only [Q.cubicPolynomial,
      MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial,
      map_sub, map_pow, aeval_X, map_mul, map_ofNat, map_one]
    linear_combination Q.tau_cubic
  exact (minpoly.eq_of_irreducible_of_monic Q.cubicPolynomial_irreducible
    hroot coefficientPolynomial_monic).symm

theorem twoDivisionPowerBasis_minpolyGen :
    twoDivisionPowerBasis.minpolyGen = twoDivisionPolynomial := by
  rw [PowerBasis.minpolyGen_eq]
  have hroot : Polynomial.aeval sigma twoDivisionPolynomial = 0 := by
    simp only [twoDivisionPolynomial, map_sub, map_pow, aeval_X,
      map_mul, map_ofNat]
    linear_combination sigma_cubic
  exact (minpoly.eq_of_irreducible_of_monic twoDivisionPolynomial_irreducible
    hroot twoDivisionPolynomial_monic).symm

theorem coefficientPowerBasis_dim : coefficientPowerBasis.dim = 3 := by
  rw [coefficientPowerBasis, AdjoinRoot.powerBasis'_dim]
  simp only [MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial]
  compute_degree!

theorem twoDivisionPowerBasis_dim : twoDivisionPowerBasis.dim = 3 := by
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

theorem coefficientPowerBasis_discriminant :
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

theorem twoDivisionPowerBasis_discriminant :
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

def coefficientPolynomialInt : Polynomial ℤ := X ^ 3 - 3 * X - 1

theorem coefficientPolynomialInt_monic : coefficientPolynomialInt.Monic := by
  simp only [coefficientPolynomialInt]
  monicity <;> norm_num

theorem coefficientPolynomialInt_irreducible :
    Irreducible coefficientPolynomialInt := by
  apply coefficientPolynomialInt_monic.irreducible_of_irreducible_map
    (algebraMap ℤ ℚ)
  rw [show coefficientPolynomialInt.map (algebraMap ℤ ℚ) =
    Q.cubicPolynomial by
      norm_num [coefficientPolynomialInt, Q.cubicPolynomial,
        MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial]]
  exact Q.cubicPolynomial_irreducible

private theorem coefficientPolynomialInt_aeval_tau :
    Polynomial.aeval Q.tau coefficientPolynomialInt = 0 := by
  simp only [coefficientPolynomialInt, map_sub, map_pow, aeval_X,
    map_mul, map_ofNat, map_one]
  linear_combination Q.tau_cubic

def coefficientInteger : 𝓞 Q.K :=
  ⟨Q.tau, ⟨coefficientPolynomialInt, coefficientPolynomialInt_monic,
    coefficientPolynomialInt_aeval_tau⟩⟩

theorem coefficientInteger_minpoly :
    minpoly ℤ coefficientInteger = coefficientPolynomialInt := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  have hfield := minpoly.isIntegrallyClosed_eq_field_fractions ℚ Q.K
    coefficientInteger.isIntegral
  have hmin := coefficientPowerBasis_minpolyGen
  rw [PowerBasis.minpolyGen_eq] at hmin
  change minpoly ℚ Q.tau = Q.cubicPolynomial at hmin
  rw [← hfield]
  change minpoly ℚ Q.tau = _
  rw [hmin]
  norm_num [coefficientInteger, coefficientPolynomialInt, Q.cubicPolynomial,
    MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial]

def twoDivisionPolynomialInt : Polynomial ℤ := X ^ 3 - 3 * X - 10

theorem twoDivisionPolynomialInt_monic : twoDivisionPolynomialInt.Monic := by
  simp only [twoDivisionPolynomialInt]
  monicity <;> norm_num

theorem twoDivisionPolynomialInt_irreducible :
    Irreducible twoDivisionPolynomialInt := by
  apply twoDivisionPolynomialInt_monic.irreducible_of_irreducible_map
    (algebraMap ℤ ℚ)
  rw [show twoDivisionPolynomialInt.map (algebraMap ℤ ℚ) =
    twoDivisionPolynomial by
      norm_num [twoDivisionPolynomialInt, twoDivisionPolynomial]]
  exact twoDivisionPolynomial_irreducible

private theorem twoDivisionPolynomialInt_aeval_sigma :
    Polynomial.aeval sigma twoDivisionPolynomialInt = 0 := by
  simp only [twoDivisionPolynomialInt, map_sub, map_pow, aeval_X,
    map_mul, map_ofNat]
  linear_combination sigma_cubic

def twoDivisionInteger : 𝓞 F :=
  ⟨sigma, ⟨twoDivisionPolynomialInt, twoDivisionPolynomialInt_monic,
    twoDivisionPolynomialInt_aeval_sigma⟩⟩

theorem twoDivisionInteger_minpoly :
    minpoly ℤ twoDivisionInteger = twoDivisionPolynomialInt := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  have hfield := minpoly.isIntegrallyClosed_eq_field_fractions ℚ F
    twoDivisionInteger.isIntegral
  have hmin := twoDivisionPowerBasis_minpolyGen
  rw [PowerBasis.minpolyGen_eq] at hmin
  change minpoly ℚ sigma = twoDivisionPolynomial at hmin
  rw [← hfield]
  change minpoly ℚ sigma = _
  rw [hmin]
  norm_num [twoDivisionInteger, twoDivisionPolynomialInt, twoDivisionPolynomial]

private theorem integer_discriminant_mem_conductor
    {L : Type*} [Field L] [NumberField L]
    (B : PowerBasis ℚ L) (theta : 𝓞 L)
    (hgen : B.gen = (theta : L)) (d : ℤ)
    (hdisc : Algebra.discr ℚ B.basis = (d : ℚ)) :
    (d : 𝓞 L) ∈ conductor ℤ theta := by
  have hfield :
      algebraMap (𝓞 L) L (d : 𝓞 L) ∈
        IsLocalization.coeSubmodule L (conductor ℤ theta) := by
    rw [mem_coeSubmodule_conductor]
    intro z
    have hz := Algebra.discr_mul_isIntegral_mem_adjoin ℚ
      (B := B) (by simpa only [hgen] using theta.isIntegral_coe)
      z.isIntegral_coe
    rw [hdisc] at hz
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_intCast,
      hgen, Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ ℚ L] using hz
  obtain ⟨z, hz, hzmap⟩ :=
    (IsLocalization.mem_coeSubmodule L (conductor ℤ theta)).mp hfield
  have hz' : z = (d : 𝓞 L) := RingOfIntegers.coe_injective hzmap
  simpa only [hz'] using hz

theorem coefficient_discriminant_mem_conductor :
    (81 : 𝓞 Q.K) ∈ conductor ℤ coefficientInteger := by
  apply integer_discriminant_mem_conductor coefficientPowerBasis
    coefficientInteger (by rfl) 81
  exact coefficientPowerBasis_discriminant

theorem twoDivision_discriminant_mem_conductor :
    ((-2592 : ℤ) : 𝓞 F) ∈ conductor ℤ twoDivisionInteger := by
  apply integer_discriminant_mem_conductor twoDivisionPowerBasis
    twoDivisionInteger (by rfl) (-2592)
  exact twoDivisionPowerBasis_discriminant

private theorem not_dvd_exponent_of_mem_conductor_of_isCoprime
    {L : Type*} [Field L] [NumberField L] (theta : 𝓞 L)
    {p : ℕ} [Fact p.Prime] (d : ℤ)
    (hd : (d : 𝓞 L) ∈ conductor ℤ theta)
    (hcop : IsCoprime d (p : ℤ)) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent theta := by
  rw [RingOfIntegers.not_dvd_exponent_iff]
  have hspan : Ideal.span {d} ≤
      Ideal.comap (algebraMap ℤ (𝓞 L)) (conductor ℤ theta) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    change algebraMap ℤ (𝓞 L) d ∈ conductor ℤ theta at hd
    exact hd
  exact ((Ideal.isCoprime_span_singleton_iff d (p : ℤ)).mpr hcop).codisjoint.mono_left hspan

def coefficientPolynomialMod (p : ℕ) : Polynomial (ZMod p) :=
  X ^ 3 - 3 * X - 1

def twoDivisionPolynomialMod (p : ℕ) : Polynomial (ZMod p) :=
  X ^ 3 - 3 * X - 10

theorem coefficientPolynomialInt_map_zmod (p : ℕ) :
    coefficientPolynomialInt.map (Int.castRingHom (ZMod p)) =
      coefficientPolynomialMod p := by
  norm_num [coefficientPolynomialInt, coefficientPolynomialMod]

theorem twoDivisionPolynomialInt_map_zmod (p : ℕ) :
    twoDivisionPolynomialInt.map (Int.castRingHom (ZMod p)) =
      twoDivisionPolynomialMod p := by
  norm_num [twoDivisionPolynomialInt, twoDivisionPolynomialMod]

private theorem coefficientPolynomialMod_irreducible_of_no_root
    {p : ℕ} [Fact p.Prime]
    (hroot : ∀ z : ZMod p, ¬ Polynomial.IsRoot (coefficientPolynomialMod p) z) :
    Irreducible (coefficientPolynomialMod p) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ hroot
  have hdegree : (coefficientPolynomialMod p).natDegree = 3 := by
    simp only [coefficientPolynomialMod]
    compute_degree!
  rw [hdegree]
  norm_num

private theorem twoDivisionPolynomialMod_irreducible_of_no_root
    {p : ℕ} [Fact p.Prime]
    (hroot : ∀ z : ZMod p, ¬ Polynomial.IsRoot (twoDivisionPolynomialMod p) z) :
    Irreducible (twoDivisionPolynomialMod p) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ hroot
  have hdegree : (twoDivisionPolynomialMod p).natDegree = 3 := by
    simp only [twoDivisionPolynomialMod]
    compute_degree!
  rw [hdegree]
  norm_num

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem coefficientPolynomialMod_five_irreducible :
    Irreducible (coefficientPolynomialMod 5) := by
  apply coefficientPolynomialMod_irreducible_of_no_root
  intro z
  unfold Polynomial.IsRoot
  simp only [coefficientPolynomialMod, eval_sub, eval_pow, eval_X,
    eval_mul, eval_ofNat, eval_one]
  fin_cases z <;> decide

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem coefficientPolynomialMod_seven_irreducible :
    Irreducible (coefficientPolynomialMod 7) := by
  apply coefficientPolynomialMod_irreducible_of_no_root
  intro z
  unfold Polynomial.IsRoot
  simp only [coefficientPolynomialMod, eval_sub, eval_pow, eval_X,
    eval_mul, eval_ofNat, eval_one]
  fin_cases z <;> decide

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

theorem coefficientPolynomialMod_eleven_irreducible :
    Irreducible (coefficientPolynomialMod 11) := by
  apply coefficientPolynomialMod_irreducible_of_no_root
  intro z
  unfold Polynomial.IsRoot
  simp only [coefficientPolynomialMod, eval_sub, eval_pow, eval_X,
    eval_mul, eval_ofNat, eval_one]
  fin_cases z <;> decide

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

theorem coefficientPolynomialMod_thirteen_irreducible :
    Irreducible (coefficientPolynomialMod 13) := by
  apply coefficientPolynomialMod_irreducible_of_no_root
  intro z
  unfold Polynomial.IsRoot
  simp only [coefficientPolynomialMod, eval_sub, eval_pow, eval_X,
    eval_mul, eval_ofNat, eval_one]
  fin_cases z <;> decide

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

theorem twoDivisionPolynomialMod_seventeen_irreducible :
    Irreducible (twoDivisionPolynomialMod 17) := by
  apply twoDivisionPolynomialMod_irreducible_of_no_root
  intro z
  unfold Polynomial.IsRoot
  simp only [twoDivisionPolynomialMod, eval_sub, eval_pow, eval_X,
    eval_mul, eval_ofNat]
  fin_cases z <;> decide

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

theorem twoDivisionPolynomialMod_nineteen_irreducible :
    Irreducible (twoDivisionPolynomialMod 19) := by
  apply twoDivisionPolynomialMod_irreducible_of_no_root
  intro z
  unfold Polynomial.IsRoot
  simp only [twoDivisionPolynomialMod, eval_sub, eval_pow, eval_X,
    eval_mul, eval_ofNat]
  fin_cases z <;> decide

local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

theorem coefficientPolynomialMod_twentythree_irreducible :
    Irreducible (coefficientPolynomialMod 23) := by
  apply coefficientPolynomialMod_irreducible_of_no_root
  intro z
  unfold Polynomial.IsRoot
  simp only [coefficientPolynomialMod, eval_sub, eval_pow, eval_X,
    eval_mul, eval_ofNat, eval_one]
  fin_cases z <;> decide

local instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩

theorem coefficientPolynomialMod_twentynine_irreducible :
    Irreducible (coefficientPolynomialMod 29) := by
  apply coefficientPolynomialMod_irreducible_of_no_root
  intro z
  unfold Polynomial.IsRoot
  simp only [coefficientPolynomialMod, eval_sub, eval_pow, eval_X,
    eval_mul, eval_ofNat, eval_one]
  fin_cases z <;> decide

local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩

theorem coefficientPolynomialMod_thirtyone_irreducible :
    Irreducible (coefficientPolynomialMod 31) := by
  apply coefficientPolynomialMod_irreducible_of_no_root
  intro z
  unfold Polynomial.IsRoot
  simp only [coefficientPolynomialMod, eval_sub, eval_pow, eval_X,
    eval_mul, eval_ofNat, eval_one]
  fin_cases z <;> decide

private theorem inertiaDeg_eq_natDegree_of_irreducible_mod
    {L : Type*} [Field L] [NumberField L] (theta : 𝓞 L)
    {p : ℕ} [Fact p.Prime]
    (hexponent : ¬ p ∣ NumberField.RingOfIntegers.exponent theta)
    (hirr : Irreducible
      ((minpoly ℤ theta).map (Int.castRingHom (ZMod p))))
    (P : Ideal (𝓞 L))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 L)) :
    P.inertiaDeg ℤ =
      ((minpoly ℤ theta).map (Int.castRingHom (ZMod p))).natDegree := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexponent
  have hfactor := (e ⟨P, hP⟩).2
  have hdegree :=
    NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
      hexponent hfactor
  simp only [Subtype.coe_eta] at hdegree
  change (e ⟨P, hP⟩ : Polynomial (ZMod p)) ∈
      (normalizedFactors
        ((minpoly ℤ theta).map (Int.castRingHom (ZMod p)))).toFinset at hfactor
  rw [normalizedFactors_irreducible hirr,
    (minpoly.monic theta.isIntegral).map
      (Int.castRingHom (ZMod p)) |>.normalize_eq_self] at hfactor
  simp only [Multiset.toFinset_singleton, Finset.mem_singleton] at hfactor
  rw [hfactor] at hdegree
  have heq := e.symm_apply_apply ⟨P, hP⟩
  have hideal :
      ((e.symm (e ⟨P, hP⟩)).1 : Ideal (𝓞 L)) = P :=
    congrArg Subtype.val heq
  rw [hideal] at hdegree
  exact hdegree

private theorem coefficient_inertiaDeg_eq_three
    {p : ℕ} [Fact p.Prime]
    (hcop : IsCoprime (81 : ℤ) (p : ℤ))
    (hirr : Irreducible (coefficientPolynomialMod p))
    (P : Ideal (𝓞 Q.K))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 Q.K)) :
    P.inertiaDeg ℤ = 3 := by
  have hexponent : ¬ p ∣ NumberField.RingOfIntegers.exponent coefficientInteger :=
    not_dvd_exponent_of_mem_conductor_of_isCoprime coefficientInteger 81
      coefficient_discriminant_mem_conductor hcop
  have hirr' : Irreducible
      ((minpoly ℤ coefficientInteger).map (Int.castRingHom (ZMod p))) := by
    rw [coefficientInteger_minpoly, coefficientPolynomialInt_map_zmod]
    exact hirr
  have hdegree := inertiaDeg_eq_natDegree_of_irreducible_mod
    coefficientInteger hexponent hirr' P hP
  rw [coefficientInteger_minpoly, coefficientPolynomialInt_map_zmod] at hdegree
  have hnatDegree : (coefficientPolynomialMod p).natDegree = 3 := by
    simp only [coefficientPolynomialMod]
    compute_degree!
  exact hdegree.trans hnatDegree

private theorem twoDivision_inertiaDeg_eq_three
    {p : ℕ} [Fact p.Prime]
    (hcop : IsCoprime ((-2592 : ℤ)) (p : ℤ))
    (hirr : Irreducible (twoDivisionPolynomialMod p))
    (P : Ideal (𝓞 F))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 F)) :
    P.inertiaDeg ℤ = 3 := by
  have hexponent : ¬ p ∣ NumberField.RingOfIntegers.exponent twoDivisionInteger :=
    not_dvd_exponent_of_mem_conductor_of_isCoprime twoDivisionInteger (-2592)
      twoDivision_discriminant_mem_conductor hcop
  have hirr' : Irreducible
      ((minpoly ℤ twoDivisionInteger).map (Int.castRingHom (ZMod p))) := by
    rw [twoDivisionInteger_minpoly, twoDivisionPolynomialInt_map_zmod]
    exact hirr
  have hdegree := inertiaDeg_eq_natDegree_of_irreducible_mod
    twoDivisionInteger hexponent hirr' P hP
  rw [twoDivisionInteger_minpoly, twoDivisionPolynomialInt_map_zmod] at hdegree
  have hnatDegree : (twoDivisionPolynomialMod p).natDegree = 3 := by
    simp only [twoDivisionPolynomialMod]
    compute_degree!
  exact hdegree.trans hnatDegree

private theorem s_isRoot_twoDivisionPolynomial :
    Polynomial.aeval s twoDivisionPolynomial = 0 := by
  simp only [twoDivisionPolynomial, map_sub, map_pow, aeval_X,
    map_mul, map_ofNat]
  linear_combination s_cubic

def twoDivisionEmbedding : F →ₐ[ℚ] M :=
  AdjoinRoot.liftAlgHom twoDivisionPolynomial (Algebra.ofId ℚ M) s
    s_isRoot_twoDivisionPolynomial

private theorem compositum_inertiaDeg_ge_three_via_coefficient
    {p : ℕ} [Fact p.Prime]
    (hcop : IsCoprime (81 : ℤ) (p : ℤ))
    (hirr : Irreducible (coefficientPolynomialMod p))
    (P : Ideal (𝓞 M))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 M)) :
    3 ≤ P.inertiaDeg ℤ := by
  letI : P.IsPrime := hP.1
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  let QP : Ideal (𝓞 Q.K) := P.under (𝓞 Q.K)
  have hQP : QP ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 Q.K) :=
    ⟨inferInstance, inferInstance⟩
  have hdegree : QP.inertiaDeg ℤ = 3 :=
    coefficient_inertiaDeg_eq_three hcop hirr QP hQP
  have htower := Ideal.inertiaDeg_tower (R := ℤ) QP P
  rw [hdegree] at htower
  exact Nat.le_of_dvd (P.inertiaDeg_pos ℤ) ⟨P.inertiaDeg (𝓞 Q.K), htower⟩

private theorem compositum_inertiaDeg_ge_three_via_twoDivision
    {p : ℕ} [Fact p.Prime]
    (hcop : IsCoprime (-2592 : ℤ) (p : ℤ))
    (hirr : Irreducible (twoDivisionPolynomialMod p))
    (P : Ideal (𝓞 M))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 M)) :
    3 ≤ P.inertiaDeg ℤ := by
  letI : Algebra F M := twoDivisionEmbedding.toRingHom.toAlgebra
  letI : IsScalarTower ℚ F M := IsScalarTower.of_algHom twoDivisionEmbedding
  letI : P.IsPrime := hP.1
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  let QP : Ideal (𝓞 F) := P.under (𝓞 F)
  have hQP : QP ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 F) :=
    ⟨inferInstance, inferInstance⟩
  have hdegree : QP.inertiaDeg ℤ = 3 :=
    twoDivision_inertiaDeg_eq_three hcop hirr QP hQP
  have htower := Ideal.inertiaDeg_tower (R := ℤ) QP P
  rw [hdegree] at htower
  exact Nat.le_of_dvd (P.inertiaDeg_pos ℤ) ⟨P.inertiaDeg (𝓞 F), htower⟩

theorem compositum_inertiaDeg_ge_three
    (p : ℕ) (hpIcc : p ∈ Finset.Icc 5 31) (hp : p.Prime)
    (P : Ideal (𝓞 M))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 M)) :
    3 ≤ P.inertiaDeg ℤ := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpLower : 5 ≤ p := Finset.mem_Icc.mp hpIcc |>.1
  have hpUpper : p ≤ 31 := Finset.mem_Icc.mp hpIcc |>.2
  interval_cases p <;> norm_num at hp
  · exact compositum_inertiaDeg_ge_three_via_coefficient
      (by norm_num) coefficientPolynomialMod_five_irreducible P hP
  · exact compositum_inertiaDeg_ge_three_via_coefficient
      (by norm_num) coefficientPolynomialMod_seven_irreducible P hP
  · exact compositum_inertiaDeg_ge_three_via_coefficient
      (by norm_num) coefficientPolynomialMod_eleven_irreducible P hP
  · exact compositum_inertiaDeg_ge_three_via_coefficient
      (by norm_num) coefficientPolynomialMod_thirteen_irreducible P hP
  · exact compositum_inertiaDeg_ge_three_via_twoDivision
      (by norm_num) twoDivisionPolynomialMod_seventeen_irreducible P hP
  · exact compositum_inertiaDeg_ge_three_via_twoDivision
      (by norm_num) twoDivisionPolynomialMod_nineteen_irreducible P hP
  · exact compositum_inertiaDeg_ge_three_via_coefficient
      (by norm_num) coefficientPolynomialMod_twentythree_irreducible P hP
  · exact compositum_inertiaDeg_ge_three_via_coefficient
      (by norm_num) coefficientPolynomialMod_twentynine_irreducible P hP
  · exact compositum_inertiaDeg_ge_three_via_coefficient
      (by norm_num) coefficientPolynomialMod_thirtyone_irreducible P hP

theorem thirtyone_lt_absNorm_of_mem_primesOver
    (p : ℕ) (hpIcc : p ∈ Finset.Icc 5 31) (hp : p.Prime)
    (P : Ideal (𝓞 M))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 M)) :
    31 < P.absNorm := by
  letI : P.IsPrime := hP.1
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  rw [← Ideal.pow_inertiaDeg p P]
  have hdegree := compositum_inertiaDeg_ge_three p hpIcc hp P hP
  have hpge : 5 ≤ p := Finset.mem_Icc.mp hpIcc |>.1
  calc
    31 < p ^ 3 := lt_of_lt_of_le (by norm_num : 31 < 5 ^ 3)
      (Nat.pow_le_pow_left hpge 3)
    _ ≤ p ^ P.inertiaDeg ℤ := pow_le_pow_right' (by omega) hdegree

end

end MazurTorsion.XOneEighteenTwoDivisionSmallPrimes
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D47 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.X44 === -/
section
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
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.X44 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D49 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionPrimitive.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial Module

namespace MazurTorsion.XOneEighteenTwoDivisionPrimitive

noncomputable section

open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionClassNumber

def primitiveElement : M := t - s

def primitivePolynomial : Polynomial ℚ :=
  X ^ 9 - 18 * X ^ 7 + 27 * X ^ 6 + 81 * X ^ 5 -
    81 * X ^ 4 + 405 * X ^ 3 + 729 * X + 729

theorem primitivePolynomial_monic : primitivePolynomial.Monic := by
  simp only [primitivePolynomial]
  monicity <;> norm_num

theorem primitivePolynomial_natDegree :
    primitivePolynomial.natDegree = 9 := by
  simp only [primitivePolynomial]
  compute_degree!

theorem primitiveElement_root :
    Polynomial.aeval primitiveElement primitivePolynomial = 0 := by
  simp only [primitiveElement, primitivePolynomial, map_add, map_sub,
    map_mul, map_pow, map_ofNat, aeval_X]
  linear_combination
    (84 * s ^ 6 - 126 * s ^ 5 * t + 126 * s ^ 4 * t ^ 2 -
      252 * s ^ 4 - 84 * s ^ 3 * t ^ 3 + 378 * s ^ 3 * t -
      624 * s ^ 3 + 36 * s ^ 2 * t ^ 4 - 270 * s ^ 2 * t ^ 2 +
      441 * s ^ 2 * t - 9 * s * t ^ 5 + 99 * s * t ^ 3 -
      171 * s * t ^ 2 - 108 * s * t - 90 * s + t ^ 6 -
      15 * t ^ 4 + 28 * t ^ 3 + 36 * t ^ 2 - 12 * t + 541) *
        t_cubic +
    (-s ^ 6 + 9 * s ^ 5 * t - 36 * s ^ 4 * t ^ 2 + 15 * s ^ 4 +
      153 * s ^ 3 * t + 101 * s ^ 3 - 108 * s ^ 2 * t ^ 2 -
      198 * s ^ 2 * t - 36 * s ^ 2 + 171 * s * t ^ 2 +
      108 * s * t + 120 * s - 234 * t - 127) * s_cubic

def coefficientGeneratorPolynomial : Polynomial ℚ :=
  C (1 / 2673) *
    (1944 - 1944 * X + 2511 * X ^ 2 - 810 * X ^ 3 +
      135 * X ^ 4 + 216 * X ^ 5 - 72 * X ^ 6 - 6 * X ^ 7 +
      4 * X ^ 8)

theorem coefficientGenerator_reconstruction :
    Polynomial.aeval primitiveElement coefficientGeneratorPolynomial = t := by
  simp only [primitiveElement, coefficientGeneratorPolynomial, map_mul,
    aeval_C, map_add, map_sub, map_pow, map_ofNat, aeval_X]
  rw [map_div₀, map_one, map_ofNat]
  have helim :
      2673 * t -
        (1944 - 1944 * (t - s) + 2511 * (t - s) ^ 2 -
          810 * (t - s) ^ 3 + 135 * (t - s) ^ 4 +
          216 * (t - s) ^ 5 - 72 * (t - s) ^ 6 -
          6 * (t - s) ^ 7 + 4 * (t - s) ^ 8) = 0 := by
    linear_combination
      (224 * s ^ 5 - 280 * s ^ 4 * t + 210 * s ^ 4 +
        224 * s ^ 3 * t ^ 2 - 210 * s ^ 3 * t - 768 * s ^ 3 -
        112 * s ^ 2 * t ^ 3 + 126 * s ^ 2 * t ^ 2 +
        744 * s ^ 2 * t - 1894 * s ^ 2 + 32 * s * t ^ 4 -
        42 * s * t ^ 3 - 336 * s * t ^ 2 + 986 * s * t -
        510 * s - 4 * t ^ 5 + 6 * t ^ 4 + 60 * t ^ 3 -
        202 * t ^ 2 + 51 * t + 264) * t_cubic +
      (-4 * s ^ 5 + 32 * s ^ 4 * t - 6 * s ^ 4 -
        112 * s ^ 3 * t ^ 2 + 42 * s ^ 3 * t + 60 * s ^ 3 -
        126 * s ^ 2 * t ^ 2 + 336 * s ^ 2 * t + 382 * s ^ 2 -
        96 * s * t ^ 2 - 284 * s * t + 195 * s +
        256 * t ^ 2 - 546 * t + 168) * s_cubic
  linear_combination (-1 / 2673 : ℚ) * helim

theorem coefficientGenerator_mem_adjoin :
    t ∈ Algebra.adjoin ℚ ({primitiveElement} : Set M) := by
  rw [← coefficientGenerator_reconstruction]
  exact Polynomial.aeval_mem_adjoin_singleton ℚ primitiveElement

theorem relativeGenerator_mem_adjoin :
    s ∈ Algebra.adjoin ℚ ({primitiveElement} : Set M) := by
  have hu : primitiveElement ∈
      Algebra.adjoin ℚ ({primitiveElement} : Set M) :=
    Algebra.self_mem_adjoin_singleton ℚ primitiveElement
  have hsub := (Algebra.adjoin ℚ ({primitiveElement} : Set M)).sub_mem
    coefficientGenerator_mem_adjoin hu
  simpa only [primitiveElement, sub_sub_cancel] using hsub

theorem primitiveElement_adjoin_eq_top :
    Algebra.adjoin ℚ ({primitiveElement} : Set M) = ⊤ := by
  let A : Subalgebra ℚ M :=
    Algebra.adjoin ℚ ({primitiveElement} : Set M)
  have ht : t ∈ A := coefficientGenerator_mem_adjoin
  have hs : s ∈ A := relativeGenerator_mem_adjoin
  have hcoeff : ∀ a : Q.K, algebraMap Q.K M a ∈ A := by
    intro a
    induction a using AdjoinRoot.induction_on with
    | ih q =>
        induction q using Polynomial.induction_on with
        | C r =>
            simp only [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
            change algebraMap Q.K M (algebraMap ℚ Q.K r) ∈ A
            rw [← IsScalarTower.algebraMap_apply ℚ Q.K M]
            exact A.algebraMap_mem r
        | add p q hp hq =>
            simpa only [map_add] using A.add_mem hp hq
        | monomial n r hr =>
            simp only [map_mul, map_pow, AdjoinRoot.mk_C,
              AdjoinRoot.mk_X, ← AdjoinRoot.algebraMap_eq]
            change algebraMap Q.K M (algebraMap ℚ Q.K r) *
              t ^ (n + 1) ∈ A
            rw [← IsScalarTower.algebraMap_apply ℚ Q.K M]
            exact A.mul_mem (A.algebraMap_mem r) (A.pow_mem ht (n + 1))
  have hpolynomial : ∀ p : Polynomial Q.K,
      AdjoinRoot.mk relativePolynomial p ∈ A := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
        simpa only [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq] using
          hcoeff a
    | add p q hp hq =>
        simpa only [map_add] using A.add_mem hp hq
    | monomial n a ha =>
        simp only [map_mul, map_pow, AdjoinRoot.mk_C,
          AdjoinRoot.mk_X, ← AdjoinRoot.algebraMap_eq]
        simpa only [s] using
          A.mul_mem (hcoeff a) (A.pow_mem hs (n + 1))
  apply Algebra.eq_top_iff.2
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih p => exact hpolynomial p

theorem primitiveElement_isIntegral : IsIntegral ℚ primitiveElement :=
  ⟨primitivePolynomial, primitivePolynomial_monic, primitiveElement_root⟩

def primitivePowerBasis : PowerBasis ℚ M :=
  PowerBasis.ofAdjoinEqTop primitiveElement_isIntegral
    primitiveElement_adjoin_eq_top

@[simp]
theorem primitivePowerBasis_gen :
    primitivePowerBasis.gen = primitiveElement := by
  rw [primitivePowerBasis, PowerBasis.ofAdjoinEqTop_gen]

theorem primitiveElement_minpoly_natDegree :
    (minpoly ℚ primitiveElement).natDegree = 9 := by
  calc
    (minpoly ℚ primitiveElement).natDegree = primitivePowerBasis.dim := by
      simpa only [primitivePowerBasis_gen] using
        primitivePowerBasis.natDegree_minpoly
    _ = Module.finrank ℚ M := primitivePowerBasis.finrank.symm
    _ = 9 := finrank_M_over_rat

theorem primitiveElement_minpoly :
    minpoly ℚ primitiveElement = primitivePolynomial := by
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic primitiveElement_isIntegral)
    primitivePolynomial_monic
    (minpoly.dvd ℚ primitiveElement primitiveElement_root)
    (by rw [primitivePolynomial_natDegree,
      primitiveElement_minpoly_natDegree])).symm

theorem primitivePolynomial_irreducible :
    Irreducible primitivePolynomial := by
  rw [← primitiveElement_minpoly]
  exact minpoly.irreducible primitiveElement_isIntegral

private theorem primitiveRoot_satisfies_minpoly :
    Polynomial.aeval (AdjoinRoot.root primitivePolynomial)
      (minpoly ℚ primitivePowerBasis.gen) = 0 := by
  rw [primitivePowerBasis_gen, primitiveElement_minpoly]
  rw [aeval_def, AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.eval₂_root primitivePolynomial

private theorem primitivePowerBasis_root :
    Polynomial.aeval primitivePowerBasis.gen primitivePolynomial = 0 := by
  rw [primitivePowerBasis_gen]
  exact primitiveElement_root

def primitiveAdjoinRootEquiv :
    AdjoinRoot primitivePolynomial ≃ₐ[ℚ] M :=
  AdjoinRoot.equiv' primitivePolynomial primitivePowerBasis
    primitiveRoot_satisfies_minpoly primitivePowerBasis_root

instance primitivePolynomial_irreducibleFact :
    Fact (Irreducible primitivePolynomial) :=
  ⟨primitivePolynomial_irreducible⟩

end

end MazurTorsion.XOneEighteenTwoDivisionPrimitive
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D49 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D43 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenQuotientTwoDescentModel.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial WeierstrassCurve
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.XOneEighteenQuotientTwoDescentModel

noncomputable section

open MazurTorsion.XOneEighteenRealCubicQuotient
open MazurTorsion.XOneEighteenTwoDivisionArithmetic

abbrev K := MazurTorsion.XOneEighteenRealCubicQuotient.K

private theorem tau_pow_four : tau ^ 4 = 3 * tau ^ 2 + tau := by
  calc
    tau ^ 4 = tau * tau ^ 3 := by ring
    _ = 3 * tau ^ 2 + tau := by rw [tau_cubic]; ring

private theorem tau_pow_five : tau ^ 5 = tau ^ 2 + 9 * tau + 3 := by
  calc
    tau ^ 5 = tau * tau ^ 4 := by ring
    _ = tau * (3 * tau ^ 2 + tau) := by rw [tau_pow_four]
    _ = 3 * tau ^ 3 + tau ^ 2 := by ring
    _ = tau ^ 2 + 9 * tau + 3 := by rw [tau_cubic]; ring

private theorem tau_pow_six : tau ^ 6 = 9 * tau ^ 2 + 6 * tau + 1 := by
  calc
    tau ^ 6 = tau * tau ^ 5 := by ring
    _ = tau * (tau ^ 2 + 9 * tau + 3) := by rw [tau_pow_five]
    _ = tau ^ 3 + 9 * tau ^ 2 + 3 * tau := by ring
    _ = 9 * tau ^ 2 + 6 * tau + 1 := by rw [tau_cubic]; ring

def quotientToRationalChange : VariableChange K :=
  VariableChange.mk (Units.mk0 (3 : K) (by norm_num))
    (3 * tau ^ 2 + 3 * tau - 8) 1
    (12 * tau ^ 2 + 12 * tau - 10)

theorem quotientToRationalChange_smul :
    quotientToRationalChange • rationalModel = quotientCurve := by
  ext <;>
    norm_num [quotientToRationalChange, rationalModel, quotientCurve,
      WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆] <;>
    ring_nf <;>
    simp only [tau_pow_six, tau_pow_five, tau_pow_four, tau_cubic] <;>
    ring

def descentCurve : WeierstrassCurve K :=
  rationalModel.toCharNeTwoNF • rationalModel

private instance rationalModel_isElliptic : rationalModel.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [rationalModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem descentCurve_eq :
    descentCurve =
      (⟨0, -(3 : K) / 4, 0, (51 : K) / 2, (5 : K) / 4⟩ :
        WeierstrassCurve K) := by
  ext <;>
    norm_num [descentCurve, rationalModel,
      WeierstrassCurve.toCharNeTwoNF,
      WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆]

instance descentCurve_isElliptic : descentCurve.IsElliptic := by
  dsimp only [descentCurve]
  infer_instance

instance descentCurve_isCharNeTwoNF : descentCurve.IsCharNeTwoNF := by
  dsimp only [descentCurve]
  infer_instance

def quotientToRationalEquiv :
    quotientCurve.toAffine.Point ≃+ rationalModel.toAffine.Point :=
  (WeierstrassCurve.Affine.Point.equivOfEq
      quotientToRationalChange_smul.symm).trans
    (WeierstrassCurve.Affine.Point.equivVariableChange_noE
      rationalModel quotientToRationalChange)

def rationalToDescentEquiv :
    rationalModel.toAffine.Point ≃+ descentCurve.toAffine.Point :=
  (WeierstrassCurve.Affine.Point.equivVariableChange_noE
    rationalModel rationalModel.toCharNeTwoNF).symm

def quotientToDescentEquiv :
    quotientCurve.toAffine.Point ≃+ descentCurve.toAffine.Point :=
  quotientToRationalEquiv.trans rationalToDescentEquiv

theorem descentCurve_f :
    descentCurve.toAffine.f =
      X ^ 3 - C ((3 : K) / 4) * X ^ 2 +
        C ((51 : K) / 2) * X + C ((5 : K) / 4) := by
  rw [descentCurve_eq]
  change
    X ^ 3 + C (-(3 : K) / 4) * X ^ 2 + C ((51 : K) / 2) * X +
        C ((5 : K) / 4) =
      X ^ 3 - C ((3 : K) / 4) * X ^ 2 + C ((51 : K) / 2) * X +
        C ((5 : K) / 4)
  have hneg : (-(3 : K) / 4) = -((3 : K) / 4) := by ring
  rw [hneg, map_neg]
  ring

def descentRootInM : M :=
  algebraMap K M (1 / 4 : K) * relativeTwoDivisionZ

theorem descentRootInM_isRoot :
    Polynomial.IsRoot
      (descentCurve.toAffine.f.map (algebraMap K M)) descentRootInM := by
  rw [Polynomial.IsRoot, descentCurve_f]
  rw [Polynomial.eval_map_algebraMap]
  simp only [aeval_add, aeval_sub, aeval_mul, map_pow, aeval_X,
    aeval_C]
  change
    descentRootInM ^ 3 -
        algebraMap K M ((3 : K) / 4) * descentRootInM ^ 2 +
      algebraMap K M ((51 : K) / 2) * descentRootInM +
        algebraMap K M ((5 : K) / 4) = 0
  have hcube :
      algebraMap K M (1 / 4 : K) ^ 3 =
        algebraMap K M (1 / 64 : K) := by
    rw [← map_pow]
    norm_num
  have hquad :
      algebraMap K M ((3 : K) / 4) *
          algebraMap K M (1 / 4 : K) ^ 2 =
        algebraMap K M (1 / 64 : K) * (3 : M) := by
    calc
      _ = algebraMap K M (((3 : K) / 4) * (1 / 4 : K) ^ 2) := by
        rw [← map_pow, ← map_mul]
      _ = algebraMap K M ((1 / 64 : K) * 3) := by norm_num
      _ = algebraMap K M (1 / 64 : K) * algebraMap K M (3 : K) := by
        rw [map_mul]
      _ = algebraMap K M (1 / 64 : K) * (3 : M) := by
        simp only [map_ofNat]
  have hlinear :
      algebraMap K M ((51 : K) / 2) *
          algebraMap K M (1 / 4 : K) =
        algebraMap K M (1 / 64 : K) * (408 : M) := by
    calc
      _ = algebraMap K M (((51 : K) / 2) * (1 / 4 : K)) := by
        rw [← map_mul]
      _ = algebraMap K M ((1 / 64 : K) * 408) := by norm_num
      _ = algebraMap K M (1 / 64 : K) * algebraMap K M (408 : K) := by
        rw [map_mul]
      _ = algebraMap K M (1 / 64 : K) * (408 : M) := by
        simp only [map_ofNat]
  have hconst :
      algebraMap K M ((5 : K) / 4) =
        algebraMap K M (1 / 64 : K) * (80 : M) := by
    calc
      _ = algebraMap K M ((1 / 64 : K) * 80) := by norm_num
      _ = algebraMap K M (1 / 64 : K) * algebraMap K M (80 : K) := by
        rw [map_mul]
      _ = algebraMap K M (1 / 64 : K) * (80 : M) := by
        simp only [map_ofNat]
  simp only [descentRootInM, mul_pow]
  linear_combination
    relativeTwoDivisionZ ^ 3 * hcube -
      relativeTwoDivisionZ ^ 2 * hquad +
      relativeTwoDivisionZ * hlinear + hconst +
      algebraMap K M (1 / 64 : K) * relativeTwoDivisionZ_cubic

end

end MazurTorsion.XOneEighteenQuotientTwoDescentModel
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D43 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D53 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionSignature.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial Module

namespace MazurTorsion.XOneEighteenTwoDivisionSignature

noncomputable section

open NumberField NumberField.InfinitePlace
open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionClassNumber

private theorem unique_real_root_twoDivisionCubic
    {a b : ℝ}
    (ha : a ^ 3 = 3 * a + 10)
    (hb : b ^ 3 = 3 * b + 10) :
    a = b := by
  by_contra hab
  have hfactor :
      (a - b) * (a ^ 2 + a * b + b ^ 2 - 3) = 0 := by
    linear_combination ha - hb
  have hquad : a ^ 2 + a * b + b ^ 2 = 3 := by
    rcases mul_eq_zero.mp hfactor with h | h
    · exact (hab (sub_eq_zero.mp h)).elim
    · linarith
  have ha_sq_le : a ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (a + 2 * b)]
  have ha_le : a ≤ 2 := by
    nlinarith [sq_nonneg (a - 2)]
  have hcubic_le : a ^ 3 - 3 * a ≤ 2 := by
    have hnonneg : 0 ≤ (2 - a) * (a + 1) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr ha_le) (sq_nonneg (a + 1))
    nlinarith
  nlinarith

private def restrictRealEmbedding :
    { φ : M →+* ℂ // ComplexEmbedding.IsReal φ } → (Q.K →+* ℂ) :=
  fun φ ↦ φ.1.comp (algebraMap Q.K M)

private theorem restrictRealEmbedding_injective :
    Function.Injective restrictRealEmbedding := by
  intro φ ψ hrestrict
  apply Subtype.ext
  apply AdjoinRoot.ringHom_ext hrestrict
  let a : ℝ := φ.2.embedding s
  let b : ℝ := ψ.2.embedding s
  have ha : a ^ 3 = 3 * a + 10 := by
    simpa only [a, map_pow, map_mul, map_ofNat, map_add] using
      congrArg φ.2.embedding s_cubic
  have hb : b ^ 3 = 3 * b + 10 := by
    simpa only [b, map_pow, map_mul, map_ofNat, map_add] using
      congrArg ψ.2.embedding s_cubic
  have hab : a = b := unique_real_root_twoDivisionCubic ha hb
  calc
    φ.1 (AdjoinRoot.root relativePolynomial) = (a : ℂ) := by
      symm
      simpa only [a, s] using φ.2.coe_embedding_apply s
    _ = (b : ℂ) := congrArg ((↑·) : ℝ → ℂ) hab
    _ = ψ.1 (AdjoinRoot.root relativePolynomial) := by
      simpa only [b, s] using ψ.2.coe_embedding_apply s

private theorem coefficientField_finrank :
    Module.finrank ℚ Q.K = 3 := by
  calc
    Module.finrank ℚ Q.K = Q.cubicPolynomial.natDegree :=
      (AdjoinRoot.powerBasis Q.cubicPolynomial_irreducible.ne_zero).finrank
    _ = 3 := by
      simp only [Q.cubicPolynomial,
        MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial]
      compute_degree!

theorem nrRealPlaces_le_three : nrRealPlaces M ≤ 3 := by
  classical
  rw [← card_real_embeddings]
  calc
    Fintype.card { φ : M →+* ℂ // ComplexEmbedding.IsReal φ } ≤
        Fintype.card (Q.K →+* ℂ) :=
      Fintype.card_le_of_injective restrictRealEmbedding
        restrictRealEmbedding_injective
    _ = Module.finrank ℚ Q.K := NumberField.Embeddings.card Q.K ℂ
    _ = 3 := coefficientField_finrank

end

end MazurTorsion.XOneEighteenTwoDivisionSignature
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D53 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.NEval3 === -/
section
/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. The diagonal exclusion uses
   the elementary parity of primitive integral homogeneous coordinates.
-/

/- MazurTorsion/Kubert/OrderSevenIsogenyDoublingCertificateEval3.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

namespace MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal

private lemma eval_12 (d : ℚ) : EvalCertificate d 12 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_13 (d : ℚ) : EvalCertificate d 13 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_14 (d : ℚ) : EvalCertificate d 14 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_15 (d : ℚ) : EvalCertificate d 15 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

theorem evalBlock3 (d : ℚ) (i : Fin 4) :
    EvalCertificate d ((i : ℚ) + 12) := by
  fin_cases i
  · (convert eval_12 d using 1; norm_num)
  · (convert eval_13 d using 1; norm_num)
  · (convert eval_14 d using 1; norm_num)
  · (convert eval_15 d using 1; norm_num)

end MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.NEval3 === -/
