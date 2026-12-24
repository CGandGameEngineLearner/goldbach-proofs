import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D39
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D00

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionArithmetic.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial Module
open scoped Matrix

namespace MazurTorsion.XOneEighteenTwoDivisionArithmetic

noncomputable section

namespace Q

abbrev K := MazurTorsion.XOneEighteenRealCubicQuotient.K
abbrev tau := MazurTorsion.XOneEighteenRealCubicQuotient.tau
abbrev cubicPolynomial :=
  MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial
theorem cubicPolynomial_irreducible : Irreducible cubicPolynomial :=
  MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial_irreducible
theorem tau_cubic : tau ^ 3 = 3 * tau + 1 :=
  MazurTorsion.XOneEighteenRealCubicQuotient.tau_cubic

end Q

theorem coefficientPolynomial_discriminant :
    Q.cubicPolynomial.discr = 81 := by
  rw [Polynomial.discr_of_degree_eq_three]
  · norm_num [Q.cubicPolynomial,
      MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial,
      coeff_sub, coeff_add, coeff_mul,
      coeff_X_pow, coeff_X, coeff_one]
  · have hdegree : Q.cubicPolynomial.natDegree = 3 := by
      simp only [Q.cubicPolynomial,
        MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial]
      compute_degree!
    rw [degree_eq_natDegree Q.cubicPolynomial_irreducible.ne_zero, hdegree]
    norm_num

private def twoDivisionPolynomialInt : Polynomial ℤ :=
  X ^ 3 - 3 * X - 10

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

private theorem twoDivisionPolynomialInt_monic :
    twoDivisionPolynomialInt.Monic := by
  simp only [twoDivisionPolynomialInt]
  monicity <;> norm_num

private theorem twoDivisionPolynomialInt_mod_eleven :
    twoDivisionPolynomialInt.map (Int.castRingHom (ZMod 11)) =
      (X ^ 3 + 8 * X + 1 : Polynomial (ZMod 11)) := by
  norm_num [twoDivisionPolynomialInt]
  have hthree : (3 : ZMod 11) = -8 := by decide
  have hten : (10 : ZMod 11) = -1 := by decide
  rw [← Polynomial.C_ofNat 3, ← Polynomial.C_ofNat 10,
    ← Polynomial.C_ofNat 8, ← Polynomial.C_1]
  rw [hthree, hten]
  simp only [map_neg]
  ring

private theorem twoDivisionPolynomial_mod_eleven_irreducible :
    Irreducible (X ^ 3 + 8 * X + 1 : Polynomial (ZMod 11)) := by
  have hdegree :
      (X ^ 3 + 8 * X + 1 : Polynomial (ZMod 11)).natDegree = 3 := by
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (p := (X ^ 3 + 8 * X + 1 : Polynomial (ZMod 11))) ?_ ?_
  · rw [hdegree]
    norm_num
  · intro z
    unfold Polynomial.IsRoot
    rw [eval_add, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat, eval_X,
      eval_one]
    fin_cases z <;> decide

private theorem twoDivisionPolynomialInt_irreducible :
    Irreducible twoDivisionPolynomialInt := by
  apply twoDivisionPolynomialInt_monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 11))
  simpa only [twoDivisionPolynomialInt_mod_eleven] using
    twoDivisionPolynomial_mod_eleven_irreducible

def twoDivisionPolynomial : Polynomial ℚ :=
  X ^ 3 - 3 * X - 10

private theorem twoDivisionPolynomial_eq_map_int :
    twoDivisionPolynomialInt.map (algebraMap ℤ ℚ) =
      twoDivisionPolynomial := by
  norm_num [twoDivisionPolynomialInt, twoDivisionPolynomial]

theorem twoDivisionPolynomial_irreducible :
    Irreducible twoDivisionPolynomial := by
  rw [← twoDivisionPolynomial_eq_map_int]
  exact
    (twoDivisionPolynomialInt_monic.irreducible_iff_irreducible_map_fraction_map
      (K := ℚ)).mp twoDivisionPolynomialInt_irreducible

instance twoDivisionPolynomial_irreducibleFact :
    Fact (Irreducible twoDivisionPolynomial) :=
  ⟨twoDivisionPolynomial_irreducible⟩

theorem twoDivisionPolynomial_natDegree :
    twoDivisionPolynomial.natDegree = 3 := by
  simp only [twoDivisionPolynomial]
  compute_degree!

theorem twoDivisionPolynomial_discriminant :
    twoDivisionPolynomial.discr = -2592 := by
  rw [Polynomial.discr_of_degree_eq_three]
  · norm_num [twoDivisionPolynomial, coeff_sub, coeff_add, coeff_mul,
      coeff_X_pow, coeff_X, coeff_one]
  · rw [degree_eq_natDegree (twoDivisionPolynomial_irreducible.ne_zero),
      twoDivisionPolynomial_natDegree]
    norm_num

abbrev F := AdjoinRoot twoDivisionPolynomial

def sigma : F :=
  AdjoinRoot.root twoDivisionPolynomial

theorem sigma_cubic : sigma ^ 3 = 3 * sigma + 10 := by
  have h : AdjoinRoot.mk twoDivisionPolynomial twoDivisionPolynomial = 0 :=
    AdjoinRoot.mk_self
  change AdjoinRoot.mk twoDivisionPolynomial
    (X ^ 3 - 3 * X - 10 : Polynomial ℚ) = 0 at h
  rw [map_sub, map_sub, map_pow, map_mul, map_ofNat, map_ofNat,
    AdjoinRoot.mk_X] at h
  have h' : sigma ^ 3 - 3 * sigma - 10 = 0 := by
    simpa only [sigma] using h
  linear_combination h'

theorem finrank_F_over_rat : Module.finrank ℚ F = 3 := by
  rw [AdjoinRoot.finrank_eq_natDegree
    (twoDivisionPolynomial_irreducible.ne_zero),
    twoDivisionPolynomial_natDegree]

def twoDivisionZ : F :=
  3 * sigma ^ 2 - 6 * sigma - 5

theorem twoDivisionZ_cubic :
    twoDivisionZ ^ 3 - 3 * twoDivisionZ ^ 2 +
        408 * twoDivisionZ + 80 = 0 := by
  simp only [twoDivisionZ]
  linear_combination
    (27 * sigma ^ 3 - 162 * sigma ^ 2 + 243 * sigma + 216) *
      (sigma_cubic)

theorem twoDivisionX_cubic :
    4 * (twoDivisionZ / 4) ^ 3 - 3 * (twoDivisionZ / 4) ^ 2 +
        102 * (twoDivisionZ / 4) + 5 = 0 := by
  linear_combination (1 / 16 : F) * twoDivisionZ_cubic

def relativePolynomial : Polynomial Q.K :=
  X ^ 3 - 3 * X - 10

theorem relativePolynomial_monic : relativePolynomial.Monic := by
  simp only [relativePolynomial]
  monicity <;> norm_num

theorem relativePolynomial_natDegree : relativePolynomial.natDegree = 3 := by
  simp only [relativePolynomial]
  compute_degree!

theorem relativePolynomial_discriminant :
    relativePolynomial.discr = -2592 := by
  rw [Polynomial.discr_of_degree_eq_three]
  · norm_num [relativePolynomial, coeff_sub, coeff_add, coeff_mul,
      coeff_X_pow, coeff_X, coeff_one]
  · rw [degree_eq_natDegree relativePolynomial_monic.ne_zero,
      relativePolynomial_natDegree]
    norm_num

abbrev M := AdjoinRoot relativePolynomial

def s : M :=
  AdjoinRoot.root relativePolynomial

def t : M :=
  algebraMap Q.K M Q.tau

theorem t_cubic : t ^ 3 = 3 * t + 1 := by
  simpa only [t, map_pow, map_mul, map_ofNat, map_add, map_one] using
    congrArg (algebraMap Q.K M) Q.tau_cubic

theorem s_cubic : s ^ 3 = 3 * s + 10 := by
  have h : AdjoinRoot.mk relativePolynomial relativePolynomial = 0 :=
    AdjoinRoot.mk_self
  change AdjoinRoot.mk relativePolynomial
    (X ^ 3 - 3 * X - 10 : Polynomial Q.K) = 0 at h
  rw [map_sub, map_sub, map_pow, map_mul, map_ofNat, map_ofNat,
    AdjoinRoot.mk_X] at h
  have h' : s ^ 3 - 3 * s - 10 = 0 := by
    simpa only [s] using h
  linear_combination h'

theorem finrank_M_over_K : Module.finrank Q.K M = 3 := by
  rw [(AdjoinRoot.powerBasis' relativePolynomial_monic).finrank]
  exact relativePolynomial_natDegree

def relativeTwoDivisionZ : M :=
  3 * s ^ 2 - 6 * s - 5

theorem relativeTwoDivisionZ_cubic :
    relativeTwoDivisionZ ^ 3 - 3 * relativeTwoDivisionZ ^ 2 +
        408 * relativeTwoDivisionZ + 80 = 0 := by
  simp only [relativeTwoDivisionZ]
  linear_combination
    (27 * s ^ 3 - 162 * s ^ 2 + 243 * s + 216) * s_cubic

def quadraticElement (a b c : Q.K) : M :=
  AdjoinRoot.mk relativePolynomial
    (C a * X ^ 2 + C b * X + C c)

theorem quadraticElement_eq (a b c : Q.K) :
    quadraticElement a b c =
      algebraMap Q.K M a * s ^ 2 + algebraMap Q.K M b * s +
        algebraMap Q.K M c := by
  simp [quadraticElement, s]

def relativeBasis : Basis (Fin 3) Q.K M :=
  (AdjoinRoot.powerBasis' relativePolynomial_monic).basis.reindex
    (finCongr relativePolynomial_natDegree)

private theorem s_pow_four : s ^ 4 = 3 * s ^ 2 + 10 * s := by
  calc
    s ^ 4 = s * s ^ 3 := by ring
    _ = s * (3 * s + 10) := by rw [s_cubic]
    _ = 3 * s ^ 2 + 10 * s := by ring

theorem norm_quadraticElement (a b c : Q.K) :
    Algebra.norm Q.K (quadraticElement a b c) =
      100 * a ^ 3 - 30 * a ^ 2 * b + 9 * a ^ 2 * c -
        30 * a * b * c + 6 * a * c ^ 2 + 10 * b ^ 3 -
        3 * b ^ 2 * c + c ^ 3 := by
  let pb := AdjoinRoot.powerBasis' relativePolynomial_monic
  rw [quadraticElement_eq, Algebra.norm_eq_matrix_det pb.basis]
  simp only [map_add, map_mul, map_pow]
  rw [(Algebra.leftMulMatrix pb.basis).commutes a,
    (Algebra.leftMulMatrix pb.basis).commutes b,
    (Algebra.leftMulMatrix pb.basis).commutes c]
  have hs : s = pb.gen := rfl
  rw [hs, pb.leftMulMatrix]
  have hmin : pb.minpolyGen = relativePolynomial := by
    dsimp [pb]
    rw [PowerBasis.minpolyGen_eq,
      AdjoinRoot.powerBasis'_gen,
      AdjoinRoot.minpoly_root relativePolynomial_monic.ne_zero,
      relativePolynomial_monic.leadingCoeff, inv_one, C_1, mul_one]
  rw [hmin]
  have hdim : pb.dim = 3 := relativePolynomial_natDegree
  let e : Fin pb.dim ≃ Fin 3 := finCongr hdim
  let companion : Matrix (Fin pb.dim) (Fin pb.dim) Q.K :=
    fun i j ↦ if (j : ℕ) + 1 = pb.dim then
      -relativePolynomial.coeff i
    else if (i : ℕ) = j + 1 then 1 else 0
  change Matrix.det
    (algebraMap Q.K (Matrix (Fin pb.dim) (Fin pb.dim) Q.K) a *
          companion ^ 2 +
        algebraMap Q.K (Matrix (Fin pb.dim) (Fin pb.dim) Q.K) b *
          companion +
      algebraMap Q.K (Matrix (Fin pb.dim) (Fin pb.dim) Q.K) c) = _
  have hcompanion :
      Matrix.reindexAlgEquiv Q.K Q.K e companion =
        !![0, 0, 10; 1, 0, 3; 0, 1, 0] := by
    ext i j
    change companion (e.symm i) (e.symm j) = _
    fin_cases i <;> fin_cases j <;>
      simp [companion, e, hdim, relativePolynomial, coeff_sub,
        coeff_X_pow, coeff_X]
  conv_lhs => rw [← Matrix.det_reindexAlgEquiv Q.K (R := Q.K) e]
  rw [map_add, map_add, map_mul, map_pow, map_mul]
  rw [(Matrix.reindexAlgEquiv Q.K Q.K e).commutes a,
    (Matrix.reindexAlgEquiv Q.K Q.K e).commutes b,
    (Matrix.reindexAlgEquiv Q.K Q.K e).commutes c]
  rw [hcompanion]
  rw [Matrix.det_fin_three]
  simp [Matrix.algebraMap_matrix_apply, Matrix.mul_apply, pow_two]
  ring

def alpha : M :=
  quadraticElement
    ((2 * Q.tau ^ 2 - Q.tau - 1) / 18)
    ((-4 * Q.tau ^ 2 - Q.tau + 11) / 18)
    ((-4 * Q.tau ^ 2 + 2 * Q.tau + 14) / 18)

def beta : M :=
  quadraticElement
    ((-Q.tau ^ 2 + 2 * Q.tau + 2) / 18)
    ((-Q.tau ^ 2 + 2 * Q.tau + 8) / 18)
    ((8 * Q.tau ^ 2 + 8 * Q.tau - 10) / 18)

def rho : M :=
  quadraticElement (-Q.tau / 6) ((Q.tau - 2) / 6)
    ((2 * Q.tau ^ 2 + 2 * Q.tau - 8) / 6)

def h1 : M :=
  quadraticElement
    ((-Q.tau ^ 2 + 2 * Q.tau + 2) / 18)
    ((-Q.tau ^ 2 + 2 * Q.tau + 8) / 18)
    ((4 * Q.tau ^ 2 - 5 * Q.tau - 5) / 9)

def h2 : M :=
  quadraticElement (1 / 6) (1 / 6)
    ((Q.tau ^ 2 + Q.tau) / 3 - 1)

def h3 : M :=
  quadraticElement
    ((2 * Q.tau ^ 2 - Q.tau + 2) / 18)
    ((2 * Q.tau ^ 2 - 7 * Q.tau + 14) / 18)
    ((4 * Q.tau ^ 2 - 5 * Q.tau + 4) / 9)

def h4 : M :=
  quadraticElement ((-Q.tau ^ 2 + 3) / 6)
    ((Q.tau ^ 2 + 1) / 6) (Q.tau ^ 2 - 5 / 3)

end

end MazurTorsion.XOneEighteenTwoDivisionArithmetic
