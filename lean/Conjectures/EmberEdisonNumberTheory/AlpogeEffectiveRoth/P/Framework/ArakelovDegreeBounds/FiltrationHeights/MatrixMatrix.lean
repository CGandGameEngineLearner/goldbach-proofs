module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.TruncTerm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ResTrivTheory
open BinaryForms SubmoduleSystem.Sub
variable {k : ℕ}

def matrixInProof_95 (e e' : ℕ) : Matrix (Fin e') (Fin e × Fin (e' - e + 1)) ℤ :=
  fun r p => polyMulMatrix (X ^ (p.2 : ℕ)) e e' r p.1

def matrixMatrix_9 (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] := ∏ v, rowPolynomial (existsIsUnitFactorial v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem submoduleSystemEqSub_3 {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((SubmoduleSystem.Sub.pi S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) = ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  refine le_antisymm ?_ (iSup_le fun j => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have split : arithmeticAction M.W (Matrix.of fun r (p : ι × J) => t p.2 r p.1) x =
        ∑ j, arithmeticAction M.W (t j) fun i => x (i, j) := by
      funext r
      simp [arithmeticActionEqSum, Fintype.sum_prod_type_right]
    rw [split]
    exact Submodule.sum_mem _ fun j _ =>
      (le_iSup (fun j => ((S j).map (t j) : M.Sub κ)) j :) ⟨_, submoduleSystemIff.1 hx j, rfl⟩
  · have block : t j =
        (Matrix.of fun r (p : ι × J) => t p.2 r p.1) * (matrixInProof_76 K fun i : ι => (i, j)).transpose := by
      classical
      ext r i
      simp [Matrix.mul_apply, matrixInProof_76]
    rw [block, ← SubmoduleSystem.Sub.hIdentity]
    exact SubmoduleSystem.Sub.monoIdentity _ (matrixLeProductSubmodules S j)

variable (D : Data M k) {existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem submoduleSystemIdentity_19 (e e' : ℕ) :
    D.generatedSections e e' = (SubmoduleSystem.Sub.pi fun _ : Fin (e' - e + 1) => D.sections e).map (intMatrixCast K (matrixInProof_95 e e')) := by
  rw [Data.generatedSections, ← submoduleSystemEqSub_3]
  congr 1
  ext r p
  simpa [matrixInProof_95] using (congrFun₂ (matrixIdentity_66 (Int.castRingHom K) (X ^ (p.2 : ℕ)) e e') r p.1).symm

theorem matrixIdentity_809 (hg : ∀ v, D.g v = intMatrixCast K (existsIsUnitFactorial v)) (e e' : ℕ) :
    intMatrixCast K (polyMulMatrix (matrixMatrix_9 existsIsUnitFactorial D.R) e e') = polyMulMatrix D.vanishingPoly e e' := by
  refine (matrixIdentity_66 (Int.castRingHom K) _ e e').trans (congrArg (polyMulMatrix · e e') ?_)
  simp [matrixMatrix_9, Data.vanishingPoly, rowPolynomial, hg, Polynomial.map_prod]

theorem stepEqSubmoduleSystem_2 [Infinite K] (hg : ∀ v, D.g v = intMatrixCast K (existsIsUnitFactorial v)) {p : ℤ × ℤ} (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.sumR) :
    (D.saturatedFiltration.fiber (p.1, p.2)).step (D.sumR - j) =
      (((SubmoduleSystem.Sub.pi fun _ => D.sections (j + 1)).map (intMatrixCast K (matrixInProof_95 (j + 1) (j + 1 + 2 * D.sumR)))).comap
        (intMatrixCast K (polyMulMatrix (matrixMatrix_9 existsIsUnitFactorial D.R) (j + 1) (j + 1 + 2 * D.sumR)))).map (intMatrixCast K (monomialRow p (j + 1))) := by
  have idx : D.sectionCoeffCountAt (D.sumR - j) = j + 1 := by
    rw [Data.sectionCoeffCountAt, show (D.sumR - j : ℝ) = ((D.sumR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.stepIdentity_4, idx, D.isSaturatedIdentity _ hp, Data.saturatedHullFamily, min_eq_left (by omega), ← submoduleSystemIdentity_19, matrixIdentity_809 D hg]
  exact congrArg (SubmoduleSystem.Sub.map · _) (matrixIdentity_69 (Int.castRingHom K) p _).symm
end Field

theorem matrixInProof_300 (e e' : ℕ) : StepLogCondition_2 (intMatrixCast ℚ (matrixInProof_95 e e')) 1 := by
  intro r p
  simp only [matrixInProof_95, polyMulMatrix, ← pow_add, coeff_X_pow, Matrix.map_apply]
  split_ifs <;> simp

theorem maxNatAbsInProof (p : ℤ × ℤ) (j : ℕ) :
    StepLogCondition_2 (intMatrixCast ℚ (monomialRow p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro u i
  have nat : (monomialRow p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
    rw [monomialRow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ p.2.natAbs) _)
      (Nat.pow_le_pow_left (le_max_right p.1.natAbs _) _)).trans_eq ?_
    rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]
  simp only [Matrix.map_apply]
  rw [Rat.cast_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast nat

variable {A : ArithmeticGaussianGeometry} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k)

theorem matrixMatrixLePow (i : ℕ) : |(matrixMatrix_9 E.existsIsUnitFactorial E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.sumR) := by
  have part : ∀ (s : Finset (Fin k)) (i : ℕ),
      |(∏ v ∈ s, rowPolynomial (E.existsIsUnitFactorial v) 0 ^ (2 * E.R v)).coeff i| ≤ (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro i
      rw [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    | insert v s hvImpl ih =>
      intro i
      rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl, mul_comm, mul_add, add_comm, pow_add]
      exact RedDisjointEmptyLeftTheory.coeffLePow_4 ih (RedDisjointEmptyLeftTheory.natCastNatAbsCastLeLe E v 0 0) (RedDisjointEmptyLeftTheory.natCastNatAbsCastLeLe E v 0 1) _ i
  exact part Finset.univ i

theorem matrixMatrixMatrix (e e' : ℕ) :
    StepLogCondition_2 (intMatrixCast ℚ (polyMulMatrix (matrixMatrix_9 E.existsIsUnitFactorial E.R) e e')) ((2 * E.H) ^ (2 * E.sumR)) := by
  intro r i
  have int : |polyMulMatrix (matrixMatrix_9 E.existsIsUnitFactorial E.R) e e' r i| ≤ (2 * E.H) ^ (2 * E.sumR) := by
    rw [polyMulMatrix, coeff_mul_X_pow']
    split_ifs
    · exact matrixMatrixLePow E _
    · rw [abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

end ResTrivTheory
end ArithmeticProofFramework
