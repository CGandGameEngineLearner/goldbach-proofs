module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Matrix
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.BlocksSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace SubVecMulTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {n : ℕ}

def supportMemIdeal (H : Matrix (Fin 3) (Fin 3) K) : MvPolynomialMatrixCarrier K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r => C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

theorem matrixIdentity_159 (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : supportMemIdeal H (natDegreeNeEval l) =
    C (C (Matrix.vecMul l H 2)) + X * C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1)) := by
  simp only [supportMemIdeal, natDegreeNeEval, Matrix.vecMul, dotProduct, Fin.sum_univ_three, map_add, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem coeffLeD (H : Matrix (Fin 3) (Fin 3) K) (F : MvPolynomialMatrixCarrier K) (d : ℕ) :
    ((supportMemIdeal H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [supportMemIdeal, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  | add F G hF hG =>
    rw [map_add, coeff_add]
    exact natDegree_add_le_of_degree_le (hF d) (hG d)
  | mul_X F r hF =>
    rw [map_mul, supportMemIdeal, MvPolynomial.aeval_X, ← supportMemIdeal, mul_add, coeff_add, coeff_mul_C, mul_left_comm]
    refine natDegree_add_le_of_degree_le ((natDegree_mul_C_le _ _).trans (hF d)) ?_
    cases d with
    | zero => simp
    | succ d =>
      rw [coeff_X_mul, coeff_mul_C]
      exact natDegree_mul_le.trans (add_le_add (hF d) natDegree_linear_le)

abbrev MatrixCoeffCarrier (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def matrixInProof_371 {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → MvPolynomialMatrixCarrier K) : Matrix (MatrixCoeffCarrier q) ι K := fun a j =>
  ((supportMemIdeal H (f j)).coeff a.1).coeff a.2
def matrixInProof_276 (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (MatrixCoeffCarrier q) (ProjectiveVarietiesCondition n) K := matrixInProof_371 H q fun m => optionEquivLeftEqZero K m.1

theorem matrixIdentity_321 {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → MvPolynomialMatrixCarrier K}
    (hf : ∀ j, (f j).IsHomogeneous n) : matrixInProof_276 H q n * matrixInProof_305 f n = matrixInProof_371 H q f := by
  ext a j
  exact coeffIdentity_89 (lcoeff K a.2 ∘ₗ (lcoeff K[X] a.1).restrictScalars K ∘ₗ (supportMemIdeal H).toLinearMap) (hf j)

def submoduleIdentity (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (MatrixCoeffCarrier q) :=
  ComapEqTruncTheory.subInProof_55 (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : MatrixCoeffCarrier q)) fun d => A (d + 1)

theorem submoduleIdentityIffAdd {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (submoduleIdentity q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 := ComapEqTruncTheory.iffApp _

theorem submoduleIdentityEqRange (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    subInProof_50 (submoduleIdentity q A) = ∑ d ∈ Finset.range q, subInProof_50 (A (d + 1)) := by
  rw [submoduleIdentity, sumIdentity_135 Function.bijective_id, Finset.sum_range fun d => subInProof_50 (A (d + 1))]

theorem submoduleIdentityIdentity {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, submoduleIdentity q (A v) = submoduleIdentity q fun e => ⨅ v, A v e :=
  aEqB fun _ => by simp only [ComapEqTruncTheory.iffKeyInf, submoduleIdentityIffAdd]; exact forall_comm

theorem degreeEqPow_2 {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : MvPolynomialMatrixCarrier K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (supportMemIdeal H (natDegreeNeEval l ^ j * F)).coeff d = rowPolynomial g 0 ^ j * f := by
  have e : supportMemIdeal H (natDegreeNeEval l) = C (rowPolynomial g 0) * C (C c) * X := by
    simp only [matrixIdentity_159, hl, rowPolynomial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul,
      map_zero]
    ring
  rw [map_mul, _root_.map_pow, e, mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow, mul_assoc, mul_assoc, coeff_C_mul,
    coeff_C_mul, coeff_X_pow_mul']
  refine ⟨_, ?_, rfl⟩
  split_ifs with h
  · have := (natDegree_C_mul_le (c ^ j) _).trans (coeffLeD H F (d - j))
    exact submoduleInProof_28.degreeLtE (by omega)
  · rw [mul_zero]
    exact WithBot.bot_lt_coe _

theorem matrixLeSubmoduleIdentity {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (subInProof_63 g z R n).map (matrixInProof_276 H q n) ≤ submoduleIdentity q (submoduleInProof_28.maximalIdealMembership g' fun j => z.step (R - j)) := by
  rw [subInProof_63, SubmoduleSystem.Sub.hIdentity, matrixIdentity_376, matrixIdentity_321 H q (isHomogeneousInProof_12 g)]
  rintro _ ⟨x, hx, rfl⟩
  refine submoduleIdentityIffAdd.2 fun d => ?_
  have e : (fun i => arithmeticAction M.W (matrixInProof_371 H q fun m : ProjectiveVarietiesCondition n => mvPolynomialMatrix_2 g m.1) x ⟨d, i⟩) =
      ∑ m : ProjectiveVarietiesCondition n, submoduleInProof_28.inlIdentity (d + 1) ((supportMemIdeal H (mvPolynomialMatrix_2 g m.1)).coeff d) (x m) := by
    funext i
    rw [arithmeticActionEqSum, Finset.sum_apply]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun m _ => ?_
  obtain ⟨f, hf, e⟩ := degreeEqPow_2 hl (m.1 0) (natDegreeNeEval (g 1) ^ m.1 1 * natDegreeNeEval (g 2) ^ m.1 2) d
  rw [mvPolynomialMatrix_2, Fin.prod_univ_three, mul_assoc, e]
  refine submoduleInProof_28.inlIdentityMembership hg' _ (fun r hr => z.anti ?_ ((iffEquivIdentity _ _).1 hx m)) hf
  exact sub_le_sub_left (Nat.cast_le.2 hr) _

end SubVecMulTheory
end ArithmeticProofFramework.ResidueGeometry
