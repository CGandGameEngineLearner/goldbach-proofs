module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.ComapSubmoduleIdentity

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace SubSatTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {g g' : Matrix (Fin 2) (Fin 2) K} {X X' : ℕ → M.Sub Unit}

def freeAlgebraLePow (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (piSubspace fun j : Fin e => X j).map (symPowMatrix g e)

theorem matrixEqComapSubmodule (hg : g.det ≠ 0) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (symPowMatrix g e) = A.comap (symPowMatrix g⁻¹ e) :=
  comapSubmoduleIdentity (by rw [← matrixIdentity_16, Matrix.nonsing_inv_mul g hg.isUnit, matrixEqOne_3])
    (by rw [← matrixIdentity_16, Matrix.mul_nonsing_inv g hg.isUnit, matrixEqOne_3]) A

theorem topIdentity_24 (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : freeAlgebraLePow g X e = ⊤ := by
  simp only [freeAlgebraLePow, hX, subEqTop, matrixEqComapSubmodule hg, subEqTop_2]

private theorem matrixEqZero_57 {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    symPowMatrix u e i j = 0 := by
  rw [symPowMatrix, rowPolynomial, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_right (not_le.2 (show (i : ℕ) < j from h)), mul_zero]

private theorem matrixNonsingInvMulCancelRightLe_2 (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    freeAlgebraLePow g' X e ≤ freeAlgebraLePow g X e := by
  have eq : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  rw [freeAlgebraLePow, eq, matrixIdentity_16, ← Sub.hIdentity]
  exact Sub.monoIdentity _ (arithmeticActionSubmoduleLe (fun _ _ hij => hX hij) fun _ _ => matrixEqZero_57 hu)

theorem hgMatrixEq_2 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    freeAlgebraLePow g' X e = freeAlgebraLePow g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun (h.trans (zero_smul _ _))))
  exact le_antisymm (matrixNonsingInvMulCancelRightLe_2 hg h hX e) (matrixNonsingInvMulCancelRightLe_2 hg' (c := c⁻¹) (by rw [h, inv_smul_smul₀ hc]) hX e)

private theorem arithmeticActionEqCons {e : ℕ} (y : Fin e → M.W) : arithmeticAction M.W (linearMulMatrix (1 : K) 0 e) y = Fin.cons 0 y := by
  funext i
  simp only [arithmeticActionEqSum, linearMulMatrix, ite_self, add_zero]
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.val_inj]

private theorem arithmeticActionEqSnoc {e : ℕ} (y : Fin e → M.W) : arithmeticAction M.W (linearMulMatrix (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [arithmeticActionEqSum, linearMulMatrix, fun j : Fin e => j.2.ne']
  · simp [arithmeticActionEqSum, linearMulMatrix, Fin.val_inj]

private theorem addIdentity_593 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (piSubspace fun j : Fin (e + 1) => X' j) = (piSubspace fun j : Fin e => X j).map (linearMulMatrix 1 0 e) := by
  refine Sub.ext fun x => (iffEquivIdentity _ x).trans (Fin.forall_fin_succ.trans ?_)
  simp only [Sub.specIffTop, iffEquivIdentity, arithmeticActionEqCons, Fin.val_zero, Fin.val_succ, h₀, h]
  constructor
  · rintro ⟨hx₀, hx⟩
    have : x 0 = 0 := congrFun hx₀ ()
    exact ⟨Fin.tail x, hx, this ▸ Fin.cons_self_tail x⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

private theorem comapSubmoduleIdentity_67 (X : ℕ → M.Sub Unit) (e : ℕ) :
    (piSubspace fun j : Fin (e + 1) => X j).comap (linearMulMatrix 0 1 e) = piSubspace fun j : Fin e => X j := by
  refine Sub.ext fun y => ?_
  simp only [Sub.submoduleSystemIffArithmeticAction, iffEquivIdentity, arithmeticActionEqSnoc, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc]
  exact and_iff_left (Submodule.zero_mem _)

theorem addIdentity_199 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    freeAlgebraLePow g X' (e + 1) = (freeAlgebraLePow g X e).map (linearMulMatrix (g 0 0) (g 0 1) e) := by
  rw [freeAlgebraLePow, freeAlgebraLePow, addIdentity_593 h₀ h, Sub.hIdentity, Sub.hIdentity, ValCastSuccValSuccTheory.addIdentity_104]
  simp

private theorem comapSubmoduleIdentity_53 (hg : g.det ≠ 0) (e : ℕ) :
    (freeAlgebraLePow g X (e + 1)).comap (linearMulMatrix (g 1 0) (g 1 1) e) = freeAlgebraLePow g X e := by
  have inv := fun j => congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at inv
  rw [freeAlgebraLePow, freeAlgebraLePow, matrixEqComapSubmodule hg, matrixEqComapSubmodule hg, comapEqV, ValCastSuccValSuccTheory.addIdentity_104, inv, inv,
    ← comapEqV, ← comapSubmoduleIdentity_67 X e]
  simp

theorem comapSubmoduleIdentity_41 (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (freeAlgebraLePow g X (e + 1)).comap (linearMulMatrix α β e) = freeAlgebraLePow g X e := by
  have det : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rwa [Matrix.det_fin_two_of, sub_ne_zero]
  have row : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K) 0 = (1 : K) • g 0 := by
    funext i
    fin_cases i <;> simp
  rw [← hgMatrixEq_2 hg det row hX, ← hgMatrixEq_2 hg det row hX]
  exact comapSubmoduleIdentity_53 det e

end SubSatTheory
end BinaryForms
end ArithmeticProofFramework
