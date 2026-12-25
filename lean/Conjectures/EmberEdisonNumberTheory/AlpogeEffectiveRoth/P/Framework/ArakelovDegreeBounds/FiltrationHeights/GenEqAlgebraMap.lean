module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.ExistsIdealMvPolynomial
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SchemeSetting
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Swap
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ToFunElim
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelBound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]
  [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem blockDiagonalIdentity_4 (t : J → Matrix κ ι ℤ) :
    intMatrixCast ℚ (blockDiagonal t) = blockDiagonal fun j => intMatrixCast ℚ (t j) := blockDiagonal_map t _ Int.cast_zero

theorem integralIdentityIdentity_39 {S : J → A.M.Sub ι} (hS : ∀ j, A.IsStepGenerated (S j)) (t : J → Matrix κ ι ℤ) :
    d.integralMapDegreeDefect (SubmoduleSystem.Sub.pi S) (blockDiagonal t) = ∑ j, d.integralMapDegreeDefect (S j) (t j) := by
  have himgImpl : rationalImage (blockDiagonal t) (SubmoduleSystem.Sub.pi S) = SubmoduleSystem.Sub.pi fun j => rationalImage (t j) (S j) := by
    rw [rationalImage, blockDiagonalIdentity_4, productSubmodulesIdentity_3]
  have hkerImpl : restrictedKernel (blockDiagonal t) (SubmoduleSystem.Sub.pi S) = SubmoduleSystem.Sub.pi fun j => restrictedKernel (t j) (S j) := by
    rw [restrictedKernel, blockDiagonalIdentity_4, ← subEqBot_10, productSubmodulesIdentity_2, ← subIdentity_8]
  have relToReal : ∀ ℓ, A.localImageDefect ℓ (blockDiagonal t) (SubmoduleSystem.Sub.pi S) = ∑ j, A.localImageDefect ℓ (t j) (S j) := fun ℓ => by
    rw [ArithmeticGaussianGeometry.localImageDefect, show SubmoduleSystem.Sub.map _ _ = _ from himgImpl, grpOverEqSubmoduleSystem, grpOverEqSubmoduleSystem, productSubmodulesIdentity_3, MeasuredSubmoduleSystem.relIdentity_12]
    exact ENNReal.toReal_sum fun j _ => matrixDistinct ℓ (d.summable _ _ (hS j))
  have tau : A.globalImageDefect (blockDiagonal t) (SubmoduleSystem.Sub.pi S) = ∑ j, A.globalImageDefect (t j) (S j) := by
    simp only [ArithmeticGaussianGeometry.globalImageDefect, relToReal, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun j _ => summableGtLog (d.summable _ _ (hS j))
  rw [ArakelovDegree.integralMapDegreeDefect, himgImpl, hkerImpl, tau, d.subEqDeg hS, d.subEqDeg fun j => subSubmoduleSystem _ (hS j),
    d.subEqDeg fun j => subInProof_16 _ (hS j)]
  simp only [ArakelovDegree.integralMapDegreeDefect, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem submoduleSystemEqSum_3 {S : J → A.M.Sub ι} (hS : ∀ j, A.IsStepGenerated (S j)) (t : J → Matrix κ ι ℚ) :
    d.rationalMapDegreeDefect (SubmoduleSystem.Sub.pi S) (blockDiagonal t) = ∑ j, d.rationalMapDegreeDefect (S j) (t j) := by
  let N : ℤ := denMatrix (blockDiagonal t)
  have hN₀ : N ≠ 0 := Int.natCast_ne_zero.2 (valuePos_34 _).ne'
  let t' : J → Matrix κ ι ℤ := fun j => of fun k i => matrixInProof_195 (blockDiagonal t) (k, j) (i, j)
  have cast : ∀ j, intMatrixCast ℚ (t' j) = (N : ℚ) • t j := fun j => by
    ext k i
    simpa [N, t'] using congrFun (congrFun (matrixEqDenMatrix (blockDiagonal t)) (k, j)) (i, j)
  rw [d.integralIdentityIdentity_26 (submoduleSystemSub_3 hS) hN₀ (t' := blockDiagonal t')
    (by rw [blockDiagonalIdentity_4, ← blockDiagonal_smul]; exact congrArg _ (funext cast)), integralIdentityIdentity_39 d hS,
    productSubmodulesIdentity_3, FiniteMassSubmoduleSystem.submoduleSystemEqSum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (d.integralIdentityIdentity_26 (hS j) hN₀ (cast j)).symm

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem fromColsLeLog (h₀ : A.IsStepGenerated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit} (hU : A.IsStepGenerated U)
    {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : StepLogCondition_2 t (q / c : ℚ)) :
    d.rationalMapDegreeDefect (directSumSubspace S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - FiniteMassSubmoduleSystem.rank U) * Real.log c + FiniteMassSubmoduleSystem.rank U * Real.log q +
      d.rationalMapDegreeDefect S₀ t - d.supportGtLog S₀ t U + 3 * lamBinEntropy (2 * Fintype.card ι + 1) := by
  have e : fromCols (c • t) (q • (1 : Matrix Unit Unit ℚ)) = c • fromCols t ((q / c) • 1) := by
    ext k (i | i) <;> simp [mul_div_cancel₀ _ hc.ne']
  have top : (directSumSubspace S₀ U).map (fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ))) = ⊤ := by
    rw [directSumSubmodulesIdentity, ht, top_sup_eq]
  have h := (abs_le.1 (d.matrixLeCard_2 h₀ ht hU (div_pos hq hc) hn)).2
  have hc' : (0 : ℝ) < c := Rat.cast_pos.2 hc
  rw [Rat.cast_div, Real.log_div (Rat.cast_pos.2 hq).ne' hc'.ne'] at h
  rw [e, d.addIdentity_31 (submoduleSystemDirectSumSubmodules h₀ hU) _ hc.ne', top, show FiniteMassSubmoduleSystem.rank (⊤ : A.M.Sub Unit) = 1 from A.mass,
    abs_of_pos hc']
  linarith

theorem fromColsBound_2 {Γ : A.M.Sub ι'} (hΓ : A.IsStepGenerated Γ) (h₀ : A.IsStepGenerated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    {U : J → A.M.Sub Unit} (hU : ∀ j, A.IsStepGenerated (U j)) {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ}
    (hc : ∀ j, c j ≠ 0) (hg : ∀ j, StepLogCondition_2 (g j) 1) (hmapImpl : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((directSumSubspace Γ (BinaryForms.piSubspace U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.rationalMapDegreeDefect (directSumSubspace Γ (BinaryForms.piSubspace U)) (fromCols r (q • 1)) ≤ ∑ j, d.rationalMapDegreeDefect (directSumSubspace S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * lamBinEntropy ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  have hS := submoduleSystemDirectSumSubmodules hΓ (submoduleSystem hU)
  let B : J → Matrix (ι ⊕ Unit) (ι' ⊕ J) ℚ := fun j => fromBlocks (g j) 0 0 (matrixInProof_76 ℚ fun _ => j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := of fun p => B p.2 p.1
  let T : J → Matrix Unit (ι ⊕ Unit) ℚ := fun j => fromCols (c j • t) (q • 1)
  have mvPolynomialIffEval : blockDiagonal T * G = matrixInProof_76 ℚ (Prod.snd : Unit × J → J) * fromCols r (q • 1) := by
    ext ⟨k, j⟩ i
    have : (blockDiagonal T * G) (k, j) i = (T j * B j) k i := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply,
        G, Matrix.of_apply, ite_mul, zero_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        simp [Ne.symm hj']
      · simp
    rw [this, matrixEqSubmatrix, fromCols_mul_fromBlocks]
    cases i <;> simp [hr, matrixInProof_76, Matrix.one_apply, eq_comm, mul_ite]
  have norm : StepLogCondition_2 G 1 := fun p => FromColsCardSumTheory.fromBlocksInProof_3 (hg p.2) FromColsCardSumTheory.matrixInProof_303 FromColsCardSumTheory.matrixInProof_303
    (fun k i => by rw [matrixInProof_76]; split_ifs <;> simp) p.1
  have le : (directSumSubspace Γ (BinaryForms.piSubspace U)).map G ≤ SubmoduleSystem.Sub.pi fun j => directSumSubspace S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine submoduleSystemIff.2 fun j => ?_
    change arithmeticAction A.M.W (B j) x ∈ _
    rw [arithmeticActionEqElim_2, arithmeticActionEqZero, arithmeticActionEqZero, add_zero, zero_add, arithmeticActionIdentity_19]
    exact ⟨hmapImpl j ⟨_, hx.1, rfl⟩, FromColsCardSumTheory.iffEquivIdentity.1 hx.2 j⟩
  have top' : (SubmoduleSystem.Sub.pi fun j => directSumSubspace S₀ (U j)).map (blockDiagonal T) = ⊤ := by
    rw [productSubmodulesIdentity_3, ← subEqTop_7]
    congr 1
    funext j
    rw [directSumSubmodulesIdentity, smulMemMapSmulEq (hc j).isUnit, ht, top_sup_eq]
  have snd : Function.Injective (Prod.snd : Unit × J → J) := Prod.snd_injective
  have mon := d.optionEquivLeftEqZero (submoduleSystemSub_3 fun j => submoduleSystemDirectSumSubmodules h₀ (hU j)) hS (t := blockDiagonal T) (t' := blockDiagonal T * G)
    one_pos norm le (by rw [sub_self, comapSubmoduleEqTop]; exact le_top)
    (by rw [top', mvPolynomialIffEval, ← SubmoduleSystem.Sub.hIdentity, top, SubmoduleSystem.Sub.subEqTop_5 (matrixEqOne_21 snd)])
  have perm := d.submatrixIdentity_6 (Equiv.refl _) (Equiv.uniqueProd J Unit).symm hS (fromCols r (q • 1))
  rw [AnalyticOnNhdBallMapsToKroneckerData.equivEqS] at perm
  rw [submoduleSystemEqSum_3 d fun j => submoduleSystemDirectSumSubmodules h₀ (hU j), mvPolynomialIffEval, matrixEqSubmatrix, Real.log_one, mul_zero, add_zero, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unit] at mon
  exact perm.ge.trans mon

omit [DecidableEq J] in
theorem genEqAlgebraMap (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, StepLogCondition_2 t (q / c j : ℚ) := by
  obtain ⟨q, hq⟩ := Finite.exists_le fun p : J × ι => |t () p.2| * c p.1
  refine ⟨max q 1, lt_max_of_lt_right one_pos, fun j k i => ?_⟩
  rw [← Rat.cast_abs, Rat.cast_le, le_div_iff₀ (hc j)]
  exact le_max_of_le_left (hq (j, i))

end FromColsSubTheory
end ArithmeticProofFramework
