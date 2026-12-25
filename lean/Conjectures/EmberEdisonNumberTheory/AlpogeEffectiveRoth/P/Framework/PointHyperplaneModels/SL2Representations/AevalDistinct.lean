module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StepIciData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.TorJoin
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.ComputableGtTail
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.AdjoinRootMaximalIdeal
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.MatrixIdentity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

omit [Infinite K] in
theorem SubalgebraEndUZeroStabData.stepLePow (S : SubalgebraEndUZeroStabData M) : ∃ S' : SpecialLinearGroupSubalgebraEndOne M, S'.toSubalgebraEndUZeroStabData = S := by
  obtain ⟨ρ, hu, hvImpl, ht⟩ := S.idealBound_2
  exact ⟨⟨S, ρ, fun α => congrArg _ (hu α), fun β => congrArg _ (hvImpl β), fun t => congrArg _ (ht t)⟩, rfl⟩
theorem SubalgebraEndUZeroStabData.isFiniteMeasureIdentity (S : SubalgebraEndUZeroStabData M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ), S.DerivationIntermediateFieldCondition O ∧
    FiniteMassSubmoduleSystem.rank O ≤ ε ∧ S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank n ≤ O ∧ S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.existsEventuallyGeAtTopAnd hε
  exact ⟨S.computableGtTail N, N, S.iciIdentityIioIdentity N, hN, S.iciIdentityISupLe N, S.iioIdentityISupLe N⟩
namespace SpecialLinearGroupSubalgebraEndOne
variable (S : SpecialLinearGroupSubalgebraEndOne M)
omit [Infinite K]
theorem stabInProof_9 {T : M.Sub Unit} (h : S.DerivationIntermediateFieldCondition T) (g : SpecialLinearGroup (Fin 2) K) : Stab (S.ρ g).1 T := by
  have hg : g ∈ Subgroup.closure (Set.range (specialLinearGroup_3 (A := K)) ∪ Set.range specialLinearGroup) :=
    subgroupClosure (A := K) ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨α, rfl⟩ | ⟨β, rfl⟩
    · exact S.hRangeIdentity_2 α ▸ h.stabInProof_17 α
    · exact S.hRangeIdentity β ▸ h.stabInProof_14 β
  | one => simpa using Stab.ackMembership T
  | mul g g' _ _ hg hg' => simpa using hg.mul hg'
  | inv g _ hg => simpa only [map_inv] using hg.fderivIdentity
theorem valuationIdentity_37 : S.isWeightedHomogeneousIffFilter (0 : K) = S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 :=
  xIdentity_29 fun _ => ((S.hRangeIdentity_2 0).trans S.signInl.valuationLeGam).symm ▸ Stab.ackMembership _
theorem onePointIdentity_13 : S.isWeightedHomogeneousIffFilter OnePoint.infty = S.toSubalgebraEndIdemSupportIdentityData_2.w' := by
  have hu : ∀ α, S.ρ (specialLinearGroup_3 α) = S.mvPolynomialEqDet α := fun α => Units.ext (S.hRangeIdentity_2 α)
  have hvImpl : ∀ β, S.ρ (specialLinearGroup β) = S.morGt β := fun β => Units.ext (S.hRangeIdentity β)
  have e : S.ρ (specialLinearGroup_4 OnePoint.infty) = addLeMax_2 S.mvPolynomialEqDet S.morGt 1 := by simp only [onePointInfty_6, addLeMax_2, map_mul, hu, hvImpl]
  refine L2Filtration.ext (funext fun a => ?_)
  rw [isWeightedHomogeneousIffFilter, stepIdentity_6, e]
  exact congrFun (S.morGtEqMatrix one_ne_zero) _
theorem stepEqSub_4 (a : ℝ) : (S.isWeightedHomogeneousIffFilter (1 : K)).step a = (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank ⌈a - 1 / 2⌉).subInProof_3 (S.u 1) := by
  rw [isWeightedHomogeneousIffFilter, stepIdentity_6, ← S.hRangeIdentity_2]
  rfl
theorem valuationEqMatrixIdentity (g : SpecialLinearGroup (Fin 2) K) : subalgebraEndStep (S.ρ g) S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 = S.isWeightedHomogeneousIffFilter (matrixIdentity_3 (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, e⟩ := gEqMul _ (matrixIdentityEqZero g)
  let G := S.toSubalgebraEndIdemSupportIdentityData_2
  have fix : subalgebraEndStep (S.ρ (specialLinearGroup_2 t * specialLinearGroup β))
      G.valuationInProof_2 = G.valuationInProof_2 := by
    apply xIdentity_29
    intro a
    let n : ℤ := ⌈a - 1 / 2⌉
    have ht : Stab (G.instMulIdentityCard fun i => (t : K) ^ (-2 * i - 1))
        (G.oneLeFinrank n) := by
      rw [G.iciIdentity_3]
      exact G.stabInProof_13 _ _
    have hβ : Stab (S.v β) (G.oneLeFinrank n) :=
      (S.submonoidInProof_25 β).adjoinLeSubmodule n
    rw [map_mul, Units.val_mul, S.hIcoIdentity, S.hRangeIdentity, G.valuationEqSub]
    exact Stab.mul ht hβ
  rw [isWeightedHomogeneousIffFilter, ← congrArg (subalgebraEndStep (S.ρ (specialLinearGroup_4 _))) fix, ← mulIdentity_313, ← map_mul, ← e, mul_inv_cancel_left]
private theorem algebraMapEqMatrixDependent {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.isWeightedHomogeneousIffFilter s = subalgebraEndStep (S.ρ g) S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 ∧ S.isWeightedHomogeneousIffFilter s' = subalgebraEndStep (S.ρ g) S.toSubalgebraEndIdemSupportIdentityData_2.w' := by
  obtain ⟨g, rfl, rfl⟩ := matrixIdentityIdentity_7 h
  refine ⟨g, (S.valuationEqMatrixIdentity g).symm, ?_⟩
  have e := S.valuationEqMatrixIdentity (g * specialLinearGroup_4 OnePoint.infty)
  rw [map_mul, mulIdentity_313, ← isWeightedHomogeneousIffFilter, S.onePointIdentity_13] at e
  simpa [onePointInfty_7, Matrix.mul_apply, Fin.sum_univ_two] using e.symm
theorem valuationSub {s s' : OnePoint K} (h : s ≠ s') : L2Filtration.IsOpposite (S.isWeightedHomogeneousIffFilter s) (S.isWeightedHomogeneousIffFilter s') := by
  obtain ⟨g, e, e'⟩ := S.algebraMapEqMatrixDependent h
  rw [e, e']
  exact stabInProof_18 _ S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_9
theorem matrixIdentityStab {T : M.Sub Unit} (hT : S.DerivationIntermediateFieldCondition T) {s s' : OnePoint K} (h : s ≠ s') :
    L2Filtration.PairingsCancelAt (S.isWeightedHomogeneousIffFilter s) (S.isWeightedHomogeneousIffFilter s') T := by
  obtain ⟨g, e, e'⟩ := S.algebraMapEqMatrixDependent h
  rw [e, e']
  exact matrixIdentity_358 (S.stabInProof_9 hT g) ((S.toSubalgebraEndIdemSupportIdentityData_2.sEqStep_2 T).2 hT.1)
theorem aevalDistinct_4 {O : M.Sub Unit} (hO : S.DerivationIntermediateFieldCondition O) {n : ℕ} (h₁ : S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank n ≤ O) (h₂ : S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-n) ≤ O) :
    ∃ S' : SpecialLinearGroupSubalgebraEndOne (sNeMass ⊤ O le_top), S'.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 n ∧ (∀ s, S'.isWeightedHomogeneousIffFilter s = constantCoeffMemRange ⊤ O le_top (S.isWeightedHomogeneousIffFilter s)) ∧
      ∀ T, S.DerivationIntermediateFieldCondition T → S'.DerivationIntermediateFieldCondition (finrankBound ⊤ O le_top Unit T) :=
  ⟨S.adjoinRootMaximalIdeal hO (S.stabInProof_9 hO), S.toSubalgebraEndIdemSupportIdentityData_2.iioIci hO.1 h₁ h₂, S.leTopIdentity hO _, fun _ => hO.adjoinRootMaximalIdeal⟩
end SpecialLinearGroupSubalgebraEndOne
end ArithmeticProofFramework.ResidueGeometry
