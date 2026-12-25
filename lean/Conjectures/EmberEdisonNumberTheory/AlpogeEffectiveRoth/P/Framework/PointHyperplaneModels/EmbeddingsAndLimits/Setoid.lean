module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.GaussianGeometryIsDense
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ : Type}

theorem Loc.existsElimInrSubring {Z : MixedSampleSpace → Γ} (h : Loc Z) : ∃ I, SamplePartition.IsSupportedOn (Setoid.ker Z) I :=
  h.imp fun _ => dependsOnIffElimInr.1
theorem setoidBound_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : IsDeterminedBy Z' Z) : Setoid.ker Z ≤ Setoid.ker Z' :=
  fun _ _ e => h _ _ e
theorem setoidIdentity_9 (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : Setoid.ker (pairVariables Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => Prod.ext_iff
theorem partitionEntropy_ker_eq_entropy {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : SamplePartition.IsSupportedOn (Setoid.ker Z) I) : partitionEntropy I (Setoid.ker Z) = H Z :=
  (setoidIdentity_13 (dependsOnIffElimInr.2 h)).symm
theorem moveIdentity_2 (g : mixedRenamingGroup) {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : g • W.F x = W.F (x.move g.1) := W.moveIdentity g h

theorem setoidKer {Z : MixedSampleSpace → Γ} (h : Loc Z) : (PartitionPath.F (Setoid.ker Z)).IsFinitelySupportedFiltration := h.existsElimInrSubring.imp fun _ => PartitionPath.zeroLeOneMove
theorem locIdentity (g : mixedRenamingGroup) {Z : MixedSampleSpace → Γ} (h : Loc Z) : g • entropyFiltration W Z = entropyFiltration W (moveVar g Z) := by
  rw [entropyFiltration, entropyFiltration, moveIdentity_2 g (setoidKer h), PartitionPath.moveIdentity_6, setoidEqElimInr]
theorem leAntisymmSetoidBoundEq {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : IsDeterminedBy Z Z') (h' : IsDeterminedBy Z' Z) : entropyFiltration W Z = entropyFiltration W Z' := by
  rw [entropyFiltration, entropyFiltration, le_antisymm (setoidBound_2 h') (setoidBound_2 h)]
theorem submoduleMatrix_3 {Z : MixedSampleSpace → Γ} (h : Loc Z) : IsFixedByStabilizer Z (entropyFiltration W Z) := fun g hg => by rw [locIdentity g h, hg]
theorem eqvSubmodule [Fintype Γ] : Eqv (entropyFiltration W : (MixedSampleSpace → Γ) → W.M.F) := fun g _ hE => locIdentity g hE.1
theorem valueEqZero_20 (c : Γ) : entropyFiltration W (fun _ => c) = 0 := by
  rw [entropyFiltration, show Setoid.ker (fun _ : MixedSampleSpace => c) = ⊤ from top_le_iff.1 fun _ _ _ => rfl]
  exact W.valueEqZero_25
private theorem setoidIdentity_29 {Z : MixedSampleSpace → Γ} (h : Loc Z) : (PartitionPath.F (Setoid.ker Z)).norm ^ 2 = H Z := by
  obtain ⟨I, hI⟩ := h.existsElimInrSubring
  rw [(PartitionPath.zeroLeOneMove hI).normEqValuationBound, (PartitionPath.valuationBoundIdentity_5 hI le_rfl).2, partitionEntropy_ker_eq_entropy hI]
theorem rankMeasure_entropyFiltration_eq_gaussian {Z : MixedSampleSpace → Γ} (h : Loc Z) : (entropyFiltration W Z).rankMeasure = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine L2Filtration.measureExtOfIciEq _ fun a => ?_
  have map := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (PartitionPath.F (Setoid.ker Z)).norm
  rw [mul_zero, mul_one] at map
  rw [entropyFiltration, FiniteMassSubmoduleSystem.subCardEq, W.stepEqNorm (setoidKer h), gaussianRealReal, ← setoidIdentity_29 h, Real.toNNReal_of_nonneg (sq_nonneg _),
    ← map, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl
theorem radius_sq_entropyFiltration_eq_entropy {Z : MixedSampleSpace → Γ} (h : Loc Z) : radius (entropyFiltration W Z) ^ 2 = H Z := by
  rw [entropyFiltration, (W.normIdentity (setoidKer h)).2, setoidIdentity_29 h]
theorem conePairing_eq_entropy_of_isDeterminedBy {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) :
    conePairing (entropyFiltration W Z) (entropyFiltration W Z') = H Z' := by
  obtain ⟨I, hI⟩ := h.existsElimInrSubring
  have chain := PartitionPath.valuationBoundIdentity_5 hI (setoidBound_2 h')
  rw [entropyFiltration, entropyFiltration, W.matrixIdentity_249 chain.1, chain.2, partitionEntropy_ker_eq_entropy (hI.trans (setoidBound_2 h'))]
theorem distEqSub_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) :
    dist (entropyFiltration W Z) (entropyFiltration W Z') ^ 2 = H Z - H Z' := by
  rw [integrableOnEqIoi, radius_sq_entropyFiltration_eq_entropy h, radius_sq_entropyFiltration_eq_entropy (h.rootSharpMordellConjecture h'), conePairing_eq_entropy_of_isDeterminedBy h h']
  ring
theorem dist_entropyFiltration_le_sqrt_condEntropy_add {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (entropyFiltration W Z) (entropyFiltration W Z') ≤ √(H (pairVariables Z Z') - H Z') + √(H (pairVariables Z Z') - H Z) := by
  obtain ⟨I, hI⟩ := (h.evalEqZero h').existsElimInrSubring
  have h₁ : SamplePartition.IsSupportedOn (Setoid.ker Z) I := hI.trans ((setoidIdentity_9 Z Z').le.trans inf_le_left)
  have h₂ : SamplePartition.IsSupportedOn (Setoid.ker Z') I := hI.trans ((setoidIdentity_9 Z Z').le.trans inf_le_right)
  rw [← partitionEntropy_ker_eq_entropy hI, ← partitionEntropy_ker_eq_entropy h₁, ← partitionEntropy_ker_eq_entropy h₂, setoidIdentity_9]
  exact W.distLeReal h₁ h₂
theorem entropyFiltration_pair_and_orthogonal_of_indep {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') :
    entropyFiltration W (pairVariables Z Z') = entropyFiltration W Z ⊞₂ entropyFiltration W Z' ∧ conePairing (entropyFiltration W Z) (entropyFiltration W Z') = 0 := by
  have loc := h.1.evalEqZero h.2.1
  obtain ⟨I, hI⟩ := loc.existsElimInrSubring
  have h₁ : SamplePartition.IsSupportedOn (Setoid.ker Z) I := hI.trans ((setoidIdentity_9 Z Z').le.trans inf_le_left)
  have h₂ : SamplePartition.IsSupportedOn (Setoid.ker Z') I := hI.trans ((setoidIdentity_9 Z Z').le.trans inf_le_right)
  have supportIdentity : conePairing (entropyFiltration W Z) (entropyFiltration W Z') = 0 := by
    have sq : dist (entropyFiltration W Z) (entropyFiltration W Z') ^ 2 = _ := W.distEqMul_5 h₁ h₂
      (.inr (.inr (by rw [← setoidIdentity_9, partitionEntropy_ker_eq_entropy hI, partitionEntropy_ker_eq_entropy h₁, partitionEntropy_ker_eq_entropy h₂, h.H])))
    rw [← setoidIdentity_9, partitionEntropy_ker_eq_entropy hI, partitionEntropy_ker_eq_entropy h₁, partitionEntropy_ker_eq_entropy h₂, h.H, integrableOnEqIoi, radius_sq_entropyFiltration_eq_entropy h.1, radius_sq_entropyFiltration_eq_entropy h.2.1] at sq
    linarith
  have sum : radius (entropyFiltration W Z ⊞₂ entropyFiltration W Z') ^ 2 = H Z + H Z' := by
    rw [powEqMatrix, radius_sq_entropyFiltration_eq_entropy h.1, radius_sq_entropyFiltration_eq_entropy h.2.1, supportIdentity, mul_zero, add_zero]
  refine ⟨wIdentity ((sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 ?_) ?_, supportIdentity⟩
  · rw [sum, radius_sq_entropyFiltration_eq_entropy loc, h.H]
  · rw [sum, conePairing_eq_entropy_of_isDeterminedBy loc fun _ _ e => congrArg Prod.fst e, conePairing_eq_entropy_of_isDeterminedBy loc fun _ _ e => congrArg Prod.snd e]

theorem actIndEq (g : mixedRenamingGroup) (y : W.M.F) : (g • y).rankMeasure = y.rankMeasure ∧ (g • y).firstMoment = y.firstMoment :=
  ⟨L2Filtration.stepIdentityEq _ (W.rank_act g Unit) (W.act.hom g).appEqTop y, W.subgroupEquivMatrixEq g y⟩
theorem indStep (g : mixedRenamingGroup) {n n' y : W.M.F} (h : L2Filtration.PairingsCancelOnSteps n n' y) : L2Filtration.PairingsCancelOnSteps (g • n) (g • n') (g • y) := fun a => by
  have ind : L2Filtration.ofLatticeElement ((g • y).step a) = g • L2Filtration.ofLatticeElement (y.step a) :=
    (L2Filtration.stepIdentityApplyIteEq _ (W.rank_act g Unit) (W.act.hom g).appEqTop _).symm
  rw [L2Filtration.PairingsCancelAt, ind, matrixIdentity_11, matrixIdentity_11]
  exact h a
theorem setoidInProof_13 (g : mixedRenamingGroup) {n n' : W.M.F} (h : L2Filtration.IsOpposite n n') : L2Filtration.IsOpposite (g • n) (g • n') := by
  rw [L2Filtration.IsOpposite, ← isometrySmulLipschitzWithEq, h, valueEqZero_4]

end ArithmeticProofFramework.ResidueGeometry
