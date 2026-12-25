module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MoveAct

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ : Type}

section NameSpanChartKindData
variable {I J : Finset MixedAlphabetIndex}
private theorem valuationBound_102 (I : Finset MixedAlphabetIndex) : (PartitionPath.F (coordinatePartition I)).IsFiltrationOn I := PartitionPath.zeroLeOneMove le_rfl
private theorem submoduleCondition_64 (I : Finset MixedAlphabetIndex) : (PartitionPath.negativeStep ⊤ I).IsFiltrationOn I := PartitionPath.submoduleCondition_2 le_top

private theorem addIdentity_13 (I J : Finset MixedAlphabetIndex) :
    (PartitionPath.F (coordinatePartition I)).add (PartitionPath.F (coordinatePartition J)) = PartitionPath.F (coordinatePartition (I ∪ J)) := by
  funext t
  simp only [PartitionPath.add, PartitionPath.F, valuationBoundIdentity_3]
  split_ifs <;> simp
private theorem submoduleConditionIdentity_4 (I J : Finset MixedAlphabetIndex) : (PartitionPath.negativeStep ⊤ I).add (PartitionPath.negativeStep ⊤ J) = PartitionPath.negativeStep ⊤ (I ∪ J) := by
  funext t
  simp only [PartitionPath.add, PartitionPath.negativeStep, unionIdentity_7, top_inf_eq]
  split_ifs with h₀ h₁ h₁
  exacts [bot_sup_eq _, rfl, absurd (h₁.trans (by norm_num)) h₀, top_inf_eq _]

theorem submoduleSizeIdentity_2 (hd : Disjoint I J) : entropyFiltration W (submoduleSize (I ∪ J)) = entropyFiltration W (submoduleSize I) ⊞₂ entropyFiltration W (submoduleSize J) :=
  (congrArg W.F (addIdentity_13 I J)).symm.trans (W.add I J _ _ (valuationBound_102 I) (valuationBound_102 J) hd)
theorem unionIdentity_2 (hd : Disjoint I J) : negCoordinateFiltration W (I ∪ J) = negCoordinateFiltration W I ⊞₂ negCoordinateFiltration W J :=
  (congrArg W.F (submoduleConditionIdentity_4 I J)).symm.trans (W.add I J _ _ (submoduleCondition_64 I) (submoduleCondition_64 J) hd)
theorem submoduleSize_3 (I : Finset MixedAlphabetIndex) : L2Filtration.IsOpposite (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) := W.valuationBound_30 I
private theorem submoduleSize_25 {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (hd : Disjoint I J) :
    IdealIndRenameBindData (entropyFiltration W (submoduleSize J)) (negCoordinateFiltration W J) (W.F x) :=
  (congrArg₂ (· + ·) (W.matrixEqZero_14 h (valuationBound_102 J) hd) (W.matrixEqZero_14 h (submoduleCondition_64 J) hd)).trans (add_zero 0)
theorem unionIdentity (hd : Disjoint I J) : negCoordinateFiltration W I = entropyFiltration W (submoduleSize J) ⊞₂ negCoordinateFiltration W (I ∪ J) := by
  rw [unionIdentity_2 hd, boxMidIdentityEq (entropyFiltration W (submoduleSize J))]
  exact (IdealIndRenameBindData.equivEqZero ((boxMidIdentityEq _ _).trans (submoduleSize_3 J)) (submoduleSize_25 (submoduleCondition_64 I) hd).symm).symm
theorem topEqSubmoduleSize (hd : Disjoint I J) : entropyFiltration W (submoduleSize I) = entropyFiltration W (submoduleSize (I ∪ J)) ⊞₂ negCoordinateFiltration W J := by
  rw [submoduleSizeIdentity_2 hd]
  exact (IdealIndRenameBindData.equivEqZero (submoduleSize_3 J) (submoduleSize_25 (valuationBound_102 I) hd)).symm

private theorem topEqZero_3 (I : Finset MixedAlphabetIndex) : (entropyFiltration W (submoduleSize I)).firstMoment = 0 := (W.normIdentity ⟨I, valuationBound_102 I⟩).1

theorem submoduleSize_10 {S : W.M.Sub Unit} (h : S ∈ W.M.genClosure (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) Unit) :
    L2Filtration.PairingsCancelAt (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) S := by
  refine FiniteMassSubmoduleSystem.subIffClosureSubset (submoduleSize_3 I) (topEqZero_3 I) ?_ h
  rintro _ ⟨x, a, -, on, rfl⟩
  have := W.valuationBound_40 on (PartitionPath.aevalIff_6 (I := ∅)) (Finset.disjoint_empty_right I) a
  rwa [PartitionPath.aevalIffEqX] at this
theorem submoduleSize_5 {S : W.M.Sub Unit} (h : StepIntegrableCondition_2 W I S) : L2Filtration.PairingsCancelAt (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) S := by
  refine FiniteMassSubmoduleSystem.subIffClosureSubset (submoduleSize_3 I) (topEqZero_3 I) ?_ h
  rintro _ ⟨J, hd, x, a, -, on, rfl⟩
  have := W.valuationBound_40 PartitionPath.aevalIff_6 on hd a
  rwa [PartitionPath.add_comm', PartitionPath.aevalIffEqX] at this

theorem RenamingDisjointCondition.comapBound [W.IsDense] {y : W.M.F} (h : RenamingDisjointCondition I y) : L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) y := by
  obtain ⟨α, h₀, h₁⟩ := GaussianGeometry.IsDense.exists_ne_zero_ne_one (W := W)
  refine ((submoduleSize_3 I).sEqStep y).2 ((isClosedInProof_6 _ _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_))
  obtain ⟨J, z, isOpenMemTarget, -, uniformMordellCountSharpEqRoot⟩ := distLeRange_2 y (half_pos hε)
  obtain ⟨D, hd, hJImpl⟩ : ∃ D, Disjoint I D ∧ J ⊆ I ∪ D := ⟨J \ I, Finset.disjoint_sdiff, by grind⟩
  have topInProof := submoduleSize_3 (W := W) (I ∪ D)
  have cc := isClosedProjIdentity topInProof
  have hz : IdealIndRenameBindData (entropyFiltration W (submoduleSize (I ∪ D))) (negCoordinateFiltration W (I ∪ D)) z := (topInProof.sEqStep z).1 fun t =>
    submoduleSize_10 (FiniteMassSubmoduleSystem.impMonoSubset (moveSubset hJImpl) (FiniteMassSubmoduleSystem.sMembership_3 (uniformMordellCountSharpEqRoot t)))
  have top : L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize D)) (negCoordinateFiltration W D) (entropyFiltration W (submoduleSize (I ∪ D))) := by
    have := W.valuationBound_40 (valuationBound_102 D) (valuationBound_102 I) hd.symm
    rwa [addIdentity_13, Finset.union_comm] at this
  have neg : L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize D)) (negCoordinateFiltration W D) (negCoordinateFiltration W (I ∪ D)) := by
    have := W.valuationBound_40 (submoduleCondition_64 D) (submoduleCondition_64 I) hd.symm
    rwa [submoduleConditionIdentity_4, Finset.union_comm] at this
  have comapBoundZeroLeOneLe := FiniteMassSubmoduleSystem.projInProof_3 h₀ h₁ (submoduleSize_3 D) (topEqZero_3 D) topInProof top neg fun t => submoduleSize_5 (h.existsMvPolynomialAeval hd.symm t)
  rw [(submoduleSize_3 D).sEqStep] at top neg comapBoundZeroLeOneLe
  refine ⟨proj _ y, ?_, ((distBound_14 cc y hz).trans isOpenMemTarget).trans_lt (half_lt_self hε)⟩
  rw [Set.mem_ofPred_eq, topEqSubmoduleSize hd, unionIdentity hd, boxMidIdentityEq (entropyFiltration W (submoduleSize D))]
  exact (matrixIdentityHnEq ((boxMidIdentityEq _ _).trans (submoduleSize_3 D)) topInProof (IdealIndRenameBindData.symm top) (IdealIndRenameBindData.symm neg)).2 _ (IdealIndRenameBindData.symm comapBoundZeroLeOneLe)
    (projMembership cc y)
end NameSpanChartKindData

namespace FamElimInrDepNilData
theorem Is.top {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.Is Z) : B.top W = entropyFiltration W Z := by rw [FamElimInrDepNilData.top, ← h]; rfl
theorem topEqSubmoduleSize (B : FamElimInrDepNilData) : B.top W = B.g • entropyFiltration W (submoduleSize B.I) := by
  rw [entropyFiltration, setoidIdentity, moveIdentity_2 B.g ⟨_, valuationBound_102 B.I⟩, PartitionPath.moveIdentity_6]
  rfl
theorem topInProof (B : FamElimInrDepNilData) : L2Filtration.IsOpposite (B.top W) (B.existsCharZeroIsAlgClosed W) := by
  rw [topEqSubmoduleSize]
  exact setoidInProof_13 B.g (submoduleSize_3 B.I)
theorem moveEqTop (g : mixedRenamingGroup) (B : FamElimInrDepNilData) : (B.move g).top W = g • B.top W ∧ (B.move g).existsCharZeroIsAlgClosed W = g • B.existsCharZeroIsAlgClosed W := by
  rw [topEqSubmoduleSize, topEqSubmoduleSize]
  exact ⟨mul_smul _ _ _, mul_smul _ _ _⟩
private theorem subIdentity_113 (B : FamElimInrDepNilData) :
    B.existsCharZeroIsAlgClosed W = W.F fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then B.evalEqFderiv else ⊤ := by
  rw [FamElimInrDepNilData.existsCharZeroIsAlgClosed, negCoordinateFiltration, moveIdentity_2 B.g ⟨_, submoduleCondition_64 B.I⟩]
  refine congrArg W.F (funext fun t => ?_)
  rw [PartitionPath.move, PartitionPath.negativeStep, top_inf_eq]
  split_ifs
  exacts [Setoid.ext fun _ _ => B.g.1.symm.injective.eq_iff, rfl, rfl]
theorem subIdentityBackEq {B B' : FamElimInrDepNilData} (h : B.evalEqFderiv = B'.evalEqFderiv) : B.existsCharZeroIsAlgClosed W = B'.existsCharZeroIsAlgClosed W := by rw [subIdentity_113, subIdentity_113, h]
private theorem subalgebraMvPolynomial.congr {B B' : FamElimInrDepNilData} (h : B.existsArithmeticAbelianHeights = B'.existsArithmeticAbelianHeights) (h' : B.evalEqFderiv = B'.evalEqFderiv) {y : W.M.F} (hy : B.subalgebraMvPolynomial W y) :
    B'.subalgebraMvPolynomial W y := by
  have back : ∀ {Y Y' : SamplePartition MixedAlphabetIndex}, Y.move B.g.1 = Y'.move B'.g.1 → Y.move (B'.g⁻¹ * B.g).1 = Y' := fun e => by
    rw [Subgroup.coe_mul, SamplePartition.move_mul, e, ← SamplePartition.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    rfl
  have := StepIntegrableCondition.move (back h) (back h') hy
  rwa [smul_smul, mul_inv_cancel_right] at this
theorem iffSubringTopSubring {B B' : FamElimInrDepNilData} (h : B.existsArithmeticAbelianHeights = B'.existsArithmeticAbelianHeights) (h' : B.evalEqFderiv = B'.evalEqFderiv) (y : W.M.F) :
    B.subalgebraMvPolynomial W y ↔ B'.subalgebraMvPolynomial W y := ⟨subalgebraMvPolynomial.congr h h', subalgebraMvPolynomial.congr h.symm h'.symm⟩
theorem subringTop (B : FamElimInrDepNilData) : B.subringInProof_3 (B.top W) ∧ B.subringInProof_3 (B.existsCharZeroIsAlgClosed W) := by
  rw [FamElimInrDepNilData.subringInProof_3, FamElimInrDepNilData.subringInProof_3, topEqSubmoduleSize, FamElimInrDepNilData.existsCharZeroIsAlgClosed, inv_smul_smul, inv_smul_smul]
  exact ⟨moveIdentity_4 (valuationBound_102 B.I), moveIdentity_4 (submoduleCondition_64 B.I)⟩
private theorem yLeSetoid {g : mixedRenamingGroup} {Y : SamplePartition MixedAlphabetIndex} {Z : MixedSampleSpace → Γ} (h : Y.move g.1 ≤ Setoid.ker Z) :
    Y ≤ Setoid.ker (moveVar g⁻¹ Z) := by
  rw [← SamplePartition.moveIff g.1, setoidEqElimInr, ← SamplePartition.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
  exact h
theorem ArithmeticCondition.symm {B B₁ B₂ : FamElimInrDepNilData} (h : B.ArithmeticCondition B₁ B₂) : B.ArithmeticCondition B₂ B₁ := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  exact ⟨g, I₂, I₁, hd.symm, v₂, c₂, v₁, c₁, Finset.union_comm I₁ I₂ ▸ v, Finset.union_comm I₁ I₂ ▸ c⟩
theorem ArithmeticCondition.topIdentity {B B₁ B₂ : FamElimInrDepNilData} (h : B.ArithmeticCondition B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.existsCharZeroIsAlgClosed W = B₁.existsCharZeroIsAlgClosed W ⊞₂ B₂.existsCharZeroIsAlgClosed W ∧ B₁.existsCharZeroIsAlgClosed W = B₂.top W ⊞₂ B.existsCharZeroIsAlgClosed W := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  have top : ∀ {B : FamElimInrDepNilData} {I}, B.existsArithmeticAbelianHeights = (FamElimInrDepNilData.mk g I).existsArithmeticAbelianHeights → B.top W = g • entropyFiltration W (submoduleSize I) := fun {B I} e => by
    rw [← topEqSubmoduleSize ⟨g, I⟩, FamElimInrDepNilData.top, FamElimInrDepNilData.top, e]
  have neg : ∀ {B : FamElimInrDepNilData} {I}, B.evalEqFderiv = (FamElimInrDepNilData.mk g I).evalEqFderiv → B.existsCharZeroIsAlgClosed W = g • negCoordinateFiltration W I := subIdentityBackEq
  rw [top v, top v₁, top v₂, neg c, neg c₁, neg c₂, ← isometrySmulLipschitzWithEq, ← isometrySmulLipschitzWithEq, ← isometrySmulLipschitzWithEq, ← submoduleSizeIdentity_2 hd, ← unionIdentity hd,
    ← unionIdentity_2 hd]
  exact ⟨rfl, rfl, rfl⟩
theorem ArithmeticCondition.on {B B₁ B₂ : FamElimInrDepNilData} (h : B.ArithmeticCondition B₁ B₂) {y : W.M.F} (hy : B₁.subringInProof_3 y) : B.subringInProof_3 y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (subringIff_2 v c y).2 (RenamingDisjointCondition.mono ((subringIff_2 v₁ c₁ y).1 hy) Finset.subset_union_left)
theorem ArithmeticCondition.existsMvPolynomialAeval {B B₁ B₂ : FamElimInrDepNilData} (h : B.ArithmeticCondition B₁ B₂) {y : W.M.F} (hy : B.subalgebraMvPolynomial W y) : B₁.subalgebraMvPolynomial W y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (iffSubringTopSubring v₁ c₁ y).2 (StepIntegrableCondition.mono ((iffSubringTopSubring v c y).1 hy) Finset.subset_union_left)
theorem isClosedInProof_4 (B : FamElimInrDepNilData) : SmulBoxSpanDisjointUnionRightData {y | B.subalgebraMvPolynomial W y} ∧ IsClosed {y | B.subalgebraMvPolynomial W y} := by
  obtain ⟨cone, closed⟩ := isClosedInProof_5 (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, closed.preimage (continuous_const_smul B.g⁻¹)⟩
  · rw [Set.mem_ofPred_eq, FamElimInrDepNilData.subalgebraMvPolynomial, valueEqZero_4]
    exact cone.zero
  · rw [Set.mem_ofPred_eq, FamElimInrDepNilData.subalgebraMvPolynomial, smul_comm]
    exact cone.smul c _ hx
  · rw [Set.mem_ofPred_eq, FamElimInrDepNilData.subalgebraMvPolynomial, isometrySmulLipschitzWithEq]
    exact cone.box _ hx _ hy
private theorem topInProof_54 {B : FamElimInrDepNilData} {y : W.M.F}
    (h : L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize B.I)) (negCoordinateFiltration W B.I) (B.g⁻¹ • y)) : L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y := by
  have := indStep B.g h
  rwa [smul_inv_smul, ← topEqSubmoduleSize] at this
theorem lamInProof_4 {B : FamElimInrDepNilData} {y : W.M.F} (h : B.subalgebraMvPolynomial W y) : L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y :=
  topInProof_54 fun t => submoduleSize_5 (h t)
end FamElimInrDepNilData

variable [W.IsDense]
theorem FamElimInrDepNilData.ArithmeticCondition.subringIffSubmoduleMatrix {B B₁ B₂ : FamElimInrDepNilData} (h : B.ArithmeticCondition B₁ B₂) {y : W.M.F} (hy : B₂.subringInProof_3 y) : B₁.subalgebraMvPolynomial W y := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, -, -⟩ := h
  exact (FamElimInrDepNilData.iffSubringTopSubring v₁ c₁ y).2 (RenamingDisjointCondition.existsMvPolynomialAeval ((FamElimInrDepNilData.subringIff_2 v₂ c₂ y).1 hy) hd)
theorem IsFixedByStabilizer.existsMvPolynomialAeval {Z : MixedSampleSpace → Γ} {y : W.M.F} (h : IsFixedByStabilizer Z y) {B : FamElimInrDepNilData} (hZImpl : B.LocSetoidCondition Z) : B.subalgebraMvPolynomial W y := by
  obtain ⟨A, hA⟩ := (hZImpl.1.locInProof B.g⁻¹).existsElimInrSubring
  have on : SamplePartition.IsSupportedOn (Setoid.ker (moveVar B.g⁻¹ Z)) (A \ B.I) :=
    (valuationBoundIdentity_8 A B.I).le.trans (sup_le hA (FamElimInrDepNilData.yLeSetoid hZImpl.2))
  exact ((h.smul B.g⁻¹).renamingZIdentity (dependsOnIffElimInr.2 on)).existsMvPolynomialAeval Finset.disjoint_sdiff
theorem FamElimInrDepNilData.topInProof_3 {B : FamElimInrDepNilData} {y : W.M.F} (h : B.subringInProof_3 y) : L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y :=
  FamElimInrDepNilData.topInProof_54 (RenamingDisjointCondition.comapBound h)
theorem FamElimInrDepNilData.matrixIdentity_74 {B : FamElimInrDepNilData} {x y : W.M.F} (hx : B.subringInProof_3 x) (hy : B.subringInProof_3 y) :
    conePairing (B.top W) (x ⊞₂ y) = conePairing (B.top W) x + conePairing (B.top W) y :=
  IdealIndRenameBindData.matrixIdentity_15 B.topInProof ((B.topInProof.sEqStep x).1 (FamElimInrDepNilData.topInProof_3 hx)) ((B.topInProof.sEqStep y).1 (FamElimInrDepNilData.topInProof_3 hy))
theorem matrixIdentity_74 [Fintype Γ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) {x y : W.M.F} (hx : IsFixedByStabilizer E x) (hy : IsFixedByStabilizer E y) :
    conePairing (entropyFiltration W E) (x ⊞₂ y) = conePairing (entropyFiltration W E) x + conePairing (entropyFiltration W E) y := by
  obtain ⟨E', -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeIdentity ind.symm
  rw [← hB.top]
  exact FamElimInrDepNilData.matrixIdentity_74 (hx.on hB.ge) (hy.on hB.ge)

end ArithmeticProofFramework.ResidueGeometry
