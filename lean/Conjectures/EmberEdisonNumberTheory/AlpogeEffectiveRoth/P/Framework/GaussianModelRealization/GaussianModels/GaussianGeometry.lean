module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.Closed
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.AIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.TendstoFstNormal
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.DisjointEqMove
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

structure GaussianGeometry (K : Type) [Field K] where
  M : FiniteMassSubmoduleSystem.{0} K
  mass : M.mass = 1
  F : PartitionPath MixedAlphabetIndex → M.F
  act : SubmoduleSystem.Action (renamingGroup MixedAlphabetIndex) M.toSubmoduleSystem
  rank_act : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) ((act.hom g).app ι S) = FiniteMassSubmoduleSystem.rank S
  act_step_eq_step_move : ∀ (g : renamingGroup MixedAlphabetIndex) (x : PartitionPath MixedAlphabetIndex) a, x.IsFinitelySupportedFiltration → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : HasGaussianChainLaw PartitionPath.IsFinitelySupportedFiltration F
  normal : ∀ x x' : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration → x'.IsFinitelySupportedFiltration → ∃ p q r, ∀ a b,
    FiniteMassSubmoduleSystem.rank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateGaussianTail p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : PartitionPath MixedAlphabetIndex), ξ ≠ 0 → x.IsFinitelySupportedFiltration → F (x.dilate ξ) = ξ • F x
  add : ∀ I I' (x x' : PartitionPath MixedAlphabetIndex), x.IsFiltrationOn I → x'.IsFiltrationOn I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : PartitionPath MixedAlphabetIndex), x.IsFiltrationOn I → F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (coordinatePartition I))) ⊞₂ F x
  dist_lift : ∀ (ϱ : ℝ≥0) I (x x' : PartitionPath MixedAlphabetIndex), x.IsFiltrationOn I → x'.IsFiltrationOn I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : BlockCopies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → PartitionPath MixedAlphabetIndex) (a : κ → ℝ), (∀ i j, (x i j).IsFiltrationOn (c.I j)) →
    FiniteMassSubmoduleSystem.rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      FiniteMassSubmoduleSystem.rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i)
        ((F (PartitionPath.listSum (List.ofFn (x i)))).step (a i)))

namespace GaussianGeometry
variable {K : Type} [Field K] (A : GaussianGeometry K)
def actFiltration (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : A.M.F := FiniteMassSubmoduleSystem.mapFiltration (A.act.hom g) (A.rank_act g Unit) y
theorem stepEqAct (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) (a : ℝ) : (A.actFiltration g y).step a = (A.act.hom g).app Unit (y.step a) := rfl
theorem nIdentity_2 (y : A.M.F) : A.actFiltration 1 y = y := L2Filtration.ext (funext fun _ => A.act.one Unit _)
theorem mulIdentity_18 (g h : renamingGroup MixedAlphabetIndex) (y : A.M.F) : A.actFiltration (g * h) y = A.actFiltration g (A.actFiltration h y) :=
  L2Filtration.ext (funext fun _ => A.act.mul g h Unit _)
instance : MulAction (renamingGroup MixedAlphabetIndex) A.M.F where
  smul := A.actFiltration
  one_smul := A.nIdentity_2
  mul_smul := A.mulIdentity_18
theorem arithmeticActionLeftMulMatrix (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : g • y = A.actFiltration g y := rfl
theorem isometryInProof_2 (g : renamingGroup MixedAlphabetIndex) : Isometry (A.actFiltration g) := FiniteMassSubmoduleSystem.isometryCone _ _
instance : IsIsometricSMul (renamingGroup MixedAlphabetIndex) A.M.F := ⟨A.isometryInProof_2⟩
theorem moveIdentity (g : renamingGroup MixedAlphabetIndex) {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : A.actFiltration g (A.F x) = A.F (x.move g.1) :=
  L2Filtration.ext (funext fun a => A.act_step_eq_step_move g x a h)
theorem existsFilter (g : renamingGroup MixedAlphabetIndex) : A.actFiltration g 0 = 0 := FiniteMassSubmoduleSystem.coneEqZero _ _
theorem subgroupEquivNatAbsEq_2 (g : renamingGroup MixedAlphabetIndex) (y z : A.M.F) : A.actFiltration g (y ⊞₂ z) = A.actFiltration g y ⊞₂ A.actFiltration g z :=
  FiniteMassSubmoduleSystem.coneIdentity _ _ y z
theorem subgroupEquivNatAbsEq (g : renamingGroup MixedAlphabetIndex) (ξ : ℝ≥0) (y : A.M.F) : A.actFiltration g (ξ • y) = ξ • A.actFiltration g y :=
  FiniteMassSubmoduleSystem.coneIdentity_2 _ _ ξ y
theorem natAbsIdentity_3 (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) (c : ℝ) : A.actFiltration g (y.shift c) = (A.actFiltration g y).shift c := rfl
theorem subgroupEquivMatrixEq (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : (A.actFiltration g y).firstMoment = y.firstMoment := by
  rw [L2Filtration.firstMoment, actFiltration, FiniteMassSubmoduleSystem.coneIdentity_3, L2Filtration.firstMoment]
theorem matrixIdentity_34 (g : renamingGroup MixedAlphabetIndex) (y z : A.M.F) : conePairing (A.actFiltration g y) (A.actFiltration g z) = conePairing y z := FiniteMassSubmoduleSystem.matrixIdentity_43 _ _ y z
def stepSubspaces : Set (A.M.Sub Unit) := {U | ∃ x a, PartitionPath.IsFinitelySupportedFiltration x ∧ U = (A.F x).step a}
def IsStepGenerated {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := SubmoduleSystem.GeneratedBy A.stepSubspaces ι S
theorem valueEqZero_25 : A.F PartitionPath.zero = 0 := (HasGaussianChainLaw.algebraMapMapRingHom A.mass aevalIffImpMap A.chain).1
theorem subMembership_2 : ⊤ ∈ A.stepSubspaces :=
  ⟨.zero, 0, aevalIffImpMap.zero, by rw [A.valueEqZero_25, L2Filtration.stepEqBot, ite_eq_left le_rfl]⟩
theorem subMembership_3 : ⊥ ∈ A.stepSubspaces :=
  ⟨.zero, 1, aevalIffImpMap.zero, by rw [A.valueEqZero_25, L2Filtration.stepEqBot, ite_eq_right one_pos.not_ge]⟩
theorem IsStepGenerated.arithmeticActionImpl {A : GaussianGeometry K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.IsStepGenerated S) (g : renamingGroup MixedAlphabetIndex) :
    A.IsStepGenerated ((A.act.hom g).app ι S) :=
  (A.act.hom g).matrixNeNatAbs (𝒰 := A.stepSubspaces) (𝒱 := A.stepSubspaces)
    (fun _ ⟨x, a, hx, e⟩ => .gen ⟨_, a, hx.move g.2, e ▸ A.act_step_eq_step_move g x a hx⟩) h
theorem normIdentity {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : (A.F x).firstMoment = 0 ∧ radius (A.F x) = x.norm :=
  have facts := (HasGaussianChainLaw.algebraMapMapRingHom A.mass aevalIffImpMap A.chain).2.1 x h
  ⟨facts.1, facts.2.1⟩
theorem stepEqNorm {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) (b : ℝ) : FiniteMassSubmoduleSystem.rank ((A.F x).step b) = gaussianRealReal x.norm b :=
  ((HasGaussianChainLaw.algebraMapMapRingHom A.mass aevalIffImpMap A.chain).2.1 x h).2.2.1 b
theorem matrixIdentity_249 {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (h : PartitionPath.OnCommonChain I x x') :
    conePairing (A.F x) (A.F x') = PartitionPath.entropyProfilePairing I x x' :=
  ((HasGaussianChainLaw.algebraMapMapRingHom A.mass aevalIffImpMap A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem matrixEqZero_14 {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : conePairing (A.F x) (A.F x') = 0 := by
  have sum := powEqMatrix (A.F x) (A.F x')
  rw [← A.add I I' x x' h h' hd, (A.normIdentity ⟨_, h.add h' hd⟩).2, (A.normIdentity ⟨I, h⟩).2, (A.normIdentity ⟨I', h'⟩).2,
    PartitionPath.normIdentity_10 h h' hd] at sum
  linarith
theorem valuationBound_30 (I : Finset MixedAlphabetIndex) : L2Filtration.IsOpposite (A.F (PartitionPath.F (coordinatePartition I))) (A.F (PartitionPath.negativeStep ⊤ I)) := by
  have lift := A.lift 1 I _ (PartitionPath.submoduleCondition_2 le_top)
  rw [NNReal.coe_one, PartitionPath.submoduleConditionEqAevalIff, A.valueEqZero_25, one_smul] at lift
  exact lift.symm
theorem valuationBound_40 {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') : L2Filtration.PairingsCancelOnSteps (A.F (PartitionPath.F (coordinatePartition I))) (A.F (PartitionPath.negativeStep ⊤ I)) (A.F (x.add x')) := by
  have top : (PartitionPath.F (coordinatePartition I)).IsFiltrationOn I := PartitionPath.zeroLeOneMove le_rfl
  have top' : (PartitionPath.negativeStep ⊤ I).IsFiltrationOn I := PartitionPath.submoduleCondition_2 le_top
  have chain := (h.liftValuationBound le_rfl le_rfl).2
  rw [h.valuationEqZero] at chain
  have par : IdealIndRenameBindData (A.F (PartitionPath.F (coordinatePartition I))) (A.F (PartitionPath.negativeStep ⊤ I)) (A.F x) := by
    rw [IdealIndRenameBindData, A.matrixIdentity_249 chain.1, A.matrixIdentity_249 chain.2, PartitionPath.valuationBoundIdentity_4 I x (.negativeStep ⊤ I), PartitionPath.valuationBoundIdentity_18 h,
      PartitionPath.valuationBoundIdentity_4 I x, add_neg_cancel]
  have par' : IdealIndRenameBindData (A.F (PartitionPath.F (coordinatePartition I))) (A.F (PartitionPath.negativeStep ⊤ I)) (A.F x') := by
    rw [IdealIndRenameBindData, A.matrixEqZero_14 h' top hd.symm, A.matrixEqZero_14 h' top' hd.symm, add_zero]
  rw [(A.valuationBound_30 I).iffStepAddComm, A.add I I' x x' h h' hd]
  exact par.box (A.valuationBound_30 I) par'
private theorem powIdentity_1187 {I : Finset MixedAlphabetIndex} {Y : SamplePartition MixedAlphabetIndex} (h : Y.IsSupportedOn I) : radius (A.F (PartitionPath.F Y)) ^ 2 = partitionEntropy I Y := by
  rw [(A.normIdentity ⟨I, PartitionPath.zeroLeOneMove h⟩).2, (PartitionPath.zeroLeOneMove h).normEqValuationBound, (PartitionPath.valuationBoundIdentity_5 h le_rfl).2]
private theorem distEqSub_5 {I : Finset MixedAlphabetIndex} {Y Y' : SamplePartition MixedAlphabetIndex} (h : Y.IsSupportedOn I) (le : Y ≤ Y') :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ^ 2 = partitionEntropy I Y - partitionEntropy I Y' := by
  rw [integrableOnEqIoi, A.powIdentity_1187 h, A.powIdentity_1187 (h.trans le), A.matrixIdentity_249 (PartitionPath.valuationBoundIdentity_5 h le).1,
    (PartitionPath.valuationBoundIdentity_5 h le).2]
  ring
private theorem matrixEqZero_84 {I : Finset MixedAlphabetIndex} {Y Y' : SamplePartition MixedAlphabetIndex} (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I)
    (e : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') : conePairing (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) = 0 := by
  obtain ⟨g, I', hd, keep, on⟩ := KerMkEqBijectiveOfFiniteTheory.disjointEqMove_2 h h' e
  rw [← A.matrixIdentity_34 g, A.moveIdentity g ⟨I, PartitionPath.zeroLeOneMove h⟩, A.moveIdentity g ⟨I, PartitionPath.zeroLeOneMove h'⟩, PartitionPath.moveIdentity_6, PartitionPath.moveIdentity_6, keep,
    A.matrixEqZero_14 (PartitionPath.zeroLeOneMove h) (PartitionPath.zeroLeOneMove on) hd]
theorem distLeReal {I : Finset MixedAlphabetIndex} {Y Y' : SamplePartition MixedAlphabetIndex} (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I) :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ≤
      √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y') + √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y) := by
  rw [← A.distEqSub_5 (le_inf h h') inf_le_left, ← A.distEqSub_5 (le_inf h h') inf_le_right,
    Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, add_comm]
  exact dist_triangle_left _ _ _
theorem distEqMul_5 {I : Finset MixedAlphabetIndex} {Y Y' : SamplePartition MixedAlphabetIndex} (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') :
    dist (A.F (PartitionPath.F Y)) (A.F (PartitionPath.F Y')) ^ 2 = 2 * partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y - partitionEntropy I Y' := by
  rcases hc with le | ge | e
  · rw [A.distEqSub_5 h le, inf_eq_left.2 le]
    ring
  · rw [dist_comm, A.distEqSub_5 h' ge, inf_eq_right.2 ge]
    ring
  · rw [integrableOnEqIoi, A.powIdentity_1187 h, A.powIdentity_1187 h', A.matrixEqZero_84 h h' e, e]
    ring
private def SubmoduleSystemCondition (I : Finset MixedAlphabetIndex) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) ι S
private theorem SubmoduleSystemCondition.mono {A : GaussianGeometry K} {I J : Finset MixedAlphabetIndex} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.SubmoduleSystemCondition I S) (le : I ⊆ J) : A.SubmoduleSystemCondition J S :=
  SubmoduleSystem.GeneratedBy.mono (𝒰 := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) (𝒱 := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.elimConditionMonoFinite le, e⟩) h
private theorem IsStepGenerated.existsElimInrSubring {A : GaussianGeometry K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.IsStepGenerated S) :
    ∃ I, A.SubmoduleSystemCondition I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, A.SubmoduleSystemCondition I S) → (∃ I, A.SubmoduleSystemCondition I T) →
      ∃ I, A.SubmoduleSystemCondition I S ∧ A.SubmoduleSystemCondition I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
private theorem atTopIdentity (prod : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (uniformMordellCountSharpEqRoot : ∀ a, A.IsStepGenerated (y.step a)) (mean : y.firstMoment = 0) : ∃ g, dist y (A.actFiltration g y) ^ 2 = 2 * radius y ^ 2 := by
  choose! J hJImpl using fun (S : A.M.Sub Unit) (hS : A.IsStepGenerated S) => hS.existsElimInrSubring
  obtain ⟨I', g, hd, -, hSetoid_3, hSdiffSubsetIdentity⟩ := KerMkEqBijectiveOfFiniteTheory.disjointEqMove (fin.toFinset.biUnion J)
  have on : ∀ a, A.SubmoduleSystemCondition (fin.toFinset.biUnion J) (y.step a) := fun a =>
    (hJImpl _ (uniformMordellCountSharpEqRoot a)).mono (Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩))
  have hcovInProof : ∀ a, A.SubmoduleSystemCondition I' ((A.actFiltration g y).step a) := fun a =>
    (A.act.hom g).matrixNeNatAbs (𝒰 := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move hSetoid_3 hSdiffSubsetIdentity, e ▸ A.act_step_eq_step_move g x b hx⟩) (on a)
  have zero : ∀ I a, A.SubmoduleSystemCondition I ((0 : A.M.F).step a) := fun I a => by
    rw [L2Filtration.stepEqBot]
    split_ifs
    exacts [SubmoduleSystem.GeneratedBy.top _, SubmoduleSystem.GeneratedBy.bot _]
  have signIdentity := FiniteMassSubmoduleSystem.Indep.distIdentity_29 (prod.pEqZero hd) (SubmoduleSystem.submoduleSystemGt _) (SubmoduleSystem.submoduleSystemGt _) A.mass on (zero _)
    (zero _) hcovInProof (mean.trans L2Filtration.valueEqZero_6.symm)
  rw [boxEqTop, xIdentity, dist_comm 0, ← radius, ← radius, ← matrixEqPow (A.actFiltration g y), A.matrixIdentity_34, matrixEqPow] at signIdentity
  exact ⟨g, signIdentity.trans (two_mul _).symm⟩
theorem valueEqZero_97 (prod : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.IsStepGenerated S' ∧ RealValuedLattice.rankDistance S S' < ε)
    (y : A.M.F) (h : ∀ g : renamingGroup MixedAlphabetIndex, A.actFiltration g y = y) : y.shiftByNegFirstMoment = 0 := by
  have mass : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have fix : ∀ g, A.actFiltration g y.shiftByNegFirstMoment = y.shiftByNegFirstMoment := fun g => by rw [L2Filtration.shiftByNegFirstMoment, A.natAbsIdentity_3, h]
  refine iffDistEqZeroDistIdentity.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (valueNonneg _))
  obtain ⟨z, isOpenMemTarget, fin, uniformMordellCountSharpEqRoot⟩ := Metric.dense_iff.1 (L2Filtration.denseMembership (𝒟 := {S | SubmoduleSystem.GeneratedBy A.stepSubspaces Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) dense) y (ε / 3) (by positivity)
  have valuationIff_2 : dist z.shiftByNegFirstMoment y.shiftByNegFirstMoment ≤ ε / 3 := (L2Filtration.distBound_2 mass z y).trans (Metric.mem_ball.1 isOpenMemTarget).le
  obtain ⟨g, signIdentity⟩ := A.atTopIdentity prod (y := z.shiftByNegFirstMoment) (fin.subset fun _ ⟨_, e⟩ => ⟨_, e⟩)
    (fun _ => uniformMordellCountSharpEqRoot _) (L2Filtration.valueEqZero_13 mass z)
  have close : dist z.shiftByNegFirstMoment (A.actFiltration g z.shiftByNegFirstMoment) ≤ 2 * (ε / 3) := by
    have existsMatrixFull : dist (A.actFiltration g z.shiftByNegFirstMoment) y.shiftByNegFirstMoment = dist z.shiftByNegFirstMoment y.shiftByNegFirstMoment := by rw [← (A.isometryInProof_2 g).dist_eq z.shiftByNegFirstMoment, fix]
    linarith [dist_triangle_right z.shiftByNegFirstMoment (A.actFiltration g z.shiftByNegFirstMoment) y.shiftByNegFirstMoment]
  have small : radius z.shiftByNegFirstMoment ≤ dist z.shiftByNegFirstMoment (A.actFiltration g z.shiftByNegFirstMoment) :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (radius z.shiftByNegFirstMoment)]) dist_nonneg).2
  have submoduleInProof_307 := dist_triangle_left y.shiftByNegFirstMoment 0 z.shiftByNegFirstMoment
  simp only [radius] at small ⊢
  linarith
end GaussianGeometry

end ArithmeticProofFramework
