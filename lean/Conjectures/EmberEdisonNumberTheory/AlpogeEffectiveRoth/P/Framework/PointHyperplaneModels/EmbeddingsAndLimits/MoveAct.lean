module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ : Type}

theorem valuationBoundIdentity_8 (A I : Finset MixedAlphabetIndex) : coordinatePartition (A \ I) = coordinatePartition A ⊔ outsidePartition I := by
  refine le_antisymm (fun a b e => ?_) (sup_le (ElimCondition.valuationBoundBound Finset.sdiff_subset) ElimCondition.memSdiffLe)
  refine (coordinatePartition A ⊔ outsidePartition I).trans' (y := fun n => if n ∈ A then a n else b n)
    (le_sup_left (a := coordinatePartition A) (ElimCondition.valuationBoundIff.2 fun n hn => (ite_eq_left hn).symm))
    (le_sup_right (b := outsidePartition I) (ElimCondition.iffElimCondition.2 fun n hn => ?_))
  split_ifs with h
  exacts [ElimCondition.valuationBoundIff.1 e n (Finset.mem_sdiff.2 ⟨h, hn⟩), rfl]
theorem valuationBoundIdentity_20 (A I : Finset MixedAlphabetIndex) : outsidePartition (A \ I) = coordinatePartition I ⊓ outsidePartition A := by
  refine le_antisymm (le_inf (fun a b e => ElimCondition.valuationBoundIff.2 fun n hn => ElimCondition.iffElimCondition.1 e n (by simp [hn]))
    (ElimCondition.hnLeInProof Finset.sdiff_subset)) fun a b e => ElimCondition.iffElimCondition.2 fun n hn => ?_
  by_cases hI : n ∈ I
  exacts [ElimCondition.valuationBoundIff.1 e.1 n hI, ElimCondition.iffElimCondition.1 e.2 n fun hA => hn (Finset.mem_sdiff.2 ⟨hA, hI⟩)]
theorem valuationBoundIdentity_3 (I J : Finset MixedAlphabetIndex) : coordinatePartition (I ∪ J) = coordinatePartition I ⊓ coordinatePartition J :=
  Setoid.ext fun _ _ => ElimCondition.valuationBoundIff.trans (Finset.forall_mem_union.trans (and_congr ElimCondition.valuationBoundIff ElimCondition.valuationBoundIff).symm)
theorem unionIdentity_7 (I J : Finset MixedAlphabetIndex) : outsidePartition (I ∪ J) = outsidePartition I ⊔ outsidePartition J := by
  refine le_antisymm (fun a b e => ?_)
    (sup_le (ElimCondition.hnLeInProof Finset.subset_union_left) (ElimCondition.hnLeInProof Finset.subset_union_right))
  refine (outsidePartition I ⊔ outsidePartition J).trans' (y := fun n => if n ∈ I then b n else a n)
    (le_sup_left (a := outsidePartition I) (ElimCondition.iffElimCondition.2 fun n hn => (ite_eq_right hn).symm))
    (le_sup_right (b := outsidePartition J) (ElimCondition.iffElimCondition.2 fun n hn => ?_))
  split_ifs with h
  exacts [rfl, ElimCondition.iffElimCondition.1 e n (by simp [h, hn])]
theorem moveIdentity_14 {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (hg : Renaming g.1 I') (hd : Disjoint I I') :
    (outsidePartition I).move g.1 = outsidePartition I := by
  have split : outsidePartition I = coordinatePartition I' ⊓ outsidePartition (I ∪ I') := by
    rw [← valuationBoundIdentity_20, Finset.union_sdiff_cancel_right hd]
  rw [split, SamplePartition.moveIdentity_7, hg.valuationBoundIdentity.1, (hg.mono Finset.subset_union_right).valuationBoundIdentity.2]

theorem stepEqAct_2 (g : mixedRenamingGroup) (y : W.M.F) (t : ℝ) : (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem actMembership {g : mixedRenamingGroup} {J J' : Finset MixedAlphabetIndex} (h₁ : (coordinatePartition J).move g.1 = coordinatePartition J')
    (h₂ : (outsidePartition J).move g.1 = outsidePartition J') {U : W.M.Sub Unit} (hU : U ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F J) :
    (W.act.hom g).app Unit U ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F J' := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, on.move h₁ h₂, W.act_step_eq_step_move g x a hx⟩

theorem moveSubset {I J : Finset MixedAlphabetIndex} (h : I ⊆ J) : stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I ⊆ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F J :=
  fun _ ⟨x, a, hx, on, e⟩ => ⟨x, a, hx, on.elimConditionMonoFinite h, e⟩

theorem actEqU {g : mixedRenamingGroup} {I J : Finset MixedAlphabetIndex} (hg : Renaming g.1 I) (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  rw [W.act_step_eq_step_move g x a hx, on.moveEqX hg hd]

theorem StepIntegrableCondition_2.move {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (h₁ : (coordinatePartition I').move g.1 = coordinatePartition I)
    (h₂ : (outsidePartition I').move g.1 = outsidePartition I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : StepIntegrableCondition_2 W I' S) :
    StepIntegrableCondition_2 W I ((W.act.hom g).app ι S) := by
  refine FiniteMassSubmoduleSystem.appMembership_2 (W.rank_act g ι) (𝒰 := subInProof_66 W I') (fun U ⟨J, hd, hU⟩ => ?_) h
  obtain ⟨A, hg⟩ := g.2
  have keep := (hg.mono (Finset.subset_union_left (s₂ := J))).valuationBoundIdentity
  refine ⟨(A ∪ J) \ I, Finset.disjoint_sdiff, actMembership (J := (A ∪ J) \ I') ?_ ?_
    (moveSubset (Finset.subset_sdiff.2 ⟨Finset.subset_union_right, hd.symm⟩) hU)⟩
  · rw [valuationBoundIdentity_8, valuationBoundIdentity_8, SamplePartition.moveIdentity_12, keep.1, h₂]
  · rw [valuationBoundIdentity_20, valuationBoundIdentity_20, SamplePartition.moveIdentity_7, keep.2, h₁]

theorem StepIntegrableCondition.move {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (h₁ : (coordinatePartition I').move g.1 = coordinatePartition I)
    (h₂ : (outsidePartition I').move g.1 = outsidePartition I) {y : W.M.F} (h : StepIntegrableCondition W I' y) : StepIntegrableCondition W I (g • y) :=
  fun t => (h t).move h₁ h₂

theorem topBot_7 (𝒰 : Set (W.M.Sub Unit)) : TopBotSupIInfSubtypeData (W.M.genClosure 𝒰 Unit) :=
  ⟨FiniteMassSubmoduleSystem.sMembership_3 (.top _), FiniteMassSubmoduleSystem.sMembership_3 (.bot _), (FiniteMassSubmoduleSystem.submoduleSystemGt_4 𝒰).sup, (FiniteMassSubmoduleSystem.submoduleSystemGt_4 𝒰).inf,
    fun _ => FiniteMassSubmoduleSystem.sMembership_9⟩

theorem isClosedInProof_5 (I : Finset MixedAlphabetIndex) : SmulBoxSpanDisjointUnionRightData {y | StepIntegrableCondition W I y} ∧ IsClosed {y | StepIntegrableCondition W I y} :=
  have h := topBot_7 (subInProof_66 W I)
  ⟨⟨h.stepEqBot, fun c _ => h.stepBoundInProof c, fun _ hx _ hy => h.stepEqIcc hx hy⟩, h.isClosedImpl⟩
theorem StepIntegrableCondition.mono {I J : Finset MixedAlphabetIndex} {y : W.M.F} (h : StepIntegrableCondition W I y) (hJImpl : J ⊆ I) : StepIntegrableCondition W J y :=
  fun t => FiniteMassSubmoduleSystem.impMonoSubset (𝒰 := subInProof_66 W I) (fun _ hU => hU.imp fun _ hU => ⟨hU.1.mono_left hJImpl, hU.2⟩) (h t)
theorem StepIntegrableCondition.g {I I' : Finset MixedAlphabetIndex} {y : W.M.F} (h : StepIntegrableCondition W I y) {g : mixedRenamingGroup} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : StepIntegrableCondition W I (g • y) :=
  h.move (hg.moveEqX hd.symm le_rfl) (moveIdentity_14 hg hd)
theorem moveIdentity_3 {I : Finset MixedAlphabetIndex} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.genClosure (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) Unit) : RenamingDisjointCondition I y := fun g _ hg hd =>
  L2Filtration.ext (funext fun t =>
    FiniteMassSubmoduleSystem.appEqS_3 (W.rank_act g Unit) (fun _ hU => actEqU hg hd.symm hU) (h t))
theorem moveIdentity_4 {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) : RenamingDisjointCondition I (W.F x) := fun g _ hg hd => by
  rw [moveIdentity_2 g ⟨I, h⟩, h.moveEqX hg hd.symm]

theorem existsSubmoduleSystem {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : SubmoduleSystem.GeneratedBy W.stepSubspaces ι S) :
    ∃ I, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) ι S := by
  have mono : ∀ {ι : Type} [Fintype ι] {S : W.M.Sub ι} {I J : Finset MixedAlphabetIndex}, I ⊆ J →
      SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) ι S → SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F J) ι S :=
    fun hIJ => SubmoduleSystem.GeneratedBy.mono fun _ hU => .gen (moveSubset hIJ hU)
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).inf (mono Finset.subset_union_right b)⟩
  | sup _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).sup (mono Finset.subset_union_right b)⟩
  | map t _ a => exact a.imp fun _ a => a.map t
  | comap t _ a => exact a.imp fun _ a => a.comap t

variable [W.IsDense]
theorem submoduleSystemStrictBound {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, SubmoduleSystem.GeneratedBy W.stepSubspaces ι T ∧ RealValuedLattice.rankDistance S T < ε :=
  (GaussianGeometry.IsDense.dense (W := W) ι).ge (Set.mem_univ S) ε hε
theorem distLeRange_2 (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset MixedAlphabetIndex) (y' : W.M.F), dist y y' ≤ ε ∧
    (Set.range y'.step).Finite ∧ ∀ t, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) Unit (y'.step t) := by
  obtain ⟨z, hd, fin, uniformMordellCountSharpEqRoot⟩ := Metric.dense_iff.1 (L2Filtration.denseMembership (𝒟 := {S | SubmoduleSystem.GeneratedBy W.stepSubspaces Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) fun S _ => submoduleSystemStrictBound S) y ε hε
  have on : ∀ S ∈ fin.toFinset, ∃ I, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) Unit S := fun S hS => by
    obtain ⟨t, rfl⟩ := fin.mem_toFinset.1 hS
    exact existsSubmoduleSystem (uniformMordellCountSharpEqRoot t)
  choose! I hI using on
  refine ⟨fin.toFinset.biUnion I, z, (Metric.mem_ball'.1 hd).le, fin, fun t => ?_⟩
  have mem : z.step t ∈ fin.toFinset := fin.mem_toFinset.2 ⟨t, rfl⟩
  exact (hI _ mem).mono fun _ hU => .gen (moveSubset (Finset.subset_biUnion_of_mem I mem) hU)
theorem RenamingDisjointCondition.existsMvPolynomialAeval {I I' : Finset MixedAlphabetIndex} {y : W.M.F} (h : RenamingDisjointCondition I y) (hd : Disjoint I' I) :
    StepIntegrableCondition W I' y := by
  intro t ε hε
  obtain ⟨T, hT, isOpenMemTarget⟩ := submoduleSystemStrictBound (y.step t) hε
  obtain ⟨J, hJImpl⟩ := existsSubmoduleSystem hT
  obtain ⟨σ, size, xIdentity_14, indepFunGt, fix⟩ := nIdentity_4 I' (I ∪ J)
  obtain ⟨g, hg, -, move⟩ := renamingEqValuationBound σ (fun n => congrArg (· + 2) (size n)) _ fix
  let γ : mixedRenamingGroup := ⟨g, _, hg⟩
  have hy : γ • y = y := h γ _ hg (Finset.disjoint_union_right.2 ⟨hd.symm, indepFunGt.symm.mono_left (by grind)⟩)
  have hJ' : Disjoint I' (J.image σ) := Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    refine Finset.disjoint_left.1 indepFunGt (Finset.mem_image_of_mem σ hn) ?_
    rw [← Equiv.Perm.mul_apply, xIdentity_14, Equiv.Perm.one_apply]
    grind
  refine ⟨(W.act.hom γ).app Unit T, (W.act.hom γ).matrixNeNatAbs (fun U hU => .gen ?_) hJImpl, ?_⟩
  · exact ⟨_, hJ', actMembership (move J).1 (move J).2 hU⟩
  · rw [← hy, stepEqAct_2]
    exact (FiniteMassSubmoduleSystem.subApp (W.rank_act γ Unit) _ _).trans_lt isOpenMemTarget

end ArithmeticProofFramework.ResidueGeometry
