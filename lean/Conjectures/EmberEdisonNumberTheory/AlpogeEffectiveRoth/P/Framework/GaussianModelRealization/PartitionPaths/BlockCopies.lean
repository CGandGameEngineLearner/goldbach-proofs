module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.RenamingGroup
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.DisjointSdiffLeTopEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.IocMemNhdsLEFinite

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

theorem sizeGtQuotient (I : Finset N) (Y : SamplePartition N) :
    partitionEntropy I Y = ContinuousDifferentiableCondition.H fun a : (n : I) → Fin (CoordinateAlphabet.size (n : N)) => Quotient.mk Y (extendByZero I a) :=
  DisjointUnusedSectionVarsTheory.sizeGtQuotient I Y
theorem valueNonneg_43 (I : Finset N) (Y : SamplePartition N) : 0 ≤ partitionEntropy I Y :=
  (sizeGtQuotient I Y).symm ▸ ContinuousDifferentiableCondition.valueNonneg_20 _
theorem topEqZero_2 (I : Finset N) : partitionEntropy I (⊤ : SamplePartition N) = 0 :=
  DisjointUnusedSectionVarsTheory.topEqZero_2 I
theorem quotientSoundLe (I : Finset N) {Y Y' : SamplePartition N} (h : Y ≤ Y') : partitionEntropy I Y' ≤ partitionEntropy I Y :=
  DisjointUnusedSectionVarsTheory.quotientSoundLe I h
theorem yIdentity_13 {I : Finset N} {Y Y' : SamplePartition N} (hY : Y.IsSupportedOn I) (h : Y ≤ Y') (e : partitionEntropy I Y ≤ partitionEntropy I Y') :
    Y = Y' :=
  DisjointUnusedSectionVarsTheory.yIdentity_13 hY h e
theorem disjointSdiffLeTopEq {I I' : Finset N} (h : I ⊆ I') {Y : SamplePartition N} (hY : Y.IsSupportedOn I) : partitionEntropy I' Y = partitionEntropy I Y :=
  DisjointUnusedSectionVarsTheory.disjointSdiffLeTopEq h hY
theorem unionEqAdd_2 {I I' : Finset N} (h : Disjoint I I') {Y Y' : SamplePartition N} (hY : Y.IsSupportedOn I)
    (hY' : Y'.IsSupportedOn I') : partitionEntropy (I ∪ I') (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I' Y' :=
  DisjointUnusedSectionVarsTheory.unionEqAdd_2 h hY hY'

namespace PartitionPath
variable {I I' : Finset N} {x x' y : PartitionPath N}
theorem IsFiltrationOn.elimConditionMonoFinite (h : x.IsFiltrationOn I) (le : I ⊆ I') : x.IsFiltrationOn I' :=
  ElimCondition.monoFinite h le
theorem IsFiltrationOn.aevalIdentity_24 (h : x.IsFiltrationOn I) (h' : x.IsFiltrationOn I') : x.IsFiltrationOn (I ∩ I') :=
  DisjointUnusedSectionVarsTheory.monoFinite_3 h h'
theorem polynomialNeNum {κ : Type} [Finite κ] (x : κ → PartitionPath N) (h : ∀ i, (x i).IsFinitelySupportedFiltration) : ∃ I, ∀ i, (x i).IsFiltrationOn I := by
  have := Fintype.ofFinite κ
  choose A hA using h
  exact ⟨Finset.univ.biUnion A, fun i => (hA i).elimConditionMonoFinite (Finset.subset_biUnion_of_mem A (Finset.mem_univ i))⟩
theorem zeroLeOneMove {Y : SamplePartition N} (h : Y.IsSupportedOn I) : (F Y).IsFiltrationOn I :=
  DisjointUnusedSectionVarsTheory.diteEqLeftConstEq_2 Y I ▸ (DisjointUnusedSectionVarsTheory.valuationBoundGt_2 h 0 1 zero_le_one).moveInProof
theorem submoduleCondition_2 {Y : SamplePartition N} (h : Y.IsSupportedOn I) : (negativeStep Y I).IsFiltrationOn I :=
  DisjointUnusedSectionVarsTheory.valuationBoundIdentity_26 Y I ▸ (DisjointUnusedSectionVarsTheory.valuationBoundGt_2 h (-1) 0 neg_one_lt_zero.le).moveInProof
theorem aevalIff_6 : (zero : PartitionPath N).IsFiltrationOn I :=
  zeroLeOneMove le_top
theorem iteEqLeftEvalIff {Y : SamplePartition N} (h : Y.IsSupportedOn I) : (F Y).IsNonnegativeFiltration :=
  ⟨⟨I, zeroLeOneMove h⟩, fun _ ht => ite_eq_left ht⟩
theorem IsFiltrationOn.evalIff (h : x.IsFiltrationOn I) {ξ : ℝ} (hξ : 0 < ξ) : (x.dilate ξ).IsFiltrationOn I := by
  rw [← DisjointUnusedSectionVarsTheory.xIdentity_45 h, DisjointUnusedSectionVarsTheory.evalIffIdentity_13 hξ]
  exact ((DisjointUnusedSectionVarsTheory.ofApplyValuationBound h).comp (continuous_id.div_const ξ) (fun _ _ st => div_le_div_of_nonneg_right st hξ.le)
    fun t => ⟨t * ξ, mul_div_cancel_right₀ t hξ.ne'⟩).moveInProof
theorem IsFiltrationOn.add (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') : (x.add x').IsFiltrationOn (I ∪ I') :=
  DisjointUnusedSectionVarsTheory.unionIdentity_5 h h' hd ▸ ((DisjointUnusedSectionVarsTheory.ofApplyValuationBound h).degreeOfLeN (DisjointUnusedSectionVarsTheory.ofApplyValuationBound h')).moveInProof
theorem IsFiltrationOn.move (h : x.IsFiltrationOn I) {g : Equiv.Perm (SampleSpace N)} (h₁ : (coordinatePartition I).move g = coordinatePartition I')
    (h₂ : (outsidePartition I).move g = outsidePartition I') : (x.move g).IsFiltrationOn I' := by
  rw [← DisjointUnusedSectionVarsTheory.xIdentity_45 h, DisjointUnusedSectionVarsTheory.moveIdentity_18 h₂]
  exact ((DisjointUnusedSectionVarsTheory.ofApplyValuationBound h).move h₁).moveInProof
theorem IsFinitelySupportedFiltration.move (h : x.IsFinitelySupportedFiltration) {g : Equiv.Perm (SampleSpace N)} (hg : IsRenaming g) : (x.move g).IsFinitelySupportedFiltration :=
  ElimCondition.moveInProof_5 h hg (hg.imp fun _ => Renaming.fderivIdentity)
theorem IsFiltrationOn.moveEqX (h : x.IsFiltrationOn I') {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  rw [← DisjointUnusedSectionVarsTheory.xIdentity_45 h, DisjointUnusedSectionVarsTheory.moveIdentity_18 (DisjointUnusedSectionVarsTheory.moveIdentity_14 hg hd)]
  congr 1
  exact funext fun t => hg.moveEqX hd (DisjointUnusedSectionVarsTheory.subringInProof_69 x I' t)
theorem IsFiltrationOn.lift (h : x.IsFiltrationOn I) {ϱ : ℝ} (hLamBound_3 : 0 ≤ ϱ) : (x.lift ϱ I).IsFiltrationOn I :=
  ((DisjointUnusedSectionVarsTheory.ofApplyValuationBound h).comp (continuous_sub_right ϱ) (fun _ _ st => sub_le_sub_right st ϱ)
    fun t => ⟨t + ϱ, add_sub_cancel_right t ϱ⟩).moveInProof
theorem IsFiltrationOn.atTopLift (h : x.IsFiltrationOn I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).IsNonnegativeFiltration := by
  obtain ⟨t₀, ht₀⟩ := (DisjointUnusedSectionVarsTheory.ofApplyValuationBound h).low
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-t₀)] with ϱ h₀ h₁
  refine ⟨⟨I, h.lift h₀⟩, fun t ht => (ite_eq_left ht).trans (DisjointUnusedSectionVarsTheory.botIdentity_16 ?_)⟩
  exact ((DisjointUnusedSectionVarsTheory.ofApplyValuationBound h).mono (by linarith)).trans ht₀
theorem add_comm' (x x' : PartitionPath N) : x.add x' = x'.add x :=
  funext fun t => by rw [add, add, sup_comm, inf_comm]
theorem aevalIffEqX (x : PartitionPath N) : x.add zero = x := by
  funext t
  simp only [add, ElimCondition.aevalIffEqBot]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]
theorem evalIffEqX (x : PartitionPath N) : x.dilate 1 = x :=
  funext fun t => congrArg x (div_one t)
theorem evalIffIdentity (ξ finiteIndexInProof : ℝ) (x : PartitionPath N) : (x.dilate finiteIndexInProof).dilate ξ = x.dilate (ξ * finiteIndexInProof) :=
  funext fun t => congrArg x (div_div t ξ finiteIndexInProof)
theorem aevalIffIdentity_6 {ξ : ℝ} (hξ : 0 < ξ) : (zero : PartitionPath N).dilate ξ = zero := by
  funext t
  simp only [dilate, ElimCondition.aevalIffEqBot, DisjointUnusedSectionVarsTheory.iffDivLeIffZeroMul hξ]
theorem addEqMul_14 {ξ : ℝ} (hξ : 0 < ξ) (x x' : PartitionPath N) : (x.add x').dilate ξ = (x.dilate ξ).add (x'.dilate ξ) := by
  funext t
  simp only [dilate, add, DisjointUnusedSectionVarsTheory.iffDivLeIffZeroMul hξ]
theorem evalIffEqMove (g : Equiv.Perm (SampleSpace N)) (ξ : ℝ) (x : PartitionPath N) :
    (x.dilate ξ).move g = (x.move g).dilate ξ := rfl
theorem move_add (g : Equiv.Perm (SampleSpace N)) (x x' : PartitionPath N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t
  simp only [move, add]
  split_ifs
  exacts [SamplePartition.moveIdentity_12 g _ _, SamplePartition.moveIdentity_7 g _ _]
theorem aevalIffIdentity_2 (g : Equiv.Perm (SampleSpace N)) : (zero : PartitionPath N).move g = zero := by
  funext t
  simp only [move, ElimCondition.aevalIffEqBot]
  split_ifs
  exacts [DisjointUnusedSectionVarsTheory.elimInrEqBot g, DisjointUnusedSectionVarsTheory.elimInrEqTop g]
theorem moveIdentity_6 (g : Equiv.Perm (SampleSpace N)) (Y : SamplePartition N) : (F Y).move g = F (Y.move g) := by
  funext t
  simp only [move, F]
  split_ifs
  exacts [DisjointUnusedSectionVarsTheory.elimInrEqBot g, rfl, DisjointUnusedSectionVarsTheory.elimInrEqTop g]
theorem IsFiltrationOn.valuationEqZero (h : x.IsFiltrationOn I) : x.lift 0 I = x := by
  simp only [DisjointUnusedSectionVarsTheory.polynomialIdentity_16, sub_zero]
  exact DisjointUnusedSectionVarsTheory.xIdentity_45 h
theorem IsFiltrationOn.liftIdentity_10 (h : x.IsFiltrationOn I) (ϱ realInProof_38 : ℝ) : (x.lift ϱ I).lift realInProof_38 I = x.lift (ϱ + realInProof_38) I := by
  rw [DisjointUnusedSectionVarsTheory.polynomialIdentity_16 realInProof_38, DisjointUnusedSectionVarsTheory.polynomialIdentity_16 ϱ, DisjointUnusedSectionVarsTheory.polynomialIdentity_16, DisjointUnusedSectionVarsTheory.yIdentity_23 fun _ => DisjointUnusedSectionVarsTheory.subringInProof_69 x I _]
  simp only [sub_sub, add_comm realInProof_38 ϱ]
theorem submoduleConditionEqAevalIff : (negativeStep ⊤ I).lift 1 I = (zero : PartitionPath N) := by
  rw [zero, DisjointUnusedSectionVarsTheory.diteEqLeftConstEq_2 ⊤ I, DisjointUnusedSectionVarsTheory.valuationBoundIdentity_26, DisjointUnusedSectionVarsTheory.polynomialIdentity_16,
    DisjointUnusedSectionVarsTheory.yIdentity_23 (DisjointUnusedSectionVarsTheory.valuationBoundGt_2 le_top (-1) 0 neg_one_lt_zero.le).on]
  simp only [ite_self, sub_le_iff_le_add, neg_add_cancel]
theorem liftIdentity_9 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') {ϱ : ℝ} (hLamBound_3 : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [DisjointUnusedSectionVarsTheory.unionIdentity_5 h h' hd, DisjointUnusedSectionVarsTheory.polynomialIdentity_16, DisjointUnusedSectionVarsTheory.polynomialIdentity_16, DisjointUnusedSectionVarsTheory.polynomialIdentity_16,
    DisjointUnusedSectionVarsTheory.yIdentity_23 ((DisjointUnusedSectionVarsTheory.ofApplyValuationBound h).degreeOfLeN (DisjointUnusedSectionVarsTheory.ofApplyValuationBound h')).on,
    DisjointUnusedSectionVarsTheory.unionIdentity_9 (fun _ => DisjointUnusedSectionVarsTheory.subringInProof_69 x I _) (fun _ => DisjointUnusedSectionVarsTheory.subringInProof_69 x' I' _) hd]
theorem liftEqEvalIff {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : PartitionPath N) :
    (x.lift ϱ I).dilate ξ = (x.dilate ξ).lift (ξ * ϱ) I := by
  rw [DisjointUnusedSectionVarsTheory.polynomialIdentity_16, DisjointUnusedSectionVarsTheory.polynomialIdentity_16, DisjointUnusedSectionVarsTheory.evalIffIdentity_13 hξ]
  simp only [restrict, dilate, sub_div, mul_div_cancel_left₀ ϱ hξ.ne']
theorem liftEqMove {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (ϱ : ℝ) (x : PartitionPath N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  rw [DisjointUnusedSectionVarsTheory.polynomialIdentity_16, DisjointUnusedSectionVarsTheory.polynomialIdentity_16, DisjointUnusedSectionVarsTheory.moveIdentity_18 hg.valuationBoundIdentity.2]
  simp only [restrict, move, SamplePartition.moveIdentity_12, hg.valuationBoundIdentity.1]

def mprInProof {J : Type} (s : Finset J) (x : J → PartitionPath N) : PartitionPath N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem emptyEqAevalIff {J : Type} (x : J → PartitionPath N) : mprInProof ∅ x = zero :=
  funext fun t => by rw [mprInProof, ElimCondition.aevalIffEqBot, Finset.sup_empty, Finset.inf_empty]
theorem insertIdentity {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → PartitionPath N) :
    mprInProof (insert j s) x = (x j).add (mprInProof s x) := by
  funext t
  simp only [mprInProof, add, Finset.sup_insert, Finset.inf_insert]
  split_ifs <;> rfl
private theorem disjointBiUnion_3 {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hi =>
    hd (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi) fun e => hj (e ▸ hi)
theorem biUnionInProof {J : Type} (s : Finset J) (x : J → PartitionPath N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).IsFiltrationOn (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (mprInProof s x).IsFiltrationOn (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact emptyEqAevalIff x ▸ aevalIff_6
  | insert j s hj ih =>
    rw [insertIdentity, Finset.biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (hd.subset (Finset.subset_insert j s)))
      (disjointBiUnion_3 hj hd)
private theorem supCongrInfCongrEq {J : Type} {s : Finset J} {x y : J → PartitionPath N} (h : ∀ j ∈ s, x j = y j) :
    mprInProof s x = mprInProof s y := by
  funext t
  rw [mprInProof, mprInProof, Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem iccLePow {J : Type} (s : Finset J) : mprInProof s (fun _ => (zero : PartitionPath N)) = zero := by
  funext t
  simp only [mprInProof, ElimCondition.aevalIffEqBot]
  split_ifs
  exacts [Finset.sup_bot s, Finset.inf_top s]
private theorem infinitePlaceIdentity_3 {J : Type} (s : Finset J) (x : J → PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) :
    mprInProof s (fun j => (x j).dilate ξ) = (mprInProof s x).dilate ξ := by
  funext t
  simp only [mprInProof, dilate, DisjointUnusedSectionVarsTheory.iffDivLeIffZeroMul hξ]
private theorem spanIdentity_57 {J : Type} (s : Finset J) (x y : J → PartitionPath N) :
    mprInProof s (fun j => (x j).add (y j)) = (mprInProof s x).add (mprInProof s y) := by
  funext t
  simp only [mprInProof, add]
  split_ifs
  exacts [Finset.sup_sup, Finset.inf_inf]
private theorem evalIffIdentity_19 (ξ finiteIndexInProof : ℝ) (x : PartitionPath N) : (x.dilate finiteIndexInProof).dilate ξ = (x.dilate ξ).dilate finiteIndexInProof := by
  rw [evalIffIdentity, evalIffIdentity, mul_comm]
private theorem moveIdentity_26 {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (SampleSpace N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → PartitionPath N, (∀ j ∈ s, (x j).IsFiltrationOn (A j)) →
      mprInProof s (fun j => (x j).move (g j)) = (mprInProof s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.ackMembership _, fun x _ => by rw [emptyEqAevalIff, emptyEqAevalIff, tagIdentity_3]⟩
  | insert j s hj ih =>
    have hds := hd.subset (Finset.subset_insert j s)
    have hdj := disjointBiUnion_3 hj hd
    have hgjImpl := hg j (Finset.mem_insert_self j s)
    obtain ⟨g', hg', hx⟩ := ih hds fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g', (hgjImpl.mono Finset.subset_union_left).mul (hg'.mono Finset.subset_union_right), fun x h => ?_⟩
    have hs : ∀ i ∈ s, (x i).IsFiltrationOn (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hrestImpl := (biUnionInProof s x A hs hds).move hg'.valuationBoundIdentity.1 hg'.valuationBoundIdentity.2
    rw [insertIdentity, insertIdentity, hx x hs, move_mul, move_add, move_add,
      (h j (Finset.mem_insert_self j s)).moveEqX hg' hdj.symm, hrestImpl.moveEqX hgjImpl hdj]

end PartitionPath

structure PlusAevalIffScaleMoveAddData (Q : PartitionPath N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.IsFinitelySupportedFiltration
  zero : Q PartitionPath.zero
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.dilate ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.IsFiltrationOn I → x'.IsFiltrationOn I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → IsRenaming g → Q (x.move g)
theorem leTopImpMap : PlusAevalIffScaleMoveAddData (PartitionPath.IsNonnegativeFiltration : PartitionPath N → Prop) := by
  refine ⟨And.left, PartitionPath.iteEqLeftEvalIff (I := ∅) le_top, fun h hξ => ⟨h.1.imp fun _ h => h.evalIff hξ, fun t ht => ?_⟩,
    fun hx hx' h h' hd => ⟨⟨_, h.add h' hd⟩, fun t ht => ?_⟩, fun h hg => ⟨h.1.move hg, fun t ht => ?_⟩⟩
  · exact h.2 _ ((DisjointUnusedSectionVarsTheory.iffDivLeIffZeroMul hξ).2 ht)
  · rw [PartitionPath.add, ite_eq_left ht, hx.2 t ht, hx'.2 t ht, sup_idem]
  · rw [PartitionPath.move, h.2 t ht, DisjointUnusedSectionVarsTheory.elimInrEqBot]
theorem aevalIffImpMap : PlusAevalIffScaleMoveAddData (PartitionPath.IsFinitelySupportedFiltration : PartitionPath N → Prop) :=
  ⟨id, ⟨∅, PartitionPath.aevalIff_6⟩, fun h hξ => h.imp fun _ h => h.evalIff hξ, fun _ _ h h' hd => ⟨_, h.add h' hd⟩,
    fun h hg => h.move hg⟩

namespace PartitionPath
variable {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}
def listSum (l : List (PartitionPath MixedAlphabetIndex)) : PartitionPath MixedAlphabetIndex := l.foldr PartitionPath.add PartitionPath.zero
theorem ofFnEqUniv {n : ℕ} (x : Fin n → PartitionPath MixedAlphabetIndex) : listSum (List.ofFn x) = mprInProof Finset.univ x := by
  induction n with
  | zero => exact (emptyEqAevalIff x).symm
  | succ n ih =>
    rw [List.ofFn_succ, listSum, List.foldr_cons, ← listSum, ih, Fin.univ_succ]
    funext t
    simp only [mprInProof, add, Finset.sup_cons, Finset.inf_cons, Finset.sup_map, Finset.inf_map]
    split_ifs <;> rfl
theorem IsFiltrationOn.mvPolynomialIffAeval_2 (h : x.IsFiltrationOn I) (c : ℕ) : (x.mvPolynomialIffAeval_2 c).IsFiltrationOn (I.image (MixedAlphabetIndex.supIdentity c)) := by
  obtain ⟨g, h₁, h₂, hg⟩ := moveIdentity_5 c I
  exact hg x h ▸ h.move h₁ h₂
theorem aevalIffIdentity_8 (c : ℕ) : (zero : PartitionPath MixedAlphabetIndex).mvPolynomialIffAeval_2 c = zero := by
  obtain ⟨g, -, -, hg⟩ := moveIdentity_5 c ∅
  rw [hg _ aevalIff_6, aevalIffIdentity_2]
theorem evalIffIdentity_20 (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : PartitionPath MixedAlphabetIndex) : (x.dilate ξ).mvPolynomialIffAeval_2 c = (x.mvPolynomialIffAeval_2 c).dilate ξ := by
  funext t
  simp only [mvPolynomialIffAeval_2, dilate, DisjointUnusedSectionVarsTheory.iffDivLeIffZeroMul hξ]
theorem subsetUnionLeftSubsetUnionRightEq (c : ℕ) {I' : Finset MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    (x.add x').mvPolynomialIffAeval_2 c = (x.mvPolynomialIffAeval_2 c).add (x'.mvPolynomialIffAeval_2 c) := by
  obtain ⟨g, -, -, hg⟩ := moveIdentity_5 c (I ∪ I')
  rw [hg _ (h.add h' hd), hg _ (h.elimConditionMonoFinite Finset.subset_union_left),
    hg _ (h'.elimConditionMonoFinite Finset.subset_union_right), move_add]
end PartitionPath

structure BlockCopies (m : ℕ) where
  I : Fin m → Finset MixedAlphabetIndex
  pairwise_disjoint_blocks : Pairwise fun j j' => Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → renamingGroup MixedAlphabetIndex
  I' : ∀ j, Fin (q j) → Finset MixedAlphabetIndex
  move_coordinatePartition : ∀ j k, SamplePartition.move (g j k).1 (coordinatePartition (I j)) = coordinatePartition (I' j k)
  move_outsidePartition : ∀ j k, SamplePartition.move (g j k).1 (outsidePartition (I j)) = outsidePartition (I' j k)
  pairwise_disjoint_copies : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)

def BlockCopies.pow {m : ℕ} (c : BlockCopies m) (x : Fin m → PartitionPath MixedAlphabetIndex) : PartitionPath MixedAlphabetIndex :=
  PartitionPath.listSum (List.ofFn fun j =>
    (PartitionPath.listSum (List.ofFn fun k => (x j).move (c.g j k).1)).dilate (1 / √(c.q j)))

namespace BlockCopies
variable {m : ℕ} (c : BlockCopies m) {x : Fin m → PartitionPath MixedAlphabetIndex}
private theorem logPos_5 (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem ofFnInProof (h : ∀ j, (x j).IsFiltrationOn (c.I j)) : (c.pow x).IsFinitelySupportedFiltration ∧ (PartitionPath.listSum (List.ofFn x)).IsFinitelySupportedFiltration := by
  simp only [pow, PartitionPath.ofFnEqUniv]
  refine ⟨⟨_, PartitionPath.biUnionInProof _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) fun j _ j' _ ne => ?_⟩,
    ⟨_, PartitionPath.biUnionInProof _ _ c.I (fun j _ => h j) fun _ _ _ _ ne => c.pairwise_disjoint_blocks ne⟩⟩
  · refine (PartitionPath.biUnionInProof _ _ _ (fun k _ => (h j).move (c.move_coordinatePartition j k) (c.move_outsidePartition j k)) fun k _ k' _ ne => ?_).evalIff
      (c.logPos_5 j)
    exact c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  · refine (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ => ?_
    exact c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
theorem evalIffIdentity_9 {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → PartitionPath MixedAlphabetIndex) :
    c.pow (fun j => (x j).dilate ξ) = (c.pow x).dilate ξ ∧
      PartitionPath.listSum (List.ofFn fun j => (x j).dilate ξ) = (PartitionPath.listSum (List.ofFn x)).dilate ξ := by
  simp only [pow, PartitionPath.ofFnEqUniv, PartitionPath.evalIffEqMove, PartitionPath.infinitePlaceIdentity_3 _ _ hξ, PartitionPath.evalIffIdentity_19 _ ξ, and_self]
theorem aevalIffIdentity_4 : c.pow (fun _ => PartitionPath.zero) = PartitionPath.zero ∧
    PartitionPath.listSum (List.ofFn fun _ : Fin m => PartitionPath.zero) = PartitionPath.zero := by
  simp only [pow, PartitionPath.ofFnEqUniv, PartitionPath.aevalIffIdentity_2, PartitionPath.iccLePow, PartitionPath.aevalIffIdentity_6 (c.logPos_5 _),
    and_self]
end BlockCopies

structure PosMoveAddData where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace PosMoveAddData
variable (W : PosMoveAddData) {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}
def matrixInProof_44 (x : PartitionPath MixedAlphabetIndex) : PartitionPath MixedAlphabetIndex := PartitionPath.mprInProof W.s fun c => (x.mvPolynomialIffAeval_2 c).dilate (W.w c)
def cardLeMul (I : Finset MixedAlphabetIndex) : Finset MixedAlphabetIndex := W.s.biUnion fun c => I.image (MixedAlphabetIndex.supIdentity c)
private theorem pairwiseDisjointGtImage (I : Finset MixedAlphabetIndex) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (MixedAlphabetIndex.supIdentity c) := fun c _ c' _ ne => by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
  exact ne (MixedAlphabetIndex.supIdentityIff e).1.symm
theorem matrixBiUnion (h : x.IsFiltrationOn I) : (W.matrixInProof_44 x).IsFiltrationOn (W.cardLeMul I) :=
  PartitionPath.biUnionInProof _ _ _ (fun c hc => (h.mvPolynomialIffAeval_2 c).evalIff (W.pos c hc)) (W.pairwiseDisjointGtImage I)
theorem disjointInProof_4 (h : Disjoint I I') : Disjoint (W.cardLeMul I) (W.cardLeMul I') := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  simp only [cardLeMul, Finset.mem_biUnion, Finset.mem_image] at hn hn'
  obtain ⟨c, -, a, ha, rfl⟩ := hn
  obtain ⟨c', -, b, hb, e⟩ := hn'
  exact Finset.disjoint_left.1 h ha ((MixedAlphabetIndex.supIdentityIff e).2 ▸ hb)
theorem matrixEqZero_19 : W.matrixInProof_44 PartitionPath.zero = PartitionPath.zero :=
  (PartitionPath.supCongrInfCongrEq fun c hc => by rw [PartitionPath.aevalIffIdentity_8, PartitionPath.aevalIffIdentity_6 (W.pos c hc)]).trans
    (PartitionPath.iccLePow W.s)
theorem matrixIdentity_210 {ξ : ℝ} (hξ : 0 < ξ) (x : PartitionPath MixedAlphabetIndex) : W.matrixInProof_44 (x.dilate ξ) = (W.matrixInProof_44 x).dilate ξ :=
  (PartitionPath.supCongrInfCongrEq fun c _ => by rw [PartitionPath.evalIffIdentity_20 c hξ, PartitionPath.evalIffIdentity_19]).trans (PartitionPath.infinitePlaceIdentity_3 W.s _ hξ)
theorem matrixIdentity_224 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    W.matrixInProof_44 (x.add x') = (W.matrixInProof_44 x).add (W.matrixInProof_44 x') :=
  (PartitionPath.supCongrInfCongrEq fun c hc => by rw [PartitionPath.subsetUnionLeftSubsetUnionRightEq c h h' hd, PartitionPath.addEqMul_14 (W.pos c hc)]).trans
    (PartitionPath.spanIdentity_57 W.s _ _)
theorem zModIdentity_3 {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : Renaming g I) :
    ∃ g', IsRenaming g' ∧ ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn I → W.matrixInProof_44 (x.move g) = (W.matrixInProof_44 x).move g' := by
  choose r h₁ h₂ hr using fun c => moveIdentity_5 c I
  obtain ⟨g', hg', hsum⟩ := PartitionPath.moveIdentity_26 W.s _ (W.pairwiseDisjointGtImage I)
    (fun c => (r c).1 * g * (r c).1⁻¹) fun c _ => DisjointUnusedSectionVarsTheory.renamingI hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  rw [matrixInProof_44, matrixInProof_44, ← hsum _ fun c hc => (hx.mvPolynomialIffAeval_2 c).evalIff (W.pos c hc)]
  refine PartitionPath.supCongrInfCongrEq fun c _ => ?_
  rw [PartitionPath.evalIffEqMove, hr c _ (hx.move hg.valuationBoundIdentity.1 hg.valuationBoundIdentity.2), hr c x hx, ← PartitionPath.move_mul,
    ← PartitionPath.move_mul, inv_mul_cancel_right]
end PosMoveAddData

end ArithmeticProofFramework
