module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.BlockCopies
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ConeAckMembershipNe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

namespace PartitionPath
open RenamingLeBotIffTheory
variable {I I' : Finset N} {x x' y : PartitionPath N}
theorem OnCommonChain.symm (h : OnCommonChain I x x') : OnCommonChain I x' x := moreInProof h
theorem IsFiltrationOn.evalIff_13 (h : x.IsFiltrationOn I) {ξ finiteIndexInProof : ℝ} (hξ : 0 < ξ) (hAevalIffEval : 0 < finiteIndexInProof) :
    OnCommonChain I (x.dilate ξ) (x.dilate finiteIndexInProof) :=
  ⟨h.evalIff hξ, h.evalIff hAevalIffEval, fun _ _ => (leTotalImp h).2.2 _ _⟩
theorem IsFiltrationOn.aevalIff_18 (h : x.IsFiltrationOn I) : OnCommonChain I x zero :=
  ⟨h, aevalIff_6, fun s t => aevalIffEqValuationBound (I := I) t ▸ yLeValuationBound (subringInProof_69 x I s) _⟩
theorem OnCommonChain.lift' (h : OnCommonChain I x x') {ϱ realInProof_38 : ℝ} (hLamBound_3 : 0 ≤ ϱ) (hValueNonneg_57 : 0 ≤ realInProof_38) :
    OnCommonChain I (x.lift ϱ I) (x'.lift realInProof_38 I) :=
  ⟨h.1.lift hLamBound_3, h.2.1.lift hValueNonneg_57, fun s t => by rw [liftEqSub, liftEqSub]; exact h.2.2 _ _⟩
theorem IsFiltrationOn.liftValuationBound (h : x.IsFiltrationOn I) {ϱ realInProof_38 : ℝ} (hLamBound_3 : 0 ≤ ϱ) (hValueNonneg_57 : 0 ≤ realInProof_38) :
    OnCommonChain I (x.lift ϱ I) (x.lift realInProof_38 I) ∧ OnCommonChain I (x.lift ϱ I) (F (coordinatePartition I)) ∧
      OnCommonChain I x (negativeStep ⊤ I) :=
  ⟨(leTotalImp h).lift' hLamBound_3 hValueNonneg_57,
    ⟨h.lift hLamBound_3, zeroLeOneMove le_rfl, fun s t => valuationBoundIdentity_24 (I := I) t ▸ yLeValuationBound (subringInProof_69 _ I s) _⟩,
    ⟨h, submoduleCondition_2 le_top, fun s t => submoduleConditionEqValuationBound (I := I) t ▸ yLeValuationBound (subringInProof_69 x I s) _⟩⟩
theorem OnCommonChain.lift (h : OnCommonChain I x x') {ϱ : ℝ} (hLamBound_3 : 0 ≤ ϱ) :
    OnCommonChain I (x.lift ϱ I) (x'.lift ϱ I) ∧ entropyProfileDist I (x.lift ϱ I) (x'.lift ϱ I) = entropyProfileDist I x x' := by
  refine ⟨h.lift' hLamBound_3 hLamBound_3, congrArg Real.sqrt (RenamingLeBotIffTheory.valuationBoundIdentity_17 fun r hr => ?_)⟩
  rw [liftEqAdd h.1 ϱ hr, liftEqAdd h.2.1 ϱ hr, add_sub_add_left_eq_sub]
theorem valuationBoundIdentity_40 (x x' : PartitionPath N) {ξ finiteIndexInProof : ℝ} (hξ : 0 < ξ) (hAevalIffEval : 0 < finiteIndexInProof) :
    entropyProfilePairing I (x.dilate ξ) (x'.dilate finiteIndexInProof) = ξ * finiteIndexInProof * entropyProfilePairing I x x' := by
  simp only [entropyProfilePairing, evalIffEqMul_4 _ hξ, evalIffEqMul_4 _ hAevalIffEval, mul_mul_mul_comm ξ _ finiteIndexInProof,
    intervalIntegral.integral_const_mul]
theorem OnCommonChain.evalIff (h : OnCommonChain I x x') {ξ finiteIndexInProof : ℝ} (hξ : 0 < ξ) (hAevalIffEval : 0 < finiteIndexInProof) :
    OnCommonChain I (x.dilate ξ) (x'.dilate finiteIndexInProof) ∧ entropyProfilePairing I (x.dilate ξ) (x'.dilate finiteIndexInProof) = ξ * finiteIndexInProof * entropyProfilePairing I x x' :=
  ⟨⟨h.1.evalIff hξ, h.2.1.evalIff hAevalIffEval, fun _ _ => h.2.2 _ _⟩, valuationBoundIdentity_40 x x' hξ hAevalIffEval⟩
theorem valuationBoundIdentity_5 {Y Y' : SamplePartition N} (h : Y.IsSupportedOn I) (le : Y ≤ Y') :
    OnCommonChain I (F Y) (F Y') ∧ entropyProfilePairing I (F Y) (F Y') = partitionEntropy I Y' := by
  have h' : Y'.IsSupportedOn I := h.trans le
  refine ⟨⟨zeroLeOneMove h, zeroLeOneMove h', fun s t => ?_⟩, subringIocEq h le⟩
  rw [valuationBoundIdentity_11 h, valuationBoundIdentity_11 h']
  split_ifs
  exacts [.inl le_rfl, .inl h', .inl le_top, .inr h, .inl le, .inl le_top, .inr le_top, .inr le_top, .inl le_rfl]
theorem valuationBoundIdentity_38 (h : OnCommonChain I x x') (h' : OnCommonChain I' x x') : entropyProfilePairing I x x' = entropyProfilePairing I' x x' :=
  (unionSdiffOfSubsetUnionIdentityEq (h.1.aevalIdentity_24 h'.1) (h.2.1.aevalIdentity_24 h'.2.1) Finset.inter_subset_left h).trans
    (unionSdiffOfSubsetUnionIdentityEq (h.1.aevalIdentity_24 h'.1) (h.2.1.aevalIdentity_24 h'.2.1) Finset.inter_subset_right h').symm
theorem valuationBoundIdentity_4 (I : Finset N) (x x' : PartitionPath N) : entropyProfilePairing I x x' = entropyProfilePairing I x' x := by
  simp only [entropyProfilePairing, mul_comm]
theorem valuationBoundIdentity_2 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) :
    entropyProfileDist I x x' ^ 2 = entropyProfilePairing I x x + entropyProfilePairing I x' x' - 2 * entropyProfilePairing I x x' := by
  have := (valuationBound_32 h).sSupIdentity (valuationBound_32 h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [entropyProfileDist, Real.sq_sqrt (intervalIntegral.integral_nonneg (valueNonneg_43 _ _) fun _ _ => sq_nonneg _)]
  exact this
theorem valuationBoundBound_3 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) :
    entropyProfilePairing I x x' ^ 2 ≤ entropyProfilePairing I x x * entropyProfilePairing I x' x' := (valuationBound_32 h).sSupBound_8 (valuationBound_32 h')
set_option linter.unusedVariables false in
theorem valuationBoundIdentity_12 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) {ϱ : ℝ} (hLamBound_3 : 0 ≤ ϱ) :
    entropyProfilePairing I (x.lift ϱ I) x' = ϱ * entropyProfilePairing I (F (coordinatePartition I)) x' + entropyProfilePairing I x x' := by
  have top := ((valuationBound_32 (zeroLeOneMove (I := I) le_rfl)).intervalIntegrableGtSSup (valuationBound_32 h')).const_mul ϱ
  have pair := (valuationBound_32 h).intervalIntegrableGtSSup (valuationBound_32 h')
  simp only [← sSupIdentity_7] at top pair
  rw [entropyProfilePairing, entropyProfilePairing, entropyProfilePairing, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add top pair]
  refine RenamingLeBotIffTheory.valuationBoundIdentity_17 fun r hr => ?_
  rw [liftEqAdd h ϱ hr, aIdentity_64 valuationBoundIdentity_24 hr, one_mul, add_mul]
set_option linter.unusedVariables false in
theorem valuationBoundIdentity_18 (h : x.IsFiltrationOn I) : entropyProfilePairing I (negativeStep ⊤ I) x = -entropyProfilePairing I (F (coordinatePartition I)) x := by
  rw [entropyProfilePairing, entropyProfilePairing, ← intervalIntegral.integral_neg]
  refine RenamingLeBotIffTheory.valuationBoundIdentity_17 fun r hr => ?_
  rw [aIdentity_64 submoduleConditionEqValuationBound hr, aIdentity_64 valuationBoundIdentity_24 hr, neg_mul]

open Classical in
def norm (x : PartitionPath N) : ℝ := if h : x.IsFinitelySupportedFiltration then √(entropyProfilePairing h.choose x x) else 0
theorem normNonneg (x : PartitionPath N) : 0 ≤ x.norm := by
  rw [norm]
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]
theorem IsFiltrationOn.normEqValuationBound (h : x.IsFiltrationOn I) : x.norm ^ 2 = entropyProfilePairing I x x := by
  have plus : x.IsFinitelySupportedFiltration := ⟨I, h⟩
  rw [norm, dite_eq_left plus, valuationBoundIdentity_38 (leTotalImp plus.choose_spec) (leTotalImp h), Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg (valueNonneg_43 _ _) fun _ _ => mul_self_nonneg _
theorem aevalIffEqZero : (zero : PartitionPath N).norm = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 ((aevalIff_6 (I := ∅)).normEqValuationBound.trans (aevalIffEqZero_2 _))
theorem IsFinitelySupportedFiltration.normIff_4 (h : x.IsFinitelySupportedFiltration) : x.norm = 0 ↔ x = zero := by
  obtain ⟨I, h⟩ := h
  exact ⟨fun h₀ => xEqAevalIff h (by rw [← h.normEqValuationBound, h₀, zero_pow two_ne_zero]),
    fun h₀ => h₀ ▸ aevalIffEqZero⟩
theorem IsFinitelySupportedFiltration.evalIffEqNorm (h : x.IsFinitelySupportedFiltration) {ξ : ℝ} (hξ : 0 < ξ) : (x.dilate ξ).norm = ξ * x.norm := by
  obtain ⟨I, h⟩ := h
  rw [← pow_left_inj₀ (normNonneg _) (mul_nonneg hξ.le (normNonneg _)) two_ne_zero, (h.evalIff hξ).normEqValuationBound,
    valuationBoundIdentity_40 x x hξ hξ, mul_pow, h.normEqValuationBound, sq]
theorem IsFinitelySupportedFiltration.moveEqNorm (h : x.IsFinitelySupportedFiltration) {g : Equiv.Perm (SampleSpace N)} (hg : IsRenaming g) : (x.move g).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  obtain ⟨J, hg⟩ := hg
  have on : x.IsFiltrationOn (I ∪ J) := h.elimConditionMonoFinite Finset.subset_union_left
  have supportEqAlgebraMap : Renaming g (I ∪ J) := hg.mono Finset.subset_union_right
  rw [← pow_left_inj₀ (normNonneg _) (normNonneg _) two_ne_zero, on.normEqValuationBound,
    (on.move supportEqAlgebraMap.valuationBoundIdentity.1 supportEqAlgebraMap.valuationBoundIdentity.2).normEqValuationBound, entropyProfilePairing, entropyProfilePairing, moveIdentity_20 supportEqAlgebraMap]
theorem normIdentity_10 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).normEqValuationBound, h.normEqValuationBound, h'.normEqValuationBound, unionEqAdd_3 h h' hd]
theorem IsFiltrationOn.valuationBoundEqNorm_2 (h : x.IsFiltrationOn I) {ξ finiteIndexInProof : ℝ} (hξ : 0 < ξ) (hAevalIffEval : 0 < finiteIndexInProof) :
    entropyProfileDist I (x.dilate ξ) (x.dilate finiteIndexInProof) = |ξ - finiteIndexInProof| * x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ entropyProfileDist I _ _ from Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (normNonneg _))
    two_ne_zero, valuationBoundIdentity_2 (h.evalIff hξ) (h.evalIff hAevalIffEval), valuationBoundIdentity_40 x x hξ hξ, valuationBoundIdentity_40 x x hAevalIffEval hAevalIffEval,
    valuationBoundIdentity_40 x x hξ hAevalIffEval, mul_pow, sq_abs, h.normEqValuationBound]
  ring
theorem IsFiltrationOn.valuationBoundEqNorm (h : x.IsFiltrationOn I) : entropyProfileDist I x zero = x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ entropyProfileDist I _ _ from Real.sqrt_nonneg _) (normNonneg _) two_ne_zero,
    valuationBoundIdentity_2 h aevalIff_6, aevalIffEqZero_2, aevalIffEqZero_2, h.normEqValuationBound]
  ring

theorem normIdentity_21 {J : Type} (s : Finset J) (x : J → PartitionPath N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).IsFiltrationOn (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (mprInProof s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [emptyEqAevalIff, aevalIffEqZero, Finset.sum_empty, zero_pow two_ne_zero]
  | insert j s hj ih =>
    have sub : (s : Set J) ⊆ (insert j s : Finset J) := Finset.coe_subset.2 (Finset.subset_insert j s)
    have on : ∀ k ∈ s, (x k).IsFiltrationOn (A k) := fun k hk => h k (sub hk)
    have disjointSpan : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun k hk =>
      hd (Finset.mem_insert_self j s) (sub hk) fun e => hj (e ▸ hk)
    rw [insertIdentity, normIdentity_10 (h j (Finset.mem_insert_self j s)) (biUnionInProof s x A on (hd.subset sub)) disjointSpan,
      ih on (hd.subset sub), Finset.sum_insert hj]
end PartitionPath

open PartitionPath in
theorem BlockCopies.normEqOfFn {m : ℕ} (c : BlockCopies m) {x : Fin m → PartitionPath MixedAlphabetIndex}
    (h : ∀ j, (x j).IsFiltrationOn (c.I j)) :
    (c.pow x).norm = (PartitionPath.listSum (List.ofFn x)).norm := by
  have matrixInProof_15 : ∀ {j j'} (k : Fin (c.q j)) (k' : Fin (c.q j')), (⟨j, k⟩ : Σ j, Fin (c.q j)) ≠ ⟨j', k'⟩ →
      Disjoint (c.I' j k) (c.I' j' k') := fun _ _ ne => c.pairwise_disjoint_copies ne
  have inner : ∀ j, ((Finset.univ : Finset (Fin (c.q j))) : Set _).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => matrixInProof_15 k k' fun e => ne (by simpa using e)
  have copy : ∀ j k, ((x j).move (c.g j k).1).IsFiltrationOn (c.I' j k) := fun j k => (h j).move (c.move_coordinatePartition j k) (c.move_outsidePartition j k)
  have block : ∀ j, (mprInProof Finset.univ fun k => (x j).move (c.g j k).1).IsFiltrationOn (Finset.univ.biUnion (c.I' j)) :=
    fun j => biUnionInProof _ _ _ (fun k _ => copy j k) (inner j)
  have q_pos : ∀ j, (0 : ℝ) < c.q j := fun j => Nat.cast_pos.2 (c.pos j)
  have hValuePos_10 : ∀ j, 0 < 1 / √(c.q j) := fun j => one_div_pos.2 (Real.sqrt_pos.2 (q_pos j))
  have dualNumber_2 : ((Finset.univ : Finset (Fin m)) : Set _).PairwiseDisjoint fun j => Finset.univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2
      fun k' _ => matrixInProof_15 k k' fun e => ne (congrArg Sigma.fst e)
  simp only [BlockCopies.pow, ofFnEqUniv]
  rw [← pow_left_inj₀ (PartitionPath.normNonneg _) (PartitionPath.normNonneg _) two_ne_zero,
    normIdentity_21 _ _ _ (fun j _ => (block j).evalIff (hValuePos_10 j)) dualNumber_2,
    normIdentity_21 _ _ c.I (fun j _ => h j) fun j _ j' _ ne => c.pairwise_disjoint_blocks ne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsFinitelySupportedFiltration.evalIffEqNorm ⟨_, block j⟩ (hValuePos_10 j), mul_pow, normIdentity_21 _ _ _ (fun k _ => copy j k) (inner j)]
  simp only [fun k => IsFinitelySupportedFiltration.moveEqNorm ⟨_, h j⟩ (c.g j k).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt (q_pos j).le,
    one_pow, ← mul_assoc, one_div_mul_cancel (q_pos j).ne', one_mul]

open PartitionPath in
theorem PosMoveAddData.matrixEqNorm (W : PosMoveAddData) {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : (W.matrixInProof_44 x).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  have copy : ∀ c, (x.mvPolynomialIffAeval_2 c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := moveIdentity_5 c I
    rw [hg x h, IsFinitelySupportedFiltration.moveEqNorm ⟨I, h⟩ g.2]
  have matrixInProof_15 : (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (MixedAlphabetIndex.supIdentity c) := fun c _ c' _ ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact ne (MixedAlphabetIndex.supIdentityIff e).1.symm
  rw [← pow_left_inj₀ (PartitionPath.normNonneg _) (PartitionPath.normNonneg _) two_ne_zero, PosMoveAddData.matrixInProof_44,
    normIdentity_21 _ _ _ (fun c hc => (h.mvPolynomialIffAeval_2 c).evalIff (W.pos c hc)) matrixInProof_15,
    Finset.sum_congr rfl fun c hc => by rw [IsFinitelySupportedFiltration.evalIffEqNorm ⟨_, h.mvPolynomialIffAeval_2 c⟩ (W.pos c hc), copy, mul_pow],
    ← Finset.sum_mul, W.sq, one_mul]

end ArithmeticProofFramework
