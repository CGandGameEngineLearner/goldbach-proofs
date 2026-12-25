module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.PfPe
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.YLeValuationBound

@[expose] public section

open Set
noncomputable section
namespace ArithmeticProofFramework.RenamingLeBotIffTheory
open PartitionPath
set_option linter.unusedSectionVars false
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' D : Finset N} {x x' y y' : PartitionPath N} {Y Y' : SamplePartition N}

def coneAckMembershipNe (I : Finset N) (x : PartitionPath N) (t : ℝ) : ℝ := partitionEntropy I (x.restrict I t)

theorem sSupIdentity_7 (x : PartitionPath N) (I : Finset N) : x.entropyQuantile I = sSupInProof_3 (coneAckMembershipNe I x) := rfl

theorem valuationBound_32 (h : x.IsFiltrationOn I) : AntiAntitoneIocPfData (partitionEntropy I (coordinatePartition I)) (coneAckMembershipNe I x) where
  anti _ _ st := quotientSoundLe I (monotoneInProof_16 h st)
  left t := (h.left t).imp fun _ isOpenMemTarget => ⟨isOpenMemTarget.1, fun s hs => by rw [coneAckMembershipNe, coneAckMembershipNe, PartitionPath.restrict, isOpenMemTarget.2 s hs, PartitionPath.restrict]⟩
  low := h.low.imp fun a ha t ht => by
    rw [coneAckMembershipNe, PartitionPath.restrict, le_bot_iff.1 ((h.mono ht).trans_eq ha), bot_sup_eq]
  high := h.high.imp fun b hb t ht => by
    rw [coneAckMembershipNe, PartitionPath.restrict, top_le_iff.1 (hb.ge.trans (h.mono ht)), top_sup_eq, topEqZero_2]

theorem valuationBoundIdentity_17 {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I)), u r = v r) :
    ∫ r in (0 : ℝ)..partitionEntropy I (coordinatePartition I), u r = ∫ r in (0 : ℝ)..partitionEntropy I (coordinatePartition I), v r :=
  intervalIntegral.integral_congr_ae (.of_forall fun r hr => h r (by rwa [uIoc_of_le (valueNonneg_43 _ _)] at hr))

section CoeffCondition
variable {r : ℝ}

theorem evalIffEqMul_4 (x : PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.dilate ξ).entropyQuantile I r = ξ * x.entropyQuantile I r := by
  rw [PartitionPath.entropyQuantile, PartitionPath.entropyQuantile, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem liftEqAdd (h : x.IsFiltrationOn I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I))) :
    (x.lift ϱ I).entropyQuantile I r = ϱ + x.entropyQuantile I r :=
  sSupEqA (e := coneAckMembershipNe I (x.lift ϱ I)) fun t => by
    rw [coneAckMembershipNe, liftEqSub, ← sub_le_iff_le_add', sSupIdentity_7, (valuationBound_32 h).sSupIff hr, coneAckMembershipNe]

theorem aIdentity_64 {a : ℝ} (h : ∀ t, x.restrict I t = if t ≤ a then coordinatePartition I else ⊤)
    (hr : r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I))) : x.entropyQuantile I r = a :=
  sSupEqA (e := coneAckMembershipNe I x) fun t => by
    rw [coneAckMembershipNe, h]
    split_ifs with ht
    · exact iff_of_true hr.2 ht
    · exact iff_of_false (by rw [topEqZero_2]; exact hr.1.not_ge) ht

theorem iffOfTrueZeroLeOneLe (h : Y.IsSupportedOn I) (hr : r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I))) :
    (F Y).entropyQuantile I r = if r ≤ partitionEntropy I Y then 1 else 0 :=
  sSupEqA (e := coneAckMembershipNe I (F Y)) fun t => by
    rw [coneAckMembershipNe, valuationBoundIdentity_11 h]
    split_ifs with h₀ hY h₁ hY h₁
    · exact iff_of_true hr.2 (h₀.trans zero_le_one)
    · exact iff_of_true hr.2 h₀
    · exact iff_of_true ‹_› ‹_›
    · exact iff_of_false ‹_› ‹_›
    · exact iff_of_false (by rw [topEqZero_2]; exact hr.1.not_ge) ‹_›
    · exact iff_of_false (by rw [topEqZero_2]; exact hr.1.not_ge) ‹_›

theorem moveIdentity_20 {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) : (x.move g).entropyQuantile I = x.entropyQuantile I := by
  funext r
  simp only [PartitionPath.entropyQuantile, moveIdentity_23 hg, (hg.moveIdentity_11 (subringInProof_69 x I _)).2]

end CoeffCondition

theorem aevalIffEqZero_2 (x : PartitionPath N) : entropyProfilePairing I x PartitionPath.zero = 0 := by
  rw [entropyProfilePairing, valuationBoundIdentity_17 (v := fun _ => 0) fun r hr => by rw [aIdentity_64 aevalIffEqValuationBound hr, mul_zero],
    intervalIntegral.integral_zero]

theorem subringIocEq (h : Y.IsSupportedOn I) (le : Y ≤ Y') : entropyProfilePairing I (F Y) (F Y') = partitionEntropy I Y' := by
  have h' : Y'.IsSupportedOn I := h.trans le
  have val : ∀ r ∈ Ioc 0 (partitionEntropy I (coordinatePartition I)), (F Y).entropyQuantile I r * (F Y').entropyQuantile I r =
      indicator {r | r ≤ partitionEntropy I Y'} (fun _ => (1 : ℝ)) r := fun r hr => by
    rw [iffOfTrueZeroLeOneLe h hr, iffOfTrueZeroLeOneLe h' hr, indicator_apply]
    by_cases hr' : r ≤ partitionEntropy I Y'
    · simp [hr', hr'.trans (quotientSoundLe I le)]
    · simp [hr']
  rw [entropyProfilePairing, valuationBoundIdentity_17 val, intervalIntegral.integral_indicator ⟨valueNonneg_43 _ _, quotientSoundLe I h'⟩]
  simp

theorem unionEqAdd_6 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') (t : ℝ) :
    coneAckMembershipNe (I ∪ I') (x.add x') t = coneAckMembershipNe I x t + coneAckMembershipNe I' x' t := by
  rw [coneAckMembershipNe, unionIdentity_6 h h' hd, unionEqAdd_2 hd (subringInProof_69 _ _ _) (subringInProof_69 _ _ _), coneAckMembershipNe, coneAckMembershipNe]

theorem unionEqAdd_3 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    entropyProfilePairing (I ∪ I') (x.add x') (x.add x') = entropyProfilePairing I x x + entropyProfilePairing I' x' x' :=
  (valuationBound_32 h).sSupIdentity_6 (valuationBound_32 h') (valuationBound_32 (h.add h' hd)) (unionEqAdd_6 h h' hd)

theorem iteEqLeftIteEqRightLe (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) (hd : Disjoint I D) (hc : OnCommonChain (I ∪ D) x x')
    (hD : partitionEntropy D (coordinatePartition D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.restrict I s ≤ x'.restrict I t := by
  have comp := hc.2.2 s t
  rw [unionEqAevalIff h hd, unionEqAevalIff h' hd, aevalIffEqValuationBound, aevalIffEqValuationBound, ite_eq_left hs, ite_eq_right ht, inf_top_eq] at comp
  rcases comp with le | le
  · exact yLeZ (subringInProof_69 _ _ _) (subringInProof_69 _ _ _) hd le
  · have top : ⊤ ≤ coordinatePartition D := yLeZ le_top le_rfl hd.symm
      (inf_le_right.trans ((subringInProof_69 x' I t).trans (le.trans inf_le_right)))
    exact absurd (by rw [top_le_iff.1 top, topEqZero_2]) hD

theorem moreInProof (h : OnCommonChain I x x') : OnCommonChain I x' x := ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem unionIdentity_13 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) (hd : Disjoint I D) (hc : OnCommonChain (I ∪ D) x x') :
    entropyProfilePairing (I ∪ D) x x' = entropyProfilePairing I x x' := by
  have hAevalIffIdentity_7 : (PartitionPath.zero : PartitionPath N).IsFiltrationOn D := aevalIff_6
  have more : ∀ {y : PartitionPath N}, y.IsFiltrationOn I → ∀ t, coneAckMembershipNe (I ∪ D) y t = coneAckMembershipNe I y t + coneAckMembershipNe D PartitionPath.zero t := fun hy t => by
    rw [← unionEqAdd_6 hy hAevalIffIdentity_7 hd, aevalIffEqX]
  have drop : ∀ t, coneAckMembershipNe D (PartitionPath.zero : PartitionPath N) t = if t ≤ 0 then partitionEntropy D (coordinatePartition D) else 0 := fun t => by
    rw [coneAckMembershipNe, aevalIffEqValuationBound, apply_ite (partitionEntropy D), topEqZero_2]
  rw [← add_zero (entropyProfilePairing I x x'), ← aevalIffEqZero_2 (I := D) PartitionPath.zero]
  refine (AntiAntitoneIocPfData.sSupIdentity_5 (valuationBound_32 h) (valuationBound_32 h') (valuationBound_32 hAevalIffIdentity_7) (valuationBound_32 hAevalIffIdentity_7) (valuationBound_32 hc.1)
    (valuationBound_32 hc.2.1) fun s t => ?_ :)
  have pos := valueNonneg_43 D (coordinatePartition D)
  rw [more h, more h', drop, drop]
  by_cases hD : partitionEntropy D (coordinatePartition D) = 0
  · simp [hD]
  split_ifs with hs ht ht
  · rw [min_self, min_add_add_right]
  · have le : coneAckMembershipNe I x' t ≤ coneAckMembershipNe I x s := quotientSoundLe I (iteEqLeftIteEqRightLe h h' hd hc hD hs ht)
    rw [min_eq_right le, min_eq_right pos, min_eq_right (add_le_add le pos)]
  · have le : coneAckMembershipNe I x s ≤ coneAckMembershipNe I x' t := quotientSoundLe I (iteEqLeftIteEqRightLe h' h hd (moreInProof hc) hD ht hs)
    rw [min_eq_left le, min_eq_left pos, min_eq_left (add_le_add le pos)]
  · rw [min_self, min_add_add_right]

theorem unionSdiffOfSubsetUnionIdentityEq (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) (le : I ⊆ I') (hc : OnCommonChain I' x x') :
    entropyProfilePairing I' x x' = entropyProfilePairing I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact unionIdentity_13 h h' Finset.disjoint_sdiff hc

theorem leTotalImp (h : x.IsFiltrationOn I) : OnCommonChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => monotoneInProof_16 h st) fun existsSubalgebraIsAlgebraic => monotoneInProof_16 h existsSubalgebraIsAlgebraic⟩

theorem xEqAevalIff (h : x.IsFiltrationOn I) (h₀ : entropyProfilePairing I x x = 0) : x = PartitionPath.zero := by
  obtain ⟨above, below⟩ := (valuationBound_32 h).intervalIntegralIntegralOfLeLe h₀
  funext t
  rw [ElimCondition.aevalIffEqBot]
  split_ifs with ht
  · rw [h.neg t ht, ← yIdentity_13 (Y := coordinatePartition I) le_rfl (subringInProof_69 x I t) (below t ht).ge, valuationBoundEqBot]
  · rw [← supEqLeftPosEq h (not_le.1 ht)]
    exact yIdentity_13 (subringInProof_69 x I t) le_top ((above t (not_le.1 ht)).trans (topEqZero_2 I).symm).le

end ArithmeticProofFramework.RenamingLeBotIffTheory
