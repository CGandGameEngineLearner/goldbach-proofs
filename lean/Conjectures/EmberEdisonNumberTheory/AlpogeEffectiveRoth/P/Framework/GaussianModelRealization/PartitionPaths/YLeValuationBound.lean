module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.BlockCopies
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.RenamingLeBotIffTheory
open ElimCondition PartitionPath
set_option linter.unusedSectionVars false
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' D : Finset N} {x x' : PartitionPath N} {Y Y' Z : SamplePartition N}

private def normLeBoundedContinuousFunction (I : Finset N) (a b : SampleSpace N) : SampleSpace N := fun n => if n ∈ I then b n else a n

private theorem valuationBound_49 (a b : SampleSpace N) : coordinatePartition I (normLeBoundedContinuousFunction I a b) b := valuationBoundIff.2 fun _ hn => ite_eq_left hn
private theorem iteEqRight (a b : SampleSpace N) : outsidePartition I a (normLeBoundedContinuousFunction I a b) := iffElimCondition.2 fun _ hn => (ite_eq_right hn).symm

theorem valuationBoundBound_2 (hd : Disjoint I D) : outsidePartition I ≤ coordinatePartition D :=
  fun _ _ e => valuationBoundIff.2 fun n hn => iffElimCondition.1 e n (Finset.disjoint_right.1 hd hn)

theorem valuationBoundEqBot : coordinatePartition I ⊓ outsidePartition I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [valuationBoundIff.1 e.1 n hn, iffElimCondition.1 e.2 n hn]

theorem valuationBoundEqY (h : Y.IsSupportedOn I) : Y ⊓ outsidePartition I ⊔ coordinatePartition I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ outsidePartition I) a (normLeBoundedContinuousFunction I a b) := ⟨Y.trans e (Y.symm (h (valuationBound_49 a b))), iteEqRight a b⟩
  exact (Y ⊓ outsidePartition I ⊔ coordinatePartition I).trans (le_sup_left (a := Y ⊓ outsidePartition I) h₁) (le_sup_right (b := coordinatePartition I) (valuationBound_49 a b))

theorem yLeZ (hY : Y.IsSupportedOn I) (hZImpl : Z.IsSupportedOn I) (hd : Disjoint I D) (h : Y ⊓ coordinatePartition D ≤ Z) : Y ≤ Z :=
  fun a b e => Z.trans (h ⟨Y.trans e (Y.symm (hY (valuationBound_49 a b))), valuationBoundBound_2 hd (iteEqRight a b)⟩) (hZImpl (valuationBound_49 a b))

theorem subringInProof_69 (x : PartitionPath N) (I : Finset N) (t : ℝ) : (x.restrict I t).IsSupportedOn I := le_sup_right

theorem monotoneInProof_16 (h : x.IsFiltrationOn I) : Monotone (x.restrict I) := fun _ _ st => sup_le_sup_right (h.mono st) _

theorem supEqLeftPosEq (h : x.IsFiltrationOn I) {t : ℝ} (ht : 0 < t) : x.restrict I t = x t := sup_eq_left.2 (h.pos t ht)

theorem liftEqSub (ϱ t : ℝ) : (x.lift ϱ I).restrict I t = x.restrict I (t - ϱ) := by
  rw [PartitionPath.restrict, PartitionPath.lift]
  split_ifs
  exacts [valuationBoundEqY (subringInProof_69 x I _), sup_eq_left.2 (subringInProof_69 x I _)]

theorem valuationBoundIdentity_11 (h : Y.IsSupportedOn I) (t : ℝ) : (F Y).restrict I t = if t ≤ 0 then coordinatePartition I else if t ≤ 1 then Y else ⊤ := by
  rw [PartitionPath.restrict, F]
  split_ifs
  exacts [bot_sup_eq _, sup_eq_left.2 h, top_sup_eq _]

theorem aevalIffEqValuationBound (t : ℝ) : (zero : PartitionPath N).restrict I t = if t ≤ 0 then coordinatePartition I else ⊤ := by
  rw [zero, valuationBoundIdentity_11 le_top, ite_self]

theorem valuationBoundIdentity_24 (t : ℝ) : (F (coordinatePartition I)).restrict I t = if t ≤ 1 then coordinatePartition I else ⊤ := by
  rw [valuationBoundIdentity_11 le_rfl]
  split_ifs with h₀ h₁
  exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]

theorem submoduleConditionEqValuationBound (t : ℝ) : (negativeStep ⊤ I).restrict I t = if t ≤ -1 then coordinatePartition I else ⊤ := by
  rw [PartitionPath.restrict, negativeStep]
  split_ifs
  exacts [bot_sup_eq _, valuationBoundEqY le_top, top_sup_eq _]

theorem moveIdentity_23 {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).restrict I t = (x.restrict I t).move g := by
  rw [PartitionPath.restrict, PartitionPath.restrict, SamplePartition.moveIdentity_12, hg.valuationBoundIdentity.1]
  rfl

theorem unionIdentity_6 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').restrict (I ∪ I') t = x.restrict I t ⊓ x'.restrict I' t := by
  have le : coordinatePartition (I ∪ I') ≤ x.restrict I t ⊓ x'.restrict I' t :=
    le_inf ((valuationBoundBound Finset.subset_union_left).trans (subringInProof_69 x I t))
      ((valuationBoundBound Finset.subset_union_right).trans (subringInProof_69 x' I' t))
  rw [PartitionPath.restrict, PartitionPath.add]
  split_ifs with ht
  · rw [h.neg t ht, h'.neg t ht]
    refine le_antisymm (sup_le (sup_le (le_inf inf_le_left ?_) (le_inf ?_ inf_le_left)) le) fun a b e => ?_
    · exact inf_le_right.trans ((valuationBoundBound_2 hd).trans (subringInProof_69 x' I' t))
    · exact inf_le_right.trans ((valuationBoundBound_2 hd.symm).trans (subringInProof_69 x I t))
    ·
      have h₁ : (x.restrict I t ⊓ outsidePartition I) a (normLeBoundedContinuousFunction I a b) :=
        ⟨(x.restrict I t).trans e.1 ((x.restrict I t).symm (subringInProof_69 x I t (valuationBound_49 a b))), iteEqRight a b⟩
      have h₂ : (x'.restrict I' t ⊓ outsidePartition I') (normLeBoundedContinuousFunction I a b) (normLeBoundedContinuousFunction I' (normLeBoundedContinuousFunction I a b) b) :=
        ⟨(x'.restrict I' t).trans ((x'.restrict I' t).symm (subringInProof_69 x' I' t (valuationBoundBound_2 hd (iteEqRight a b))))
          ((x'.restrict I' t).trans e.2 ((x'.restrict I' t).symm (subringInProof_69 x' I' t (valuationBound_49 _ b)))), iteEqRight _ b⟩
      have h₃ : coordinatePartition (I ∪ I') (normLeBoundedContinuousFunction I' (normLeBoundedContinuousFunction I a b) b) b := valuationBoundIff.2 fun n hn => by
        rcases Finset.mem_union.1 hn with hn | hn <;> simp [normLeBoundedContinuousFunction, hn]
      exact Setoid.trans' _ (le_sup_left (b := coordinatePartition (I ∪ I')) (Setoid.trans' _
        (le_sup_left (b := x'.restrict I' t ⊓ outsidePartition I') h₁) (le_sup_right (a := x.restrict I t ⊓ outsidePartition I) h₂)))
        (le_sup_right (b := coordinatePartition (I ∪ I')) h₃)
  · rw [← supEqLeftPosEq h (not_le.1 ht), ← supEqLeftPosEq h' (not_le.1 ht), sup_eq_left.2 le]

theorem unionEqAevalIff (h : x.IsFiltrationOn I) (hd : Disjoint I D) (t : ℝ) :
    x.restrict (I ∪ D) t = x.restrict I t ⊓ (zero : PartitionPath N).restrict D t := by
  rw [← unionIdentity_6 h PartitionPath.aevalIff_6 hd, aevalIffEqX]

theorem yLeValuationBound (hY : Y.IsSupportedOn I) (p : Prop) [Decidable p] :
    Y ≤ (if p then coordinatePartition I else ⊤) ∨ (if p then coordinatePartition I else ⊤) ≤ Y := by
  split_ifs
  exacts [.inr hY, .inl le_top]

end ArithmeticProofFramework.RenamingLeBotIffTheory
