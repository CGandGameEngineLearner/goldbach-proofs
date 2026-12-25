module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.SubUZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.UZeroMem
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.DirectSumSubmodules2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}

theorem uZero (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) : Nonempty (ClosedSubUZeroData Q f) :=
  (hf.aevalIffMonotone hQ h).localResolutionDataNeZero_2.map BGtIsAdmissibleSubData.uZeroMem

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f) (hQ : PlusAevalIffScaleMoveAddData Q)
theorem fMembershipMem {x : PartitionPath N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [ClosedSubmoduleSystem.sIdentity (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem integralIdentityIdentity_29 {x : PartitionPath N} (hx : Q x) (hf : ColumnFunctionalAxioms Q f) (ϑ : ℝ) :
    R.T.toLatticeSystem.logIndex (R.T.scale (-ϑ) (R.U x)) = ϑ := by
  have := R.value (FilteredColumnSystem.identitySystem (fun _ : Unit => x) fun _ => ϑ) (FilteredColumnSystem.isAdmissibleInProof (fun _ => hx) _)
  rw [hf.diag _ _ fun _ => hx, Fintype.sum_unique] at this
  simpa only [FilteredColumnSystem.identitySystem, SubmoduleSystem.Sub.matrixEqU] using this
private theorem integralIdentityEqNatAbs {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toLatticeSystem.logIndex (R.T.scale (-β) (R.U x) ⊔ R.T.scale (-β') (R.U x')) = f (FilteredColumnSystem.starIdentity x β x' β') := by
  rw [← R.value _ (FilteredColumnSystem.starIdentityIsAdmissible hx hx' β β'), SubmoduleSystem.Sub.scalarColumnImageIdentity_4]
  exact congrArg _ (congrArg₂ _ (SubmoduleSystem.Sub.submoduleSystemEqU _).symm (SubmoduleSystem.Sub.submoduleSystemEqU _).symm)
theorem relEqENNReal_9 {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : ColumnFunctionalAxioms Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.scale (-ϑ) (R.U x'))).toReal = f (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ := by
  have := R.integralIdentityEqNatAbs hx hx' 0 ϑ
  rw [neg_zero, ClosedSubmoduleSystem.sIdentity (R.mem x hx)] at this
  rw [ClosedSubmoduleSystem.relIdentity_4 (R.fMembershipMem hx) (ClosedSubmoduleSystem.hSTendstoMem _ (R.fMembershipMem hx')), this, R.integralIdentityIdentity_29 hx' hf]
  rfl
private theorem relEqSub_5 {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : ColumnFunctionalAxioms Q f) (r : ℝ) :
    RealValuedLattice.rel (⟨_, R.fMembershipMem hx⟩ : R.T.L Unit) (ShiftLattice.shift r ⟨_, R.fMembershipMem hx'⟩) = f (FilteredColumnSystem.twoColumnTest x x' r) - r := by
  have e : (ShiftLattice.shift r ⟨_, R.fMembershipMem hx'⟩ : R.T.L Unit) = ⟨_, ClosedSubmoduleSystem.hSTendstoMem (-r) (R.fMembershipMem hx')⟩ :=
    Subtype.ext ((R.T.scale_eq_shift_neg (-r) ⟨_, R.fMembershipMem hx'⟩).trans (by rw [neg_neg]; rfl)).symm
  have := RealValuedLattice.val_sup_add_val_inf (⟨_, R.fMembershipMem hx⟩ : R.T.L Unit) ⟨_, ClosedSubmoduleSystem.hSTendstoMem (-r) (R.fMembershipMem hx')⟩
  rw [← R.relEqENNReal_9 hx hx' hf, ClosedSubmoduleSystem.relIdentity_4 (R.fMembershipMem hx) (ClosedSubmoduleSystem.hSTendstoMem _ (R.fMembershipMem hx')), e, RealValuedLattice.rel]
  exact sub_eq_sub_iff_add_eq_add.2 this.symm
private theorem integrableOnGtRel_6 {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : ColumnFunctionalAxioms Q f) {d : ℝ}
    (h : ∀ r, f (FilteredColumnSystem.twoColumnTest x x' r) - r ≤ gaussianPositivePart d r) : IntegrableOn (fun r =>
      RealValuedLattice.rel (⟨_, R.fMembershipMem hx⟩ : R.T.L Unit) (ShiftLattice.shift r ⟨_, R.fMembershipMem hx'⟩)) (Set.Ioi 0) := by
  simp only [R.relEqSub_5 hx hx' hf]
  refine integrableOnIoi_3 (fun r r' hr => ?_) (fun r => sub_nonneg.2 (hf.diagHxLe hx hx' r)) h
  simp only [← R.relEqENNReal_9 hx hx' hf]
  exact ENNReal.toReal_mono (ClosedSubmoduleSystem.relDistinct_6 (R.fMembershipMem hx) (ClosedSubmoduleSystem.hSTendstoMem _ (R.fMembershipMem hx')))
    (R.T.relBound _ (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (neg_le_neg hr) (R.mem x' hx')))
include hQ in
theorem integralIdentityIdentity_13 (hf : ColumnFunctionalAxioms Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → PartitionPath.OnCommonChain I x x' →
      f (FilteredColumnSystem.twoColumnTest x x' ϑ) ≤ ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ) {x : PartitionPath N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toLatticeSystem.logIndex (R.U x) = 0 := by
  have e : (ShiftLattice.base : R.T.L Unit) = ⟨_, R.fMembershipMem hQ.zero⟩ :=
    Subtype.ext ((SubmoduleSystem.Sub.nIdentity _).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.fMembershipMem hx⟩, fun s hs => ?_, ?_, ?_⟩, rfl, ?_⟩
  · have := ClosedSubmoduleSystem.subAddCancelSubNonnegLe (neg_nonpos.2 hs) (R.mem x hx)
    rwa [ClosedSubmoduleSystem.sIdentity (R.mem x hx), R.T.scale_eq_shift_neg (-s) ⟨_, R.fMembershipMem hx⟩, neg_neg] at this
  · exact e ▸ R.integrableOnGtRel_6 hx hQ.zero hf fun r => (hQ.subLeNorm hp hx r).1
  · exact e ▸ R.integrableOnGtRel_6 hQ.zero hx hf fun r => (hQ.subLeNorm hp hx r).2
  · simpa only [neg_zero, ClosedSubmoduleSystem.sIdentity (R.mem x hx)] using R.integralIdentityIdentity_29 hx hf 0
include hQ in
theorem cDistinct (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) {x : PartitionPath N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toLatticeSystem.logIndex (R.U x) = 0 :=
  R.integralIdentityIdentity_13 hQ hf.bGt (hf.expBound_13 h) hx
include hQ in
private theorem integralIdentityIdentity_27 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toLatticeSystem.logIndex (R.T.subInProof φ (SubmoduleSystem.Sub.isUnitGtElim s.v fun i => R.T.scale (-s.β i) (R.U (s.x i)))) = f (s.subInProof φ) := by
  rw [← R.value _ (FilteredColumnSystem.isAdmissibleInProof_6 hQ.zero hx φ), ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.univIdentitySupIdentityEq _ (R.U_zero ▸ R.mem _ hQ.zero),
    ← SubmoduleSystem.Sub.matrixIdentity_133, ← SubmoduleSystem.Sub.matrixEqInl]
  congr 2
  funext i
  cases i <;> simp [FilteredColumnSystem.subInProof, R.U_zero]
include hQ in
theorem integralIdentityIdentity_24 {infinitePlaceInProof : Type} (x x' : infinitePlaceInProof → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.zero ∧ x' a = PartitionPath.zero) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof) (β : κ → ℝ),
      GaussianRealCondition v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (hvImpl : ValuationSubringFintyCondition v) (a : κ → infinitePlaceInProof) (β : κ → ℝ) :
    R.T.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.T.scale (c * β i) (R.U (x' (a i)))) =
      c * R.T.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.T.scale (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have hL := R.T.toLatticeSystem.submoduleSystemMembership hvImpl fun i => ClosedSubmoduleSystem.hSTendstoMem (β i) (R.fMembershipMem (hx (a i)))
  have hL' := R.T.toLatticeSystem.submoduleSystemMembership hvImpl fun i => ClosedSubmoduleSystem.hSTendstoMem (c * β i) (R.fMembershipMem (hx' (a i)))
  refine tendsto_nhds_unique ((ClosedSubmoduleSystem.tendstoGtIntegralIdentity hL').comp (tendsto_id.const_mul_atTop hc))
    (((ClosedSubmoduleSystem.tendstoGtIntegralIdentity hL).const_mul c).congr fun φ => ?_)
  have h₁ := R.integralIdentityIdentity_27 hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
  have h₂ := R.integralIdentityIdentity_27 hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
  have h₃ := e (Matrix.fromCols v 1) (Sum.elim a fun _ => a₀) (Sum.elim (fun i => -β i) fun _ => -φ)
    (FilteredColumnSystem.isAdmissibleInProof_6 (s := ⟨v, fun i => x (a i), β⟩) hQ.zero (fun i => hx _) φ).2
  simp only [neg_neg] at h₁ h₂
  simp only [Function.comp_apply, id, h₁, h₂, FilteredColumnSystem.subInProof]
  convert h₃.symm using 5 with i i i <;> cases i <;> simp [h₀, h₀']
include hQ in
theorem subEqApp (hf : ColumnFunctionalAxioms Q f) :
    ∃ a : R.T.Action (renamingGroup N), ∀ (g : renamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  obtain ⟨a, ha⟩ := R.T.subEqApp _ R.gen
    (fun (g : renamingGroup N) (p : {x // Q x} × ℝ) => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun g _ _ _ _ v α hvImpl => by
      simpa only [one_mul] using R.integralIdentityIdentity_24 hQ (fun p : {x // Q x} => p.1) (fun p => p.1.move g.1)
        (fun p => p.2) (fun p => hQ.move p.2 g.2) ⟨⟨_, hQ.zero⟩, rfl, PartitionPath.aevalIffIdentity_2 _⟩ 1
        (fun v a β hvImpl => by
          simpa only [one_mul] using! hf.move ⟨v, fun i => (a i).1, β⟩ g.1 ⟨fun i => (a i).2, hvImpl⟩ g.2)
        one_pos v hvImpl (fun i => (α i).1) fun i => (α i).2)
    ⟨(⟨_, hQ.zero⟩, 0), (ClosedSubmoduleSystem.sIdentity (R.mem _ hQ.zero)).trans R.U_zero, fun g => by
      simp only [PartitionPath.aevalIffIdentity_2]
      exact (ClosedSubmoduleSystem.sIdentity (R.mem _ hQ.zero)).trans R.U_zero⟩
    fun t p => ⟨(p.1, t + p.2), ClosedSubmoduleSystem.singleEqMul _ _ (R.mem _ p.1.2),
      fun g => ClosedSubmoduleSystem.singleEqMul _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩
  refine ⟨a, fun g x hx => ?_⟩
  simpa only [ClosedSubmoduleSystem.sIdentity (R.mem _ hx), ClosedSubmoduleSystem.sIdentity (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)

section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : FilteredColumnSystem N Unit Bool, s.IsAdmissible Q → (s.scaleAndShiftColumn true q t).IsAdmissible Q → f (s.scaleAndShiftColumn true q t) = f s)
include H
private theorem integralIdentityIdentity_31 {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toLatticeSystem.logIndex (R.T.scale (-β) (R.U x) ⊔ (R.T.scale (-(β' + t)) (R.U x')).smul q) =
      R.T.toLatticeSystem.logIndex (R.T.scale (-β) (R.U x) ⊔ R.T.scale (-β') (R.U x')) := by
  have hs := FilteredColumnSystem.starIdentityIsAdmissible hx hx' β β'
  have hs' : ((FilteredColumnSystem.starIdentity x β x' β').scaleAndShiftColumn true q t).IsAdmissible Q := ⟨hs.1, fun _ => ⟨false, fun _ => rfl⟩⟩
  rw [R.integralIdentityEqNatAbs hx hx', ← H _ hs hs', ← R.value _ hs', SubmoduleSystem.Sub.scalarColumnImageIdentity_4, SubmoduleSystem.Sub.smulEqMatrix, ← SubmoduleSystem.Sub.scalarColumnImageEqMatrix]
  simp [FilteredColumnSystem.scaleAndShiftColumn, FilteredColumnSystem.starIdentity, SubmoduleSystem.Sub.submoduleSystemEqU]
include hQ
private theorem memClosed {x : PartitionPath N} (hx : Q x) : R.T.LocSubmoduleCondition_2 q t (R.U x) := by
  have hC := R.mem x hx
  have hL := R.fMembershipMem hx
  have hA := ClosedSubmoduleSystem.smulMembership q (R.T.scale_mem_C (-t) _ hC)
  have h₁ : (R.T.scale (-t) (R.U x)).smul q ≤ R.U x := by
    have e := R.integralIdentityIdentity_31 H hx hx 0 0
    rw [neg_zero, zero_add, ClosedSubmoduleSystem.sIdentity hC, sup_idem, sup_comm] at e
    exact le_sup_left.trans (ClosedSubmoduleSystem.sIdentity_17 hL
      (R.T.map_sup_mem _ _ (ClosedSubmoduleSystem.hSTendstoMem _ hL) _ hL) le_sup_right e.le).ge
  have h₂ : R.U x ≤ (R.T.scale (-t) (R.U x)).smul q := ClosedSubmoduleSystem.sBound hC hA fun φ => by
    have e := R.integralIdentityIdentity_31 H hQ.zero hx (-φ) 0
    rw [neg_neg, neg_zero, zero_add, ClosedSubmoduleSystem.sIdentity hC, R.U_zero, ← SubmoduleSystem.Sub.nIdentity R.T.o, sup_comm,
      sup_comm _ (R.U x)] at e
    exact le_sup_left.trans (ClosedSubmoduleSystem.sIdentity_17 (ClosedSubmoduleSystem.isomMem φ hA) (ClosedSubmoduleSystem.isomMem φ hC)
      (sup_le_sup_right h₁ _) e.ge).ge
  refine ⟨hC, ?_⟩
  nth_rw 2 [le_antisymm h₂ h₁]
  rw [ClosedSubmoduleSystem.smulIdentity _ _ (R.T.scale_mem_C _ _ hC), ← ClosedSubmoduleSystem.singleEqMul _ _ hC, add_neg_cancel, ClosedSubmoduleSystem.sIdentity hC]
private theorem smulIdentity_18 {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.scale t S :=
  ((R.U_zero ▸ R.memClosed hQ H hQ.zero : R.T.LocSubmoduleCondition_2 q t R.T.o).smulGen R.gen
    (fun p => (R.memClosed hQ H p.1.2).finrankEqSubmodule p.2) hS).eq
end Scalar
end ClosedSubUZeroData
theorem ClosedSubUZeroData.subgroupEquivProd {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedSubUZeroData Q (Δ ℓ)) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) :
    R.T.SubmoduleSystemSubCondition ℓ :=
  ClosedSubmoduleSystem.padicValIntDvdHq (fun _ hS => R.smulIdentity_18 hQ (fun s => h.primeDefectAxioms.prime ℓ hℓ s true) hS) hℓ
theorem ClosedSubUZeroData.endDep (R : ClosedSubUZeroData Q J) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) : R.T.SubmoduleSystemSubCondition_2 := by
  intro ι _ _ S hS q hq
  rw [← SubmoduleSystem.Sub.smulEqMatrix, R.smulIdentity_18 hQ (fun s => h.unit s true q hq) hS, ClosedSubmoduleSystem.sIdentity hS]
set_option linter.unusedVariables false in
theorem BGtIsAdmissibleSubData.coordLeWithZero (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ) (x' : κ → PartitionPath N) (hs : s.IsAdmissible Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (FilteredColumnSystem.twoColumnTest (s.x i) (x' i) 0) := by
  have := hf.bGt.starIdentityBound (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β
  refine sub_le_iff_le_add'.2 (this.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.bGt.starIdentityIdentity (hx' i) (hs.1 i), hf.bGt.starIdentityEqAdd (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (FilteredColumnSystem.starIdentityIsAdmissible (hs.1 i) (hx' i) _ _)

end ArithmeticProofFramework
