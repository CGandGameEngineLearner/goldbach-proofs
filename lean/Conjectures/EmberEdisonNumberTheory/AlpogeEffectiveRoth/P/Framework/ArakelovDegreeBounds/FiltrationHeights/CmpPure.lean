module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 L2Filtration
namespace ClosedSubmoduleSystem

structure ClosedMatrixIdentityGrpOverCmpData (T : ClosedSubmoduleSystem) (𝔏 : Type) [CompleteRankLattice 𝔏] where
  matrixIdentity_7 : totalRank 𝔏 = 1
  grpOver : 𝔏 →o T.toSubmoduleSystem.Sub Unit
  pure : ∀ S, T.IsPure (grpOver S)
  hGrpOverIdentity_4 : ∀ S, T.localRank (grpOver S) = val S

namespace ClosedMatrixIdentityGrpOverCmpData
variable {T : ClosedSubmoduleSystem}

theorem nIdentityMem : T.o ∈ T.L Unit := nIdentity T.o ▸ T.pow_mem Unit
theorem lubMem : T.o ∈ T.C Unit := T.L_le_C Unit nIdentityMem
theorem shiftNegNegEq : (L2Point.o : T.toLatticeSystem.X).pt.1 = T.o := nIdentity T.o
theorem shiftIdentity_7 (r : ℝ) (A : T.L Unit) : (ShiftLattice.shift r A).1 = T.scale (-r) A.1 := by
  rw [T.scale_eq_shift_neg, neg_neg]; rfl
theorem rankEqOne_2 : ShiftLattice.rank (T.L Unit) = 1 := by
  change ((Fintype.card Unit : ℕ) : ℝ) = 1
  simp
theorem fEqG_11 {F G : T.toLatticeSystem.X} (h : F.pt.1 = G.pt.1) : F = G := L2Point.ext (Subtype.ext h)
theorem integralIdentityBound_3 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.toLatticeSystem.logIndex A ≤ T.toLatticeSystem.logIndex B :=
  (T.toLatticeSystem.strictMonoGtIntegralIdentity ι).monotone (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) h
theorem aIdentity_33 {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.scale (-c) (T.scale c A) = A := by
  rw [← singleEqMul _ _ hA, neg_add_cancel, sIdentity hA]
theorem integralIdentityIdentity_32 (F G : T.toLatticeSystem.X) (r : ℝ) :
    L2Point.shiftedRelativeRank F G r = T.toLatticeSystem.logIndex F.pt.1 - T.toLatticeSystem.logIndex (F.pt.1 ⊓ T.scale (-r) G.pt.1) := by
  rw [← shiftIdentity_7]; rfl
theorem integralIdentityIdentity_38 (F G : T.toLatticeSystem.X) (r : ℝ) :
    L2Point.shiftedRelativeRank F G r = T.toLatticeSystem.logIndex (F.pt.1 ⊔ T.scale (-r) G.pt.1) - T.toLatticeSystem.logIndex (T.scale (-r) G.pt.1) := by
  rw [← shiftIdentity_7, L2Point.shiftedRelativeRank, RealValuedLattice.relEqSub_2]; rfl

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (P : T.ClosedMatrixIdentityGrpOverCmpData 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem mvPolynomialNeIsHomogeneous (S : 𝔏) : P.grpOver S ∈ T.C Unit := (P.pure S).1
theorem subIdentityMonoLe (S : 𝔏) : P.grpOver S ≤ T.o := nIdentity T.o ▸ (P.pure S).2.1
theorem subIdentity_2 : P.grpOver ⊤ = T.o := by
  rw [← nIdentity T.o]
  refine (P.pure ⊤).sIdentity_3 cardIdentity_5.1 (P.pure ⊤).2.1 ?_
  rw [cardIdentity_5.2, P.hGrpOverIdentity_4, ← totalRank, P.matrixIdentity_7]
  simp
theorem subEqBot : P.grpOver ⊥ = ⊥ :=
  (subEqZero_3.1.sIdentity_3 (P.pure ⊥) bot_le (by rw [subEqZero_3.2, P.hGrpOverIdentity_4, CompleteRankLattice.val_bot])).symm

def RangeStepCondition_3 (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.scale (-β) (P.grpOver (s β))) n

theorem grpOverEqENNReal (hs : AntiAntitoneLowAntiData s) : ∃ n ∈ T.L Unit, P.RangeStepCondition_3 s n ∧ T.toLatticeSystem.logIndex n = ∫ β, subMembership s β := by
  have e : (fun β => T.localRank (P.grpOver (s β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) = subMembership s := by
    funext β
    simp [subMembership, P.hGrpOverIdentity_4, P.matrixIdentity_7]
  have anti : Antitone fun β => P.grpOver (s β) := P.grpOver.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, sup, integralIdentity⟩ := rangeEqCard (fun β => P.pure (s β)) anti (e ▸ hs.integrableSubMembership)
  obtain ⟨a, ha⟩ := hs.low
  exact ⟨n, hn, isLUBGt_2 (fun β => P.pure (s β)) anti ⟨a, by rw [ha, P.subIdentity_2, nIdentity]⟩ sup hn, e ▸ integralIdentity⟩

variable {P}
theorem RangeStepCondition_3.le (h : P.RangeStepCondition_3 s n) (β : ℝ) : T.scale (-β) (P.grpOver (s β)) ≤ n := h.1 (mem_range_self β)
theorem RangeStepCondition_3.xLeY (h : P.RangeStepCondition_3 s n) {U : T.Sub Unit} (hU : ∀ β, T.scale (-β) (P.grpOver (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem RangeStepCondition_3.appMembership (h : P.RangeStepCondition_3 s n) (hs : AntiAntitoneLowAntiData s) : n ∈ T.L Unit :=
  let ⟨_, hm, h', _⟩ := P.grpOverEqENNReal hs
  h'.unique h ▸ hm
theorem RangeStepCondition_3.nMembership_12 (h : P.RangeStepCondition_3 s n) (hs : AntiAntitoneLowAntiData s) : n ∈ T.C Unit := T.L_le_C Unit (h.appMembership hs)
theorem RangeStepCondition_3.integralIdentity (h : P.RangeStepCondition_3 s n) (hs : AntiAntitoneLowAntiData s) : T.toLatticeSystem.logIndex n = ∫ β, subMembership s β :=
  let ⟨_, _, h', hvImpl⟩ := P.grpOverEqENNReal hs
  h'.unique h ▸ hvImpl
theorem RangeStepCondition_3.mono (h : P.RangeStepCondition_3 s n) (h' : P.RangeStepCondition_3 s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.xLeY fun β => ((monotoneInProof _ (P.mvPolynomialNeIsHomogeneous _) (P.mvPolynomialNeIsHomogeneous _)).2 (P.grpOver.monotone (le β))).trans (h'.le β)

private theorem RangeStepCondition_3.bLePow_2 {c : ℝ} (h : P.RangeStepCondition_3 (fun β => s (β - c)) n') (h' : P.RangeStepCondition_3 s n)
    (hn : n ∈ T.C Unit) : n' ≤ T.scale (-c) n :=
  h.xLeY fun β => by
    rw [show -β = -c + -(β - c) by ring, singleEqMul _ _ (P.mvPolynomialNeIsHomogeneous _)]
    exact (monotoneInProof _ (T.scale_mem_C _ _ (P.mvPolynomialNeIsHomogeneous _)) hn).2 (h'.le _)

theorem RangeStepCondition_3.finrankEqSubmodule (h : P.RangeStepCondition_3 s n) (hs : AntiAntitoneLowAntiData s) (c : ℝ) : P.RangeStepCondition_3 (fun β => s (β - c)) (T.scale (-c) n) := by
  obtain ⟨m, hm, h', -⟩ := P.grpOverEqENNReal (hs.intermediateFieldGt c)
  have hmC := T.L_le_C Unit hm
  have back : n ≤ T.scale (- -c) m := RangeStepCondition_3.bLePow_2 (s := fun β => s (β - c)) (by simpa using h) h' hmC
  have := (monotoneInProof (-c) (h.nMembership_12 hs) (T.scale_mem_C _ _ hmC)).2 back
  rw [neg_neg, aIdentity_33 hmC] at this
  rwa [le_antisymm this (h'.bLePow_2 h (h.nMembership_12 hs))]

theorem RangeStepCondition_3.submoduleEqTop (h : P.RangeStepCondition_3 s n) (h' : P.RangeStepCondition_3 s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.RangeStepCondition_3 (fun β => s β ⊔ s' β) (n ⊔ n') := by
  have e : ∀ β, T.scale (-β) (P.grpOver (s β ⊔ s' β)) = T.scale (-β) (P.grpOver (s β)) ⊔ T.scale (-β) (P.grpOver (s' β)) := fun β => by
    rw [← supMemHSEq _ (P.mvPolynomialNeIsHomogeneous _) (P.mvPolynomialNeIsHomogeneous _)]
    rcases cmp β with le | le
    · rw [sup_eq_right.2 le, sup_eq_right.2 (P.grpOver.monotone le)]
    · rw [sup_eq_left.2 le, sup_eq_left.2 (P.grpOver.monotone le)]
  refine ⟨forall_mem_range.2 fun β => (e β).trans_le (sup_le_sup (h.le β) (h'.le β)), fun U hU => ?_⟩
  have hU' := fun β => (e β).ge.trans (hU (mem_range_self β))
  exact sup_le (h.xLeY fun β => le_sup_left.trans (hU' β)) (h'.xLeY fun β => le_sup_right.trans (hU' β))

theorem RangeStepCondition_3.mvPolynomialIdentity_10 (h : P.RangeStepCondition_3 s n) (hs : AntiAntitoneLowAntiData s) : ∃ F : T.toLatticeSystem.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.filterLePow
  refine ClosedSubmoduleSystem.mvPolynomialIdentity_10 (h.appMembership hs) (φ := R) ⟨?_, h.xLeY fun β => ?_⟩
  · simpa only [low _ le_rfl, P.subIdentity_2, neg_neg] using h.le (-R)
  · rcases le_total β R with hβ | hβ
    · exact ((monotoneInProof _ (P.mvPolynomialNeIsHomogeneous _) lubMem).2 (P.subIdentityMonoLe _)).trans (subAddCancelSubNonnegLe (neg_le_neg hβ) lubMem)
    · rw [high β hβ, P.subEqBot, subEqBot_4]
      exact bot_le

theorem stepInProof_7 : P.RangeStepCondition_3 (0 : L2Filtration 𝔏).step T.o := by
  refine ⟨forall_mem_range.2 fun β => ?_, fun U hU => ?_⟩
  · rw [stepEqBot]
    split_ifs with h
    · rw [P.subIdentity_2]
      exact T.scale_le _ (neg_nonneg.2 h) _ lubMem
    · rw [P.subEqBot, subEqBot_4]
      exact bot_le
  · simpa only [stepEqBot, le_refl, ite_true, P.subIdentity_2, neg_zero, sIdentity lubMem] using hU (mem_range_self 0)

variable {y y' : L2Filtration 𝔏} {F G : T.toLatticeSystem.X}

theorem RangeStepCondition_3.iocBound_5 (h : P.RangeStepCondition_3 y.step F.pt.1) (h' : P.RangeStepCondition_3 y'.step G.pt.1) (hy : AntiAntitoneLowAntiData y.step)
    (hy' : AntiAntitoneLowAntiData y'.step) (r : ℝ) : L2Point.shiftedRelativeRank F G r ≤ L2Filtration.integratedRelativeRank y y' r := by
  obtain ⟨m, hm, hj, integralIdentity⟩ := P.grpOverEqENNReal (hy.degreeOfLeN (hy'.intermediateFieldGt r))
  have le : m ≤ F.pt.1 ⊓ T.scale (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono (h'.finrankEqSubmodule hy' r) fun _ => inf_le_right)
  rw [integralIdentityIdentity_32, L2Filtration.integratedRelativeRank, hy.relEqSubMembership (hy'.intermediateFieldGt r), ← integralIdentity, h.integralIdentity hy]
  exact sub_le_sub_left (integralIdentityBound_3 hm ((T.L Unit).inf_mem F.pt.2 (hSTendstoMem _ G.pt.2)) le) _

theorem RangeStepCondition_3.maxIdentity_2 (h : P.RangeStepCondition_3 y.step F.pt.1) (h' : P.RangeStepCondition_3 y'.step G.pt.1) (hy : AntiAntitoneLowAntiData y.step)
    (hy' : AntiAntitoneLowAntiData y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    L2Point.shiftedRelativeRank F G r = L2Filtration.integratedRelativeRank y y' r := by
  rw [integralIdentityIdentity_38, L2Filtration.integratedRelativeRank, hy.relEqSubMembership_2 (hy'.intermediateFieldGt r), (h'.finrankEqSubmodule hy' r).integralIdentity (hy'.intermediateFieldGt r),
    (h.submoduleEqTop (h'.finrankEqSubmodule hy' r) fun _ => cmp _ _).integralIdentity (hy.submoduleEqTop (hy'.intermediateFieldGt r))]

theorem RangeStepCondition_3.filterLeDist (h : P.RangeStepCondition_3 y.step F.pt.1) (h' : P.RangeStepCondition_3 y'.step G.pt.1) (hy : AntiAntitoneLowAntiData y.step)
    (hy' : AntiAntitoneLowAntiData y'.step) : dist F G ≤ dist y y' := by
  rw [L2Point.distEqIoi, L2Filtration.distEqIoi]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (integral_mono
    ((L2Point.integrableOnIoi F G).add (L2Point.integrableOnIoi G F))
    ((hy.integrableOnIoi hy').add (hy'.integrableOnIoi hy)) fun r => ?_) zero_le_two)
  exact add_le_add (h.iocBound_5 h' hy hy' r) (h'.iocBound_5 h hy' hy r)

theorem RangeStepCondition_3.distIdentity_11 (h : P.RangeStepCondition_3 y.step F.pt.1) (h' : P.RangeStepCondition_3 y'.step G.pt.1) (hy : AntiAntitoneLowAntiData y.step)
    (hy' : AntiAntitoneLowAntiData y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  simp only [L2Point.distEqIoi, L2Filtration.distEqIoi, h.maxIdentity_2 h' hy hy' cmp, h'.maxIdentity_2 h hy' hy fun a b => (cmp b a).symm]

theorem RangeStepCondition_3.distIdentity_84 (h : P.RangeStepCondition_3 y.step F.pt.1) (hy : AntiAntitoneLowAntiData y.step) : dist F L2Point.o = radius y := by
  refine h.distIdentity_11 (shiftNegNegEq (T := T) ▸ stepInProof_7) hy antiInProof.of_applyInProof fun a b => ?_
  rw [stepEqBot]
  split_ifs
  exacts [.inl le_top, .inr bot_le]

variable (P) in
theorem continuousGtGrpOver : ∃ hMap_5 : L2Filtration 𝔏 → T.toLatticeSystem.X, Continuous hMap_5 ∧
    ∀ y : L2Filtration 𝔏, (range y.step).Finite → P.RangeStepCondition_3 y.step (hMap_5 y).pt.1 := by
  have ex : ∀ y : {y : L2Filtration 𝔏 | (range y.step).Finite}, ∃ F : T.toLatticeSystem.X, P.RangeStepCondition_3 y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.grpOverEqENNReal (stepInProof_2 y.2)
    obtain ⟨F, rfl⟩ := hn.mvPolynomialIdentity_10 (stepInProof_2 y.2)
    exact ⟨F, hn⟩
  choose f hf using ex
  have evalBoundInProof : LipschitzWith 1 f := LipschitzWith.mk_one fun y y' =>
    (hf y).filterLeDist (hf y') (stepInProof_2 y.2) (stepInProof_2 y'.2)
  refine ⟨denseRangeInProof.extend f,
    (denseRangeInProof.uniformContinuous_extend evalBoundInProof.uniformContinuous).continuous, fun y hy => ?_⟩
  rw [denseRangeInProof.extend_eq evalBoundInProof.continuous ⟨y, hy⟩]
  exact hf ⟨y, hy⟩

end ClosedMatrixIdentityGrpOverCmpData
end ClosedSubmoduleSystem
end ArithmeticProofFramework
