module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.SubmoduleSystemIdentity2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IntegralEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.CardBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ScalarColumnImageLeS
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ExistsIsLUB
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.InrBoundLeSum

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
open ToRealLeOfLeOfRealLeInfTheory ClosedSubmoduleSystem

theorem ToRealLeOfLeOfRealLeInfTheory.integrableGtMax (d β : ℝ) :
    Integrable fun b => gaussianRealReal d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have box : Integrable ((Set.Icc (-|β|) |β|).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have steps : Integrable fun b => (if b - β < 0 then (1 : ℝ) else 0) - if b < 0 then (1 : ℝ) else 0 := by
    refine box.mono' (Measurable.sub
      (Antitone.measurable fun _ _ h => antitoneGt_3 zero_le_one (sub_le_sub_right h β))
      (antitoneGt_3 zero_le_one).measurable).aestronglyMeasurable (.of_forall fun b => ?_)
    have h₁ := le_abs_self β
    have h₂ := neg_abs_le β
    by_cases hb : b ∈ Set.Icc (-|β|) |β|
    · rw [Set.indicator_of_mem hb]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hb]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
      split_ifs <;> simp <;> rcases hb with hb | hb <;> linarith
  simpa only [Pi.add_def, sub_add_sub_cancel] using ((integrableGtSub_2 d).comp_sub_right β).add steps

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {f : ColumnFunctional N}

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f) (hQ : PlusAevalIffScaleMoveAddData Q) (hf : ColumnFunctionalAxioms Q f) (hp : ValuationBoundCondition Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem N ρ κ} (hs : s.IsAdmissible Q)
include hQ hf hp hs

theorem normIdentityMem (b : ℝ) : R.subInProof_19 s b ∈ R.T.C ρ := submoduleSystemMembership_2 _ fun i => (R.normIdentity_6 hQ hf hp (hs.1 i) _).1.1

theorem normIdentityLe (b : ℝ) : R.subInProof_19 s b ≤ R.T.o.pow ρ := submoduleSystemSubLe_4 fun i => (R.normIdentity_6 hQ hf hp (hs.1 i) _).1

theorem antitoneInProof_9 : Antitone (R.subInProof_19 s) := fun _ _ h =>
  AntitoneIoiTheory.iSupMonoLe _ fun i => R.antitoneInProof_4 hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem evalIffIdentity_12 {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.subInProof_19 (s.evalIff ξ) b = R.subInProof_19 s (b / ξ) := by
  refine congrArg (SubmoduleSystem.Sub.isUnitGtElim s.v) (funext fun i => ?_)
  rw [← R.evalIffIdentity_7 hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']
  rfl

theorem integrableGtCard_2 {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.normLeN (R.subInProof_19 s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.localRank (R.T.inrBound (R.subInProof_19 s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  have pure := fun i b => (R.normIdentity_6 hQ hf hp (hs.1 i) b).1
  have rk := fun i b => (R.normIdentity_6 hQ hf hp (hs.1 i) b).2
  refine integrable_of_le_of_le
    (anti.measurable.sub (antitoneGt_3 (Nat.cast_nonneg _)).measurable).aestronglyMeasurable
    (.of_forall fun b => ?_) (.of_forall fun b => ?_)
    (integrable_finsetSum Finset.univ fun j _ => integrableGtMax (s.x (c j)).norm (s.β (c j)))
    (integrable_finsetSum Finset.univ fun i _ => (integrableGtMax (s.x i).norm (s.β i)).abs)
  · have h := (sumBound_65 (fun i => pure i (b - s.β i)) hc hφ).trans (low b)
    simp only [rk] at h
    simp only [Finset.sum_sub_distrib]
    refine sub_le_sub h (le_of_eq ?_)
    split_ifs <;> simp
  · by_cases hb : b < 0
    · simp only [hb, ite_true]
      exact (sub_nonpos.2 ((high b).trans (cardBound_22 (inrBoundBound (R.normIdentityMem hQ hf hp hs b)
        (R.normIdentityLe hQ hf hp hs b)).1.2.1))).trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · simp only [hb, ite_false, sub_zero]
      exact (high b).trans ((inrBoundLeSum_2 fun i => pure i (b - s.β i)).trans
        (Finset.sum_le_sum fun i _ => (rk i _).le.trans (le_abs_self _)))

theorem antitoneGtInrBound : Antitone fun b => R.T.inrBound (R.subInProof_19 s b) := fun x y h =>
  inrBoundInclusion (R.normIdentityMem hQ hf hp hs y) (R.normIdentityMem hQ hf hp hs x) (R.normIdentityLe hQ hf hp hs x)
    (R.antitoneInProof_9 hQ hf hp hs h)

theorem integrableGtInrBound :
    Integrable fun b => R.T.localRank (R.T.inrBound (R.subInProof_19 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrableGtCard_2 hQ hf hp hs
    (fun x _ h => SubalgebraIsFractionRingCondition.eNNRealToRealMonoLe (inrBoundBound (R.normIdentityMem hQ hf hp hs x) (R.normIdentityLe hQ hf hp hs x)).1.2.1
      (R.antitoneGtInrBound hQ hf hp hs h) zero_le_one) one_pos
    (fun b => inrBoundBound_5 (R.normIdentityMem hQ hf hp hs b) (R.normIdentityLe hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem integrableGtCard {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.normLeN (R.subInProof_19 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrableGtCard_2 hQ hf hp hs
    (fun x _ h => div_le_div_of_nonneg_right
      (SubalgebraIsFractionRingCondition.eNNRealToRealMonoLe (R.normIdentityLe hQ hf hp hs x) (R.antitoneInProof_9 hQ hf hp hs h) hφ.le) hφ.le) hφ
    (fun _ => le_rfl) fun b => inrBoundBound_5 (R.normIdentityMem hQ hf hp hs b) (R.normIdentityLe hQ hf hp hs b) hφ

omit hQ hf hp in
private theorem submoduleSystemMembership_6 : SubmoduleSystem.Sub.isUnitGtElim s.v (fun i => R.T.scale (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ :=
  R.T.toLatticeSystem.submoduleSystemMembership (matrixMulApply_3 hs.2) fun i => hSTendstoMem _ (R.fMembershipMem (hs.1 i))

theorem cardBound_77 {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.normLeN (R.subInProof_19 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s := by
  rw [← R.value s hs]
  refine cardBound_73 (R.submoduleSystemMembership_6 hs) (R.normIdentityMem hQ hf hp hs) (R.normIdentityLe hQ hf hp hs)
    (R.antitoneInProof_9 hQ hf hp hs) (fun b => ?_) hφ (R.integrableGtCard hQ hf hp hs hφ)
  have mem := fun i b => (R.normIdentity_6 hQ hf hp (hs.1 i) b).1.1
  rw [subInProof_19, submoduleSystemIdentity_24 _ _ fun i => mem i _]
  refine AntitoneIoiTheory.iSupMonoLe _ fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, singleEqMul _ _ (mem i _)]
  exact (monotoneInProof _ (R.T.scale_mem_C _ _ (mem i _)) (R.mem _ (hs.1 i))).2 ((R.rangeGt_4 hQ hf hp (hs.1 i)).2.1 _ ⟨_, rfl⟩)

theorem inrBoundBound_4 :
    f s ≤ ∫ b, (R.T.localRank (R.T.inrBound (R.subInProof_19 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have sat := fun b => inrBoundBound (R.normIdentityMem hQ hf hp hs b) (R.normIdentityLe hQ hf hp hs b)
  have mem := fun i b => (R.normIdentity_6 hQ hf hp (hs.1 i) b).1.1
  obtain ⟨n, hn, sup, integralIdentity⟩ := rangeEqCard (fun b => (sat b).1) (R.antitoneGtInrBound hQ hf hp hs)
    (R.integrableGtInrBound hQ hf hp hs)
  rw [← R.value s hs, ← integralIdentity]
  refine SubalgebraIsFractionRingCondition.integralIdentityBound hn (R.submoduleSystemMembership_6 hs) (Finset.sup_le fun i _ => ?_)
  have hU := R.mem _ (hs.1 i)
  have hn' := R.T.scale_mem_C (s.β i) n sup.1
  have le : (R.U (s.x i)).columnImage (fun j => s.v j i) ≤ R.T.scale (s.β i) n := by
    refine scalarColumnImageLeS (mem i) (R.rangeGt_4 hQ hf hp (hs.1 i)) _ hn' fun b => ?_
    have col : (R.mvPolynomialEqLam (s.x i) b).columnImage (fun j => s.v j i) ≤ R.T.inrBound (R.subInProof_19 s (b + s.β i)) := by
      refine le_trans ?_ (sat _).2.1
      simpa only [add_sub_cancel_right, subInProof_19] using
        AntitoneIoiTheory.scalarColumnImageBound_2 s.v (fun i' => R.mvPolynomialEqLam (s.x i') (b + s.β i - s.β i')) i
    refine ((monotoneInProof _ (R.T.map_mem_C _ _ (mem i b)) (sat _).1.1).2 col).trans ?_
    rw [show -b = s.β i + -(b + s.β i) by ring, singleEqMul _ _ (sat _).1.1]
    exact (monotoneInProof _ (R.T.scale_mem_C _ _ (sat _).1.1) sup.1).2 (sup.2.1 _ ⟨_, rfl⟩)
  have mvPolynomialPolynomial_4 := (monotoneInProof (-s.β i) (R.T.map_mem_C _ _ hU) hn').2 le
  rw [← singleEqMul _ _ sup.1, neg_add_cancel, sIdentity sup.1] at mvPolynomialPolynomial_4
  exact (scalarColumnImageIdentity_2 _ _ hU).ge.trans mvPolynomialPolynomial_4
end ClosedSubUZeroData

end ArithmeticProofFramework
