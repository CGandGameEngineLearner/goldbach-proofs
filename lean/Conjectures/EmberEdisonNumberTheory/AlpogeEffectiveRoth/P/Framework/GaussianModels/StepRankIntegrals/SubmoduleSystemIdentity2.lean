module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.CoordLeWithZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IntegralEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.Isomorphic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.NormIdentity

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

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f)
variable (hQ : PlusAevalIffScaleMoveAddData Q) (hf : ColumnFunctionalAxioms Q f) (hp : ValuationBoundCondition Q f) {x : PartitionPath N}

include hQ in
private theorem submoduleSystemSubMem : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
include hQ in
private theorem infMemMemMem (hx : Q x) (β t : ℝ) : R.subInProof_76 x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.submoduleSystemSubMem hQ) (R.T.scale_mem_C _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))

include hQ hf hp
theorem antitoneInProof_6 (hx : Q x) (β : ℝ) : Antitone (R.subInProof_76 x β) := fun t _ h =>
  le_inf inf_le_left (R.evalIffBound_2 hQ hf hp hx (Real.exp_pos t) (Real.exp_le_exp.2 h) β)
private theorem subConditionRange (hx : Q x) (β : ℝ) : R.T.SubCondition_4 (Set.range (R.subInProof_76 x β)) (R.mvPolynomialEqLam x β) :=
  (ClosedSubmoduleSystem.rangeGtRel (R.infMemMemMem hQ hx β) (R.antitoneInProof_6 hQ hf hp hx β)).1
private theorem atTopClosedMem (hx : Q x) (β : ℝ) : R.mvPolynomialEqLam x β ∈ R.T.C Unit := (R.subConditionRange hQ hf hp hx β).1
private theorem atTopClosedLe (hx : Q x) (β t : ℝ) : R.mvPolynomialEqLam x β ≤ R.subInProof_76 x β t := (R.subConditionRange hQ hf hp hx β).2.1 _ ⟨t, rfl⟩
private theorem atTopGt_5 (hx : Q x) (β φ : ℝ) :
    R.T.toMeasuredSubmoduleSystem.CondSuccCondition atTop (R.subInProof_76 x β) fun _ => R.T.subInProof φ (R.mvPolynomialEqLam x β) :=
  (ClosedSubmoduleSystem.rangeGtRel (R.infMemMemMem hQ hx β) (R.antitoneInProof_6 hQ hf hp hx β)).2 φ
private theorem normIdentity_52 (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.normLeN (R.mvPolynomialEqLam x β) φ = φ * gaussianRealReal x.norm β := by
  refine tendsto_nhds_unique
    (ClosedSubmoduleSystem.tendstoGt_23 (R.atTopClosedMem hQ hf hp hx β) (R.atTopClosedLe hQ hf hp hx β) (R.atTopGt_5 hQ hf hp hx β φ))
    (((tendstoGtAtTop_50 x.norm β hφ).comp Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [subInProof_76, R.normIdentity_23 hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ, (hQ.plus hx).evalIffEqNorm (Real.exp_pos t),
    Function.comp_apply]
theorem normIdentity_6 (hx : Q x) (β : ℝ) :
    R.T.IsPure (R.mvPolynomialEqLam x β) ∧ R.T.localRank (R.mvPolynomialEqLam x β) = gaussianRealReal x.norm β := by
  have rk : R.T.localRank (R.mvPolynomialEqLam x β) = gaussianRealReal x.norm β := (R.normIdentity_52 hQ hf hp hx β zero_le_one).trans (one_mul _)
  have ho : R.mvPolynomialEqLam x β ≤ R.T.o.pow Unit := (R.atTopClosedLe hQ hf hp hx β 0).trans (inf_le_left.trans (SubmoduleSystem.Sub.nIdentity _).ge)
  exact ⟨(ClosedSubmoduleSystem.mulIdentity_63 (R.atTopClosedMem hQ hf hp hx β) ho).2 fun φ hφ => rk ▸ R.normIdentity_52 hQ hf hp hx β hφ, rk⟩
theorem antitoneInProof_4 (hx : Q x) : Antitone (R.mvPolynomialEqLam x) := fun β β' h => by
  refine (R.subConditionRange hQ hf hp hx β).2.2 _ (R.atTopClosedMem hQ hf hp hx β') ?_
  rintro _ ⟨t, rfl⟩
  exact (R.atTopClosedLe hQ hf hp hx β' t).trans (inf_le_inf_left _ (ClosedSubmoduleSystem.subAddCancelSubNonnegLe
    (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t)))))
set_option linter.unusedVariables false in
theorem evalIffIdentity_7 (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.mvPolynomialEqLam (x.dilate ξ) (ξ * β) = R.mvPolynomialEqLam x β := by
  have e : R.subInProof_76 (x.dilate ξ) (ξ * β) = R.subInProof_76 x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [subInProof_76, Function.comp_apply, Real.exp_add, Real.exp_log hξ, PartitionPath.evalIffIdentity, mul_assoc]
  rw [mvPolynomialEqLam, mvPolynomialEqLam, e, (add_right_surjective _).range_comp]
theorem aevalIffEqBot_2 (β : ℝ) : R.mvPolynomialEqLam PartitionPath.zero β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨pure, rk⟩ := R.normIdentity_6 hQ hf hp hQ.zero β
  rw [(hQ.plus hQ.zero).normIff_4.2 rfl, integrableConstLe] at rk
  split_ifs with h
  · rw [ite_eq_left h] at rk
    refine (pure.sIdentity_3 ClosedSubmoduleSystem.cardIdentity_5.1 pure.2.1 ?_).trans (SubmoduleSystem.Sub.nIdentity _)
    rw [ClosedSubmoduleSystem.cardIdentity_5.2, rk, Fintype.card_unit, Nat.cast_one]
  · rw [ite_eq_right h] at rk
    exact (ClosedSubmoduleSystem.subEqZero_3.1.sIdentity_3 pure bot_le (rk.trans ClosedSubmoduleSystem.subEqZero_3.2.symm).le).symm
theorem rangeGt_4 (hx : Q x) : R.T.SubSubConditionCondition (Set.range fun β => R.T.scale (-β) (R.mvPolynomialEqLam x β)) (R.U x) := by
  have hC := R.mem x hx
  have rk := fun β => (R.normIdentity_6 hQ hf hp hx β).2
  obtain ⟨n, hn, sup, integralIdentity⟩ := ClosedSubmoduleSystem.rangeEqCard (fun β => (R.normIdentity_6 hQ hf hp hx β).1)
    (R.antitoneInProof_4 hQ hf hp hx) (by simpa only [rk, Fintype.card_unit, Nat.cast_one] using integrableGtSub_2 _)
  simp only [rk, Fintype.card_unit, Nat.cast_one, integralEqZero_3] at integralIdentity
  obtain ⟨-, -, hScale_7⟩ := R.integralIdentityIdentity_13 hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hx
  have le : n ≤ R.U x := sup.2.2 _ hC <| by
    rintro _ ⟨β, rfl⟩
    have h : R.mvPolynomialEqLam x β ≤ R.T.scale β (R.U x) := by
      simpa only [Real.exp_zero, one_mul, PartitionPath.evalIffEqX] using (R.atTopClosedLe hQ hf hp hx β 0).trans inf_le_right
    have := (ClosedSubmoduleSystem.monotoneInProof (-β) (R.atTopClosedMem hQ hf hp hx β) (R.T.scale_mem_C _ _ hC)).2 h
    rwa [← ClosedSubmoduleSystem.singleEqMul _ _ hC, neg_add_cancel, ClosedSubmoduleSystem.sIdentity hC] at this
  exact ClosedSubmoduleSystem.sIdentity_17 hn (R.fMembershipMem hx) le (hScale_7.trans integralIdentity.symm).le ▸ sup
theorem appEqMove (a : R.T.Action (renamingGroup N)) (ha : ∀ (g : renamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : renamingGroup N) (hx : Q x) (β : ℝ) : a.app g (R.mvPolynomialEqLam x β) = R.mvPolynomialEqLam (x.move g.1) β := by
  have e : ∀ t, a.app g (R.subInProof_76 x β t) = R.subInProof_76 (x.move g.1) β t := fun t => by
    have hs := hQ.scale hx (Real.exp_pos t)
    have ho := a.o g Unit
    rw [SubmoduleSystem.Sub.nIdentity] at ho
    rw [subInProof_76, a.degreeOfLeN g (R.submoduleSystemSubMem hQ) (R.T.scale_mem_C _ _ (R.mem _ hs)), ho, a.scale g _ _ (R.mem _ hs), ha g _ hs,
      PartitionPath.evalIffEqMove, subInProof_76]
  have := a.appInProof_3 g (Set.forall_mem_range.2 (R.infMemMemMem hQ hx β)) (R.subConditionRange hQ hf hp hx β)
  rw [← Set.range_comp, show a.app g ∘ R.subInProof_76 x β = _ from funext e] at this
  exact this.isomorphicImpl (R.subConditionRange hQ hf hp (hQ.move hx g.2) β)
private theorem tendstoGtSubmoduleSystem {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → PartitionPath N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.normLeN (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.subInProof_76 (y i) (b i) t) φ) atTop
      (𝓝 (R.T.normLeN (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.mvPolynomialEqLam (y i) (b i)) φ)) :=
  ClosedSubmoduleSystem.tendstoGt_23 (ClosedSubmoduleSystem.submoduleSystemMembership_2 v fun i => R.atTopClosedMem hQ hf hp (hy i) _)
    (fun t => Finset.sup_mono_fun fun i _ => SubmoduleSystem.Sub.scalarColumnImageInclusion _ (R.atTopClosedLe hQ hf hp (hy i) _ t))
    (ClosedSubmoduleSystem.submoduleSystemGt_2 v fun i => R.atTopGt_5 hQ hf hp (hy i) _ φ)
set_option linter.unusedVariables false in
theorem submoduleSystemIdentity_9 {infinitePlaceInProof : Type} (x x' : infinitePlaceInProof → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.zero ∧ x' a = PartitionPath.zero) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → GaussianRealCondition v → f ⟨v, fun i => (x' (a i)).dilate (ξ i), fun i => c * β i⟩ =
        c * f ⟨v, fun i => (x (a i)).dilate (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.normLeN (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.mvPolynomialEqLam (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.normLeN (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.mvPolynomialEqLam (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  refine tendsto_nhds_unique (R.tendstoGtSubmoduleSystem hQ hf hp v (fun i => hx' (a i)) _ _)
    (((R.tendstoGtSubmoduleSystem hQ hf hp v (fun i => hx (a i)) _ _).const_mul c).congr fun t => ?_)
  let y (x : infinitePlaceInProof → PartitionPath N) (p : infinitePlaceInProof × Set.Ioi (0 : ℝ)) : PartitionPath N := (x p.1).dilate p.2
  let U (p : (infinitePlaceInProof × Set.Ioi (0 : ℝ)) × ℝ) := R.T.scale p.2 (R.U (y x p.1))
  let U' (p : (infinitePlaceInProof × Set.Ioi (0 : ℝ)) × ℝ) := R.T.scale (c * p.2) (R.U (y x' p.1))
  have hy : ∀ p, Q (y x p) := fun p => hQ.scale (hx _) p.2.2
  have hy' : ∀ p, Q (y x' p) := fun p => hQ.scale (hx' _) p.2.2
  let p₀ : infinitePlaceInProof × Set.Ioi (0 : ℝ) := (a₀, ⟨1, one_pos⟩)
  have z : y x p₀ = PartitionPath.zero ∧ y x' p₀ = PartitionPath.zero := by simp only [y, p₀, PartitionPath.evalIffEqX, h₀, h₀', and_self]
  have ho := R.submoduleSystemSubMem hQ
  obtain ⟨B, hB⟩ := GenDirectSumSubmodulesMatrixSubCases.evalIdentity_21.{0} (R := ℤ) (p₀, φ) ρ
  obtain ⟨E, hE⟩ := GenDirectSumSubmodulesMatrixSubCases.subEqSubmoduleSystem_4.{0} v (fun i => (GenDirectSumSubmodulesMatrixSubCases.gen (p₀, 0)).elimFromRows 1
    (.gen ((a i, ⟨Real.exp t, Real.exp_pos t⟩), Real.exp t * b i))) B
  have key := (GenDirectSumSubmodulesMatrixSubCases.integralIdentityIdentity_7 R.T.toLatticeSystem R.T.toLatticeSystem U U' (fun p => ClosedSubmoduleSystem.hSTendstoMem _ (R.fMembershipMem (hy _)))
    (fun p => ClosedSubmoduleSystem.hSTendstoMem _ (R.fMembershipMem (hy' _))) ⟨c, hc.le⟩
    (fun v α hvImpl => R.integralIdentityIdentity_24 hQ (y x) (y x') hy hy' ⟨p₀, z⟩ c
      (fun v a β hvImpl => e v (fun i => (a i).1) (fun i => (a i).2) β (fun i => (a i).2.2) hvImpl) hc v hvImpl
      (fun i => (α i).1) fun i => (α i).2) E B).2
  simp only [hE, hB, GenDirectSumSubmodulesMatrixSubCases.eval, MeasuredSubmoduleSystem.relIdentity, U, U', z.1, z.2, R.U_zero, mul_zero, ClosedSubmoduleSystem.sIdentity ho,
    SubmoduleSystem.Sub.comapIffValuation_4, ← ClosedSubmoduleSystem.univIdentitySupIdentityEq _ ho, mul_left_comm c] at key
  simp only [ClosedSubmoduleSystem.normLeN, subInProof_76]
  rw [key, ENNReal.toReal_mul]
  rfl
end ClosedSubUZeroData

end ArithmeticProofFramework
