module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellStabilisers.CellStab
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellStabilisers.IteratedPreimage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellStabilisers.Closed

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace MatrixZModCondition
variable (m : MatrixZModCondition M)
def twoNeZeroSub (k : ℕ) : SubalgebraEndIdemSupportIdentityData_2 M := (m.existsStepStab two_ne_zero k).choose
def stabInProof_16 (k : ℕ) (φ : mvPolynomialMatrix M) : mvPolynomialMatrix M := ((m.twoNeZeroSub k).existsSpanUniv fun i => (m.twoNeZeroSub k).π i * φ).choose
def subInProof_117 (k : ℕ) (S : M.Sub Unit) : M.Sub Unit := ⨆ i, (S ⊓ (m.twoNeZeroSub k).oneLeFinrank i).subInProof_3 ((m.twoNeZeroSub k).π i)
def StabStepCondition (φ φ₀ : mvPolynomialMatrix M) : Prop :=
  (∀ a, Stab φ (m.up.step a)) ∧ Tendsto (fun k => FiniteMassSubmoduleSystem.finrankLeMinpoly (m.stabInProof_16 k φ - φ₀)) atTop (𝓝 0)
def TendstoStepCondition (x x₀ : M.F) : Prop :=
  ∀ a, Tendsto (fun k => RealValuedLattice.rankDistance (m.subInProof_117 k (x.step a)) (x₀.step a)) atTop (𝓝 0)

variable {m} {φ ψ φ₀ matrixInProof_953 : mvPolynomialMatrix M} {x y x₀ y₀ : M.F} {S T : M.Sub Unit} {k : ℕ} {c : ℝ}

private theorem twoNeZeroStepEq (m : MatrixZModCondition M) (k : ℕ) (i : ℤ) : (m.twoNeZeroSub k).π i = m.degreeOfEqMinpoly 2 k i :=
  (m.existsStepStab two_ne_zero k).choose_spec.1 i
private theorem stepIdentity_69 (m : MatrixZModCondition M) (k : ℕ) (i : ℤ) : (m.twoNeZeroSub k).oneLeFinrank i = m.up.step (i / 2 ^ k) := by
  simpa [twoNeZeroSub] using (m.existsStepStab two_ne_zero k).choose_spec.2.2.1 i
private theorem stepBoundInProof_59 (m : MatrixZModCondition M) (k : ℕ) (i : ℤ) : (m.twoNeZeroSub k).valuationStrictBound_2 i ≤ m.totalDegreeIffEval.step (-(i / 2 ^ k)) := by
  have lt : (m.twoNeZeroSub k).valuationStrictBound_2 i = _ := (m.existsStepStab two_ne_zero k).choose_spec.2.2.2 i
  exact lt.trans_le (iSup₂_le fun b hb => m.totalDegreeIffEval.anti (by simpa using hb.le))
private theorem stabInProof_8 (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) : Stab φ ((m.twoNeZeroSub k).oneLeFinrank i) :=
  stepIdentity_69 m k i ▸ h _
private theorem stabInProof_23 (h : m.MeasurableSetCellCondition S) (k : ℕ) (i : ℤ) : Stab ((m.twoNeZeroSub k).π i) S := twoNeZeroStepEq m k i ▸ stabInProof h _
private theorem subEq_3 (m : MatrixZModCondition M) (k : ℕ) (φ : mvPolynomialMatrix M) : m.stabInProof_16 k φ = IciIciInterIioTheory.stabInProof_16 (m.twoNeZeroSub k) φ := rfl
private theorem stabEq_3 (m : MatrixZModCondition M) (k : ℕ) (S : M.Sub Unit) : m.subInProof_117 k S = IciIciInterIioTheory.subInProof_117 (m.twoNeZeroSub k) S := rfl

theorem iSupMonoSubmoduleSystemLe_3 (h : S ≤ T) : m.subInProof_117 k S ≤ m.subInProof_117 k T := IciIciInterIioTheory.iSupMonoSubmoduleSystemLe_3 (m.twoNeZeroSub k) h
theorem monoMonotoneEq (S : M.Sub Unit) : FiniteMassSubmoduleSystem.rank (m.subInProof_117 k S) = FiniteMassSubmoduleSystem.rank S := IciIciInterIioTheory.monoMonotoneEq (m.twoNeZeroSub k) S
theorem sIdentity_36 (h : m.MeasurableSetCellCondition S) : m.subInProof_117 k S = S := IciIciInterIioTheory.sIdentity_36 (stabInProof_23 h k)
theorem mulIdentity_320 (h : ∀ a, Stab φ (m.up.step a)) (h' : ∀ a, Stab ψ (m.up.step a)) :
    m.stabInProof_16 k (φ * ψ) = m.stabInProof_16 k φ * m.stabInProof_16 k ψ := IciIciInterIioTheory.mulIdentity_320 (stabInProof_8 h k) (stabInProof_8 h' k)
theorem subIdentityISupMonoLe (h : ∀ a, Stab φ (m.up.step a)) (S : M.Sub Unit) :
    (m.subInProof_117 k S).subInProof_3 (m.stabInProof_16 k φ) ≤ m.subInProof_117 k (S.subInProof_3 φ) := IciIciInterIioTheory.subIdentityISupMonoLe (stabInProof_8 h k) S

theorem StabStepCondition.ackMembership : m.StabStepCondition 1 1 :=
  ⟨fun _ => Stab.ackMembership _, by simp [subEq_3, IciIciInterIioTheory.oneIdentity_63, FiniteMassSubmoduleSystem.iffSubIffSub_2.2 rfl]⟩

private theorem StabStepCondition.aevalIff : m.StabStepCondition 0 0 :=
  ⟨fun _ => Stab.aevalIff _, by simp [subEq_3, IciIciInterIioTheory.stabEqZero, FiniteMassSubmoduleSystem.iffSubIffSub_2.2 rfl]⟩

theorem StabStepCondition.mul (h : m.StabStepCondition φ φ₀) (h' : m.StabStepCondition ψ matrixInProof_953) : m.StabStepCondition (φ * ψ) (φ₀ * matrixInProof_953) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  have split : m.stabInProof_16 k φ * m.stabInProof_16 k ψ - φ₀ * matrixInProof_953 = (m.stabInProof_16 k φ - φ₀) * m.stabInProof_16 k ψ + φ₀ * (m.stabInProof_16 k ψ - matrixInProof_953) := by
    noncomm_ring
  rw [mulIdentity_320 h.1 h'.1, split]
  exact (FiniteMassSubmoduleSystem.addLeS _ _).trans (add_le_add (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).1 (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).2)

private theorem StabStepCondition.add (h : m.StabStepCondition φ φ₀) (h' : m.StabStepCondition ψ matrixInProof_953) : m.StabStepCondition (φ + ψ) (φ₀ + matrixInProof_953) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), squeeze_zero (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [subEq_3, IciIciInterIioTheory.addIdentity_198, add_sub_add_comm]
  exact FiniteMassSubmoduleSystem.addLeS _ _

private theorem StabStepCondition.smul (c : K) (h : m.StabStepCondition φ φ₀) : m.StabStepCondition (c • φ) (c • φ₀) := by
  refine ⟨fun a => (h.1 a).smul c, squeeze_zero (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) (fun k => ?_) h.2⟩
  rw [subEq_3, IciIciInterIioTheory.smulMulAssocMulSmulCommEq, ← smul_sub]
  exact IciIciInterIioTheory.submoduleSystemSubLe_5 _ _

private theorem StabStepCondition.ecInProof {a a₀ : ℕ → mvPolynomialMatrix M} (h : ∀ n, m.StabStepCondition (a n) (a₀ n)) (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => FiniteMassSubmoduleSystem.finrankLeMinpoly (a n - φ)) atTop (𝓝 0))
    (hTendstoGtSub : Tendsto (fun n => FiniteMassSubmoduleSystem.finrankLeMinpoly (a₀ n - φ₀)) atTop (𝓝 0)) : m.StabStepCondition φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun b hb => .of_forall fun _ => hb.trans_le (FiniteMassSubmoduleSystem.valueNonneg_36 _), fun ε hε => ?_⟩⟩
  have analyticAtEqEval : 0 < ε / 3 := by positivity
  obtain ⟨n, h₁, h₂⟩ := ((lim.eventually_lt_const analyticAtEqEval).and (hTendstoGtSub.eventually_lt_const analyticAtEqEval)).exists
  filter_upwards [(h n).2.eventually_lt_const analyticAtEqEval] with k hk
  have small : FiniteMassSubmoduleSystem.finrankLeMinpoly (m.stabInProof_16 k φ - m.stabInProof_16 k (a n)) ≤ FiniteMassSubmoduleSystem.finrankLeMinpoly (a n - φ) := by
    rw [IciIciInterIioTheory.subIdentity_74, subEq_3, subEq_3, ← IciIciInterIioTheory.subIdentity_81]
    exact IciIciInterIioTheory.transEqLe (stabInProof_8 (fun b => ((h n).1 b).intermediateFieldGt (hφ b)) k)
  linarith [IciIciInterIioTheory.leadBound_2 (m.stabInProof_16 k φ) (m.stabInProof_16 k (a n)) φ₀, IciIciInterIioTheory.leadBound_2 (m.stabInProof_16 k (a n)) (a₀ n) φ₀]

theorem TendstoStepCondition.zeroDivStab (h : m.DifferentiableOnIccCondition x) : m.TendstoStepCondition x x := fun a => by
  simpa only [sIdentity_36 (h a), RealValuedLattice.valueEqZero_30] using tendsto_const_nhds

private theorem stepBoundInProof_47 (h : m.DifferentiableOnIccCondition x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.subInProof_117 k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  refine iSup_le fun i => ?_
  have up : x.step a ⊓ (m.twoNeZeroSub k).oneLeFinrank i ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) := by
    rw [stepIdentity_69, ← e]
    exact L2Filtration.stepBoundInProof_3 _ _ _ _
  have keep := stabInProof_23 (m.topInProof.stepInProof h m.topInProof.constSmul (a + i / 2 ^ k)) k i
  have totalDegreeIffEval := ((m.twoNeZeroSub k).leISupOfLeLe_2 (lt_add_one i)).trans (stepBoundInProof_59 m k _)
  refine (le_inf ((SubmoduleSystem.Sub.monotoneLLe _ up).trans keep) ((submoduleSystemSubLe _ _).trans totalDegreeIffEval)).trans ?_
  refine (L2Filtration.stepBoundInProof_3 _ _ _ _).trans (le_of_eq ?_)
  rw [m.topInProof.xIdentity_4 h]
  congr 1
  push_cast
  ring

private theorem tendstoGtLog_2 (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have cellInProof : Tendsto (fun k : ℕ => a - 1 / 2 ^ k) atTop (𝓝 a) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_sub a
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun j k h => x.anti (by gcongr; norm_num)
  have inf : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (sub_le_self _ (by positivity)))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := (cellInProof.eventually_const_lt hb).exists
    exact iInf_le_of_le k (x.anti hk.le)
  exact inf ▸ CompleteRankLattice.tendstoGtAtTop_6 anti

theorem TendstoStepCondition.limSubConst (h : m.DifferentiableOnIccCondition x₀) (law : x.rankMeasure = x₀.rankMeasure) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) : m.TendstoStepCondition x x₀ := by
  intro a
  have lim := ((tendstoGtLog_2 x₀ a).sub_const (val (x₀.step a))).const_mul 2
  rw [sub_self, mul_zero] at lim
  refine squeeze_zero (fun _ => RealValuedLattice.valueNonneg_8 _ _) (fun k => ?_) lim
  have len : val (m.subInProof_117 k (x.step a)) = val (x₀.step a) :=
    (monoMonotoneEq _).trans (by rw [← FiniteMassSubmoduleSystem.subCardEq, ← L2Filtration.rankMeasure_Ici_eq_val_step, law, L2Filtration.rankMeasure_Ici_eq_val_step])
  have triImpl := RealValuedLattice.relBound_4 (m.subInProof_117 k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [RealValuedLattice.subIdentity_3 (stepBoundInProof_47 h e k a), RealValuedLattice.supCommInfCommEq (x₀.step (a - _)),
    RealValuedLattice.subIdentity_3 (x₀.anti (sub_le_self a (by positivity))), len] at triImpl
  linarith

section stabInProof_30
variable (N : MatrixZModCondition M) (a : ℝ)
private theorem iciIndicator_3 : MeasurableSetRangeCountableCellData ((Set.Ici a).indicator (1 : ℝ → K)) := .indicatorInProof measurableSet_Ici
private theorem iioIndicator : MeasurableSetRangeCountableCellData ((Set.Iio a).indicator (1 : ℝ → K)) := .indicatorInProof measurableSet_Iio

private theorem iciIdentity_9 :
    N.instMulIdentityCard ((Set.Ici a).indicator 1) * N.instMulIdentityCard ((Set.Ici a).indicator 1) = N.instMulIdentityCard ((Set.Ici a).indicator 1) := by
  rw [instMulIdentityCard, ← addIdentityIdentity (iciIndicator_3 a) (iciIndicator_3 a), ← Set.inter_indicator_one, Set.inter_self]

private theorem iciLeStep : integrableGtNorm (1 - N.instMulIdentityCard ((Set.Ici a).indicator 1)) ≤ N.totalDegreeIffEval.step (-a) := by
  have compl : 1 - N.instMulIdentityCard ((Set.Ici a).indicator 1) = N.instMulIdentityCard ((Set.Iio a).indicator 1) := by
    rw [sub_eq_iff_eq_add', instMulIdentityCard, instMulIdentityCard, ← addIdentity_89 (iciIndicator_3 a) (iioIndicator a), ← Set.compl_Ici,
      Set.indicator_self_add_compl, addIdentityEqOne]
  rw [compl, ← N.iicEqStep, neg_neg, ← Set.inter_eq_right.2 (Set.Iio_subset_Iic_self (a := a)),
    Set.inter_indicator_one, instMulIdentityCard, addIdentityIdentity (.indicatorInProof measurableSet_Iic) (iioIndicator a)]
  exact mulBoundInProof_24 _ _

private theorem iciEqStep_3 (ha : N.up.rankMeasure {a} = 0) :
    integrableGtNorm (1 - N.instMulIdentityCard ((Set.Ici a).indicator 1)) = N.totalDegreeIffEval.step (-a) := by
  refine FiniteMassSubmoduleSystem.aEqB_4 (iciLeStep N a) ?_
  have idem : IsCompl (integrableGtNorm _) (integrableGtNorm _) := SubmoduleSystem.Sub.isComplSub (iciIdentity_9 N a)
  have add := FiniteMassSubmoduleSystem.addIdentity_64 idem
  rw [iciEqStep] at add
  linarith [FiniteMassSubmoduleSystem.addIdentity_64 (N.topInProof.isComplLinearMap ha)]
end stabInProof_30

private theorem StabStepCondition.iciIndicator {N N₀ : MatrixZModCondition M} (h : N.DifferentiableOnIccCondition m.up) (up : m.TendstoStepCondition N.up N₀.up) (totalDegreeIffEval : m.TendstoStepCondition N.totalDegreeIffEval N₀.totalDegreeIffEval)
    {a : ℝ} (ha : N₀.up.rankMeasure {a} = 0) :
    m.StabStepCondition (N.instMulIdentityCard ((Set.Ici a).indicator 1)) (N₀.instMulIdentityCard ((Set.Ici a).indicator 1)) := by
  have adjoinLeSubmodule := fun b => stabInProof (h b) ((Set.Ici a).indicator (1 : ℝ → K))
  refine ⟨adjoinLeSubmodule, squeeze_zero (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) (fun k => ?_) (by simpa using (up a).add (totalDegreeIffEval (-a)))⟩
  refine (IciIciInterIioTheory.subLeRel_2 (iciIdentity_9 N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [iciEqStep, ← N.iciEqStep]
    exact (RealValuedLattice.relBound_3 (IciIciInterIioTheory.topIdentityLe (stabInProof_8 adjoinLeSubmodule k)) _).trans (IciIciInterIioTheory.relBound_10 _ _)
  · rw [iciEqStep_3 N₀ a ha, subEq_3, ← IciIciInterIioTheory.oneIdentity_63 (m.twoNeZeroSub k), ← IciIciInterIioTheory.subIdentity_81]
    refine (RealValuedLattice.relBound_3 ?_ _).trans (IciIciInterIioTheory.relBound_10 _ _)
    exact (IciIciInterIioTheory.topIdentityLe (stabInProof_8 (fun b => (Stab.ackMembership _).intermediateFieldGt (adjoinLeSubmodule b)) k)).trans
      (iSupMonoSubmoduleSystemLe_3 (iciLeStep N a))

theorem StabStepCondition.instMulIdentityCard {N N₀ : MatrixZModCondition M} (h : N.DifferentiableOnIccCondition m.up) (up : m.TendstoStepCondition N.up N₀.up) (totalDegreeIffEval : m.TendstoStepCondition N.totalDegreeIffEval N₀.totalDegreeIffEval) (f : ℝ → K) :
    m.StabStepCondition (N.instMulIdentityCard f) (N₀.instMulIdentityCard f) := by
  by_cases hf : MeasurableSetRangeCountableCellData f
  · have closed : IciIciInterIioTheory.ClosedImpl fun f : ℝ → K => m.StabStepCondition (addIdentity_57 N.framePre f) (addIdentity_57 N₀.framePre f) :=
      { one := by simpa only [addIdentityEqOne] using StabStepCondition.ackMembership
        add := fun f g hf hg p q => by simpa only [addIdentity_89 hf hg] using p.add q
        mul := fun f g hf hg p q => by simpa only [addIdentityIdentity hf hg] using p.mul q
        smul := fun c f hf p => by simpa only [cellEq c hf] using p.smul c
        lim := fun f g hf hg p lim => StabStepCondition.ecInProof p (fun b => stabInProof (h b) f)
          (IciIciInterIioTheory.tendstoGtAtTop_27 _ hf hg lim) (IciIciInterIioTheory.tendstoGtAtTop_27 _ hf hg lim) }
    have atoms : {a : ℝ | 0 < N₀.up.rankMeasure {a}}.Countable := Measure.countable_meas_level_set_pos measurable_id
    exact closed.allBorelSpace (atoms.dense_compl ℝ) (fun a ha => StabStepCondition.iciIndicator h up totalDegreeIffEval (by simpa using ha)) hf
  · have zero : ∀ n : MatrixZModCondition M, n.instMulIdentityCard f = 0 := fun n => (valueEqZero_317 n.framePre).choose_spec.2.2.2.2 f hf
    rw [zero, zero]
    exact StabStepCondition.aevalIff

private theorem StabStepCondition.tendstoGt_39 (h : m.StabStepCondition φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => RealValuedLattice.rankDistance (m.subInProof_117 k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => RealValuedLattice.rankDistance (L := M.Sub Unit) ((m.subInProof_117 k S).subInProof_3 (m.stabInProof_16 k φ)) (S₀.subInProof_3 φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => RealValuedLattice.valueNonneg_8 _ _) (fun k => ?_) (by simpa using (h.2.const_mul 2).add hS)
  refine (RealValuedLattice.relBound_4 _ ((m.subInProof_117 k S).subInProof_3 φ₀) _).trans (add_le_add ?_ (IciIciInterIioTheory.subLeCard _ _ _))
  simpa using FiniteMassSubmoduleSystem.subLeCard (m.stabInProof_16 k φ) φ₀ (m.subInProof_117 k S)

theorem TendstoStepCondition.mvPolynomialIdentity {u u₀ : (mvPolynomialMatrix M)ˣ} (h : m.StabStepCondition u.1 u₀.1) (h' : m.StabStepCondition u⁻¹.1 u₀⁻¹.1) (hx : m.TendstoStepCondition x x₀) :
    m.TendstoStepCondition (subgroupSub u • x) (subgroupSub u₀ • x₀) := fun a =>
  (h.tendstoGt_39 (hx a)).congr fun k => by
    rw [subgroupSubEqStep, subgroupSubEqStep, stabEq_3, stabEq_3, subEq_3,
      IciIciInterIioTheory.mulIdentityUnitsEq (stabInProof_8 h.1 k) (stabInProof_8 h'.1 k)]

theorem tendstoGtOfForall (h : m.StabStepCondition φ φ₀) (hx : m.TendstoStepCondition x x₀) (hy : m.TendstoStepCondition y y₀) (s : LocSubmoduleCondition_2 φ x y c) :
    LocSubmoduleCondition_2 φ₀ x₀ y₀ c := fun a =>
  RealValuedLattice.xLeY_2 (h.tendstoGt_39 (hx a)) (hy (a - c))
    (.of_forall fun _ => (subIdentityISupMonoLe h.1 _).trans (iSupMonoSubmoduleSystemLe_3 (s a)))

theorem ofForall_2 (hx : m.TendstoStepCondition x x₀) (hy : m.TendstoStepCondition y y₀) (s : CondSuccCondition x y c) : CondSuccCondition x₀ y₀ c :=
  ⟨fun a => RealValuedLattice.xLeY_2 (hx a) (hy (a - c)) (.of_forall fun _ => iSupMonoSubmoduleSystemLe_3 (s.1 a)),
    fun a => RealValuedLattice.xLeY_2 (hy a) (hx (a - c)) (.of_forall fun _ => iSupMonoSubmoduleSystemLe_3 (s.2 a))⟩
end MatrixZModCondition

end ArithmeticProofFramework.PrimePowerModules
