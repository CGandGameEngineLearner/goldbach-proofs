module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.TransIsBigOCeilLtAddOneTheory
open RadialMetricAction

section Lattice
variable {L : Type*} [CompleteRankLattice L]

private theorem natAbsBound_10 (x : L2Filtration L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.truncate a ≤ (x.truncate b).shift δ := fun c => by
  rw [L2Filtration.natAbsEqStep, L2Filtration.stepIdentity, L2Filtration.stepIdentity]
  by_cases low : c - δ ≤ -b
  · rw [ite_eq_left low]; exact le_top
  rw [ite_eq_right low, ite_eq_right (show ¬c ≤ -a by linarith)]
  by_cases high : c ≤ a
  · rw [ite_eq_left high, ite_eq_left (by linarith)]
    exact x.anti (by linarith)
  · rw [ite_eq_right high]; exact bot_le

theorem distLeSub (hm : totalRank L = 1) (x : L2Filtration L) (a b : ℝ≥0) : dist (x.truncate a) (x.truncate b) ≤ |(a : ℝ) - b| := by
  have h₁ := le_abs_self ((a : ℝ) - b)
  have h₂ : (b : ℝ) - a ≤ |(a : ℝ) - b| := abs_sub_comm (b : ℝ) a ▸ le_abs_self _
  simpa [hm] using L2Filtration.distLeMul_4 (abs_nonneg _) (natAbsBound_10 x h₁ h₂) (natAbsBound_10 x h₂ h₁)

theorem existsFilter_2 (a : ℝ≥0) : (0 : L2Filtration L).truncate a = 0 := (L2Filtration.antiInProof.mono a.coe_nonneg).lamIdentity_2

theorem distIdentity_7 (hm : totalRank L = 1) (x : L2Filtration L) : dist x x.shiftByNegFirstMoment = |x.firstMoment| := by
  rw [dist_comm, L2Filtration.shiftByNegFirstMoment, L2Filtration.distIdentity_14 hm, abs_neg]

theorem subZeroLattice (hm : totalRank L = 1) {x : L2Filtration L} {r : ℝ} (h : x.LowStepFtopData r) (hr : 0 ≤ r) :
    |x.firstMoment| ≤ r := by
  have := L2Filtration.subLeDist_2 hm x 0
  rw [L2Filtration.valueEqZero_6, sub_zero] at this
  exact this.trans (h.filterLeB hr hm.le)
end Lattice

section OnePointZModCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {y : M.F} {ρ : ℕ}

theorem lowCeilLe (h : BinaryForms.IsIntegerStepWithin y ρ) (n : ℕ) : BinaryForms.IsIntegerStepWithin (y.truncate n) n := by
  refine .lowLeRfl (fun a => ?_) (L2Filtration.lowIteEqLeft y n)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [L2Filtration.stepIdentity, NNReal.coe_natCast, low, high, ← h.1 a]

theorem lamIdentity_2 (h : BinaryForms.IsIntegerStepWithin y ρ) : y.truncate ρ = y := L2Filtration.LowStepFtopData.lamIdentity_2 h.existsComputableEffectiveCase

theorem inlBoundOnePos {r : ℝ} (h : y.LowStepFtopData r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    BinaryForms.IsIntegerStepWithin ((y.discretize 1 θ one_pos).shift (-θ)) (⌈r⌉₊ + 1) := by
  have step : ∀ a, ((y.discretize 1 θ one_pos).shift (-θ)).step a = y.step (θ + ⌈a⌉) := fun a => by simp
  have hr := Nat.le_ceil r
  refine ⟨fun a => by rw [step, step, Int.ceil_intCast], ?_, ?_⟩
  · rw [step, Int.ceil_neg, Int.floor_natCast]
    refine h.low _ ?_
    push_cast
    linarith [hθ.2]
  · rw [step, Int.ceil_add_one, Int.ceil_natCast]
    refine h.high _ ?_
    push_cast
    linarith [hθ.1]

theorem mapTopMapBot {A : GaussianGeometry K} {y : A.M.F} (h : BinaryForms.IsIntegerStepWithin y ρ) (g : renamingGroup MixedAlphabetIndex) : BinaryForms.IsIntegerStepWithin (A.actFiltration g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (SubmoduleSystem.Hom.appEqTop _),
    (congrArg _ h.2.2).trans (SubmoduleSystem.Hom.appEqBot _)⟩
end OnePointZModCondition

section HyperbolicUniformPointsCondition
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {y z : A.M.F}

theorem matrixIdentity_7 (A : ArithmeticGaussianGeometry) : totalRank (A.M.Sub Unit) = 1 := A.mass

theorem natAbsIdentity_5 (y : A.M.F) (c : ℝ) : d.D (y.shift c) = d.D y := by
  simpa using d.natAbsEqMul_2 1 c y

theorem existsAlgebraMapRange (xEqZero : A.IsFiniteStepGenerated y) (t : ℝ≥0) : ∃ y', A.IsFiniteStepGenerated y' ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 ∧
    ∀ ρ, BinaryForms.IsIntegerStepWithin y ρ → BinaryForms.IsIntegerStepWithin y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.mulIdentity_24 (xEqZero.smul t) one_pos
  refine ⟨((t • y).discretize 1 θ one_pos).shift (-θ), ((xEqZero.smul t).inlBound θ one_pos).natAbsInProof _, ?_, ?_,
    fun ρ h => inlBoundOnePos (h.existsComputableEffectiveCase.smul t) hθ⟩
  · rw [natAbsIdentity_5, ← d.natAbsEqMul_2 t 0 y, L2Filtration.natAbsEqX]
    exact hD
  · have shift := L2Filtration.distIdentity_14 (matrixIdentity_7 A) ((t • y).discretize 1 θ one_pos) (-θ)
    have round := L2Filtration.distLeMul (θ := θ) one_pos (t • y)
    rw [matrixIdentity_7, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).discretize 1 θ one_pos).shift (-θ)) ((t • y).discretize 1 θ one_pos) (t • y), hθ.2]

theorem distBound_29 {ρ : ℕ} (xEqZero : A.IsFiniteStepGenerated y) (hy : BinaryForms.IsIntegerStepWithin y ρ) (a : ℝ≥0) : ∃ y', A.IsFiniteStepGenerated y' ∧ d.D y' ≤ d.D y ∧
    dist y' (y.truncate a).shiftByNegFirstMoment ≤ 2 ∧ BinaryForms.IsIntegerStepWithin y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := matrixIdentity_7 A
  set n := ⌊(a : ℝ)⌋₊
  have hn : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hn' : (a : ℝ) < n + 1 := Nat.lt_floor_add_one _
  set m := (y.truncate n).firstMoment
  have mean : |m| ≤ n := subZeroLattice hm (L2Filtration.lowIteEqLeft y n) (Nat.cast_nonneg n)
  have q₁ : -(n : ℤ) ≤ ⌈-m⌉ := by
    have := Int.le_ceil (-m)
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2])
  have q₂ : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.truncate n).shift (⌈-m⌉ : ℤ), (xEqZero.inlConditionLeDist n).natAbsInProof _, ?_, ?_,
    ((lowCeilLe hy n).natAbsInProof _).lamInProof_2 ?_⟩
  · rw [natAbsIdentity_5]
    exact d.negLeNegIntegralMonoLe xEqZero n
  · have shift : dist ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).shiftByNegFirstMoment ≤ 1 := by
      have e : (y.truncate n).shift (⌈-m⌉ : ℤ) = (y.truncate n).shiftByNegFirstMoment.shift (⌈-m⌉ + m) := by
        rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity]; congr 1; ring
      rw [e, L2Filtration.distIdentity_14 hm, abs_le]
      constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
    have level : dist (y.truncate n).shiftByNegFirstMoment (y.truncate a).shiftByNegFirstMoment ≤ 1 := by
      refine (L2Filtration.distBound_2 hm _ _).trans ((distLeSub hm y n a).trans ?_)
      rw [NNReal.coe_natCast, abs_le]
      constructor <;> linarith
    linarith [dist_triangle ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).shiftByNegFirstMoment (y.truncate a).shiftByNegFirstMoment]
  · have : n + n ≤ ⌈2 * (a : ℝ)⌉₊ := by
      exact_mod_cast (show (n : ℝ) + n ≤ ⌈2 * (a : ℝ)⌉₊ by linarith [Nat.le_ceil (2 * (a : ℝ))])
    omega

theorem logBound_70 {C : ℝ} (hC : 0 ≤ C) (box : d.LogPrimesLogCondition C) {r : ℕ} (hr : 1 ≤ r) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z)
    (hy : BinaryForms.IsIntegerStepWithin y r) (hz : BinaryForms.IsIntegerStepWithin z r) : d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have main := d.logBound_30 (ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv A) box one_pos hr' xEqZero subringInProof_8 (supportMonomialIff.2 hy) (supportMonomialIff.2 hz)
  simp only [d.trivIdentity, div_one] at main
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have := mul_le_mul_of_nonneg_left log (mul_nonneg hC (by linarith : (0 : ℝ) ≤ r))
  linarith
end HyperbolicUniformPointsCondition

end ArithmeticProofFramework.Ultralimits.TransIsBigOCeilLtAddOneTheory
