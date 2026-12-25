module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellStabilisers.CellStab
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.SubBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.FrobeniusLimitApproximation.MvPolynomialIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.BinaryForms
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : MatrixZModCondition M} {y : M.F}

def ceilInProof (N : MatrixZModCondition M) (y : M.F) (s : OnePoint (PrimeFieldClosure p)) : M.F := frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 N.up y N.totalDegreeIffEval) s

variable (aevalIdentityEqZero_2 : ∀ a, N.up.rankMeasure {a} = 0) (fix : ceilInProof N y (1 : PrimeFieldClosure p) = y)
include aevalIdentityEqZero_2 fix

theorem stepBoundInProof_2 (j i : ℕ) :
    LocSubmoduleCondition_2 (N.instMulIdentityCard fun a => stabInProof_2 (PrimeFieldClosure p) (-1) (-1) i (coeffFinsuppMeasurableId p j a)) y y (i / (p : ℝ) ^ j) := fun β => by
  obtain ⟨G, -, fn, ge, lt⟩ := N.existsStepStab (Fact.out : p.Prime).ne_zero j
  have compl := fun a => FiniteMassSubmoduleSystem.isComplStep N.topInProof (aevalIdentityEqZero_2 a)
  have nonnegativeLtOne : ∀ l : ℤ, G.valuationStrictBound_2 l = N.totalDegreeIffEval.step (-(l / (p : ℝ) ^ j)) := fun l => by
    refine FiniteMassSubmoduleSystem.aEqB_4 ((lt l).trans_le (iSup₂_le fun b hb => N.totalDegreeIffEval.anti (le_of_lt hb))) ?_
    linarith [FiniteMassSubmoduleSystem.addIdentity_64 (compl (l / (p : ℝ) ^ j)), FiniteMassSubmoduleSystem.addIdentity_64 (ge l ▸ G.isComplLinearMap l)]
  let S : SubAddChooseEqTheory.SubringGenEvalCanData M := ⟨N.up, N.totalDegreeIffEval, y, G, 1 / p ^ j, compl, fun l => by rw [ge, mul_one_div],
    fun l => by rw [nonnegativeLtOne, mul_one_div]⟩
  have fixed : ∀ e, S.DistCondition (1, 1) ((p : ℝ≥0) ^ e) := fun e T => by
    have h := CeilSubOneCeilIntCastTheory.distBound_141 T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y) ((p : ℝ≥0) ^ e • N.totalDegreeIffEval)
      (1 : PrimeFieldClosure p)
    rwa [CeilSubOneCeilIntCastTheory.subfieldOnePointEq, CeilSubOneCeilIntCastTheory.powEqSubfield, one_pow, show frobeniusLimit p _ _ _ = y from fix] at h
  rw [← fn, ← mul_one_div]
  exact S.stepBoundInProof_2 p rfl aevalIdentityEqZero_2 (v := (1, 1)) (by simp) fixed i β

private theorem subfieldGe (D : ℕ) {t : (PrimeFieldClosure p)ˣ} (ht : t ≠ 1) :
    CondSuccCondition ((p : ℝ≥0) ^ D • ceilInProof N y ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p)) (subgroupSub (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, -, fn, ge, lt⟩ := N.existsStepStab hp D
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have step : ∀ (z : M.F) a, ((p : ℝ≥0) ^ D • z).step a = z.step (a / p ^ D) := fun z a => by
    rw [L2Filtration.stepBoundInProof hΛ, NNReal.coe_pow, NNReal.coe_natCast]
  have anti : ∀ (z : M.F) {a a' : ℝ}, a ≤ a' → z.step (a' / p ^ D) ≤ z.step (a / p ^ D) := fun z _ _ h =>
    z.anti (div_le_div_of_nonneg_right h pos.le)
  have ceil : ∀ a : ℝ, (⌈a - 1⌉ : ℝ) ≤ a := fun a => by
    linarith [Int.ceil_lt_add_one (a - 1)]
  set b : M.F := ((p : ℝ≥0) ^ D • y).discretize 1 0 one_pos
  have hStepIdentity_10 : ∀ a, b.step a = y.step (⌈a⌉ / p ^ D) := fun a => by simp [b, step]
  have low : ∀ n, SubAddChooseEqTheory.AntiCondition (fun l : ℤ => b.step l) n (G.instMulIdentityCard (stabInProof_2 (PrimeFieldClosure p) (-1) (-1) n)) := fun n l => by
    simp only [hStepIdentity_10, Int.ceil_intCast, fn]
    rw [Int.cast_sub, Int.cast_natCast, sub_div]
    exact stepBoundInProof_2 aevalIdentityEqZero_2 fix D n _
  have fib : frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 (CeilSubOneCeilIntCastTheory.mvPolynomialInProof_3 G) b (CeilSubOneCeilIntCastTheory.natAbsInProof_2 G)) (t : PrimeFieldClosure p) = subalgebraEndStep (N.tor p D t)⁻¹ b :=
    CeilSubOneCeilIntCastTheory.mvPolynomialIdentity_81 G (fun a => by rw [hStepIdentity_10, hStepIdentity_10, Int.ceil_intCast]) low t.ne_zero
      (fun h => ht (Units.ext h)) (by rw [← map_inv, N.torEqPow, fn, Units.val_inv_eq_inv_val])
  rw [ceilInProof, ← CeilSubOneCeilIntCastTheory.powEqSubfield]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine (CeilSubOneCeilIntCastTheory.stepBoundInProof_16 (a' := CeilSubOneCeilIntCastTheory.mvPolynomialInProof_3 G) (b' := b) (c' := CeilSubOneCeilIntCastTheory.natAbsInProof_2 G) (α := 1) (β := 1) (γ := 0)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ a).trans ?_
    · rw [step, CeilSubOneCeilIntCastTheory.mvPolynomialIdentity_53, ge]
      exact anti _ (ceil r)
    · rw [step, hStepIdentity_10]
      exact anti _ (ceil r)
    · rw [step, CeilSubOneCeilIntCastTheory.natAbsEqSub, lt, sub_zero]
      refine le_iSup₂_of_le (r / p ^ D) ?_ le_rfl
      rw [← neg_div, gt_iff_lt, div_lt_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.ceil_lt_add_one r]
    · rw [fib, stepIdentity_6, subgroupSubEqStep, hStepIdentity_10, step]
      exact SubmoduleSystem.Sub.monotoneLLe _ (anti _ (le_trans (by linarith) (Int.le_ceil _)))
  · refine le_trans ?_ ((CeilSubOneCeilIntCastTheory.stepBoundInProof_16 (a := CeilSubOneCeilIntCastTheory.mvPolynomialInProof_3 G) (b := b) (c := CeilSubOneCeilIntCastTheory.natAbsInProof_2 G) (α := 0) (β := 0) (γ := 1)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ (a - 1)).trans (L2Filtration.anti _ (by linarith)))
    · rw [fib, stepIdentity_6, subgroupSubEqStep, hStepIdentity_10, step]
      exact SubmoduleSystem.Sub.monotoneLLe _ (anti _ (ceil a))
    · rw [step, CeilSubOneCeilIntCastTheory.mvPolynomialIdentity_53, ge, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, hStepIdentity_10, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, CeilSubOneCeilIntCastTheory.natAbsEqSub, lt]
      refine iSup₂_le fun c hc => N.totalDegreeIffEval.anti (le_trans ?_ (le_of_lt hc))
      rw [← neg_div, div_le_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.le_ceil r]

theorem subfieldTor (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    CondSuccCondition (ceilInProof N y ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p)) (subgroupSub (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp := (Fact.out : p.Prime).pos
  rcases eq_or_ne t 1 with rfl | ht
  · rw [map_one, inv_one, map_one, one_smul, Units.val_one, one_pow, fix]
    exact CondSuccCondition.reflImpl y (by positivity)
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have up : ∀ a : ℝ, a * p ^ D / ((p : ℝ≥0) ^ D : ℝ≥0) = a := fun a => by push_cast; field_simp
  have down : ∀ a : ℝ, a - 3 / (p : ℝ) ^ D ≤ (a * p ^ D - 2) / ((p : ℝ≥0) ^ D : ℝ≥0) := fun a => by
    rw [sub_div, up]
    push_cast
    gcongr
    norm_num
  obtain ⟨h₁, h₂⟩ := subfieldGe aevalIdentityEqZero_2 fix D ht
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := h₁ (a * p ^ D)
    rw [subgroupSubEqStep, L2Filtration.stepBoundInProof hΛ, L2Filtration.stepBoundInProof hΛ, up] at this
    exact this.trans (SubmoduleSystem.Sub.monotoneLLe _ (y.anti (down a)))
  · have := h₂ (a * p ^ D)
    rw [subgroupSubEqStep, L2Filtration.stepBoundInProof hΛ, L2Filtration.stepBoundInProof hΛ, up] at this
    exact this.trans (L2Filtration.anti _ (down a))

end ArithmeticProofFramework.PrimePowerModules
