module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.GaussianRealSub
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.MeasureExtOfIciEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IntegrableOnIoi

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.SubmoduleZModCondition_7
open RadialMetricAction

private theorem integrableGtGaussianReal (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem maxIdentity_54 (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = gaussianPositivePart d ϑ := by
  have sym : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [gaussianPositivePart, ← sym, integral_map (by fun_prop) (by fun_prop), sym]
  simp only [mul_neg, neg_neg]

theorem ioiEqPow_3 (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (gaussianPositivePart d ϑ + gaussianPositivePart d ϑ) = d ^ 2 := by
  have anti : Antitone (gaussianPositivePart d) := fun ϑ sumSubtypeAddSumSubtype h =>
    integral_mono (IntegrableConstIsFiniteMeasureTheory.integrableGtVolume (integrableGtGaussianReal d) _) (IntegrableConstIsFiniteMeasureTheory.integrableGtVolume (integrableGtGaussianReal d) _)
      fun z => max_le_max_right 0 (sub_le_sub_left h _)
  have int := integrableOnIoi_3 anti (valueNonneg_126 d) fun _ => le_rfl
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have sq := (IntegrableConstIsFiniteMeasureTheory.integrableEqIoi (by fun_prop) (integrableGtGaussianReal d)
    (by simp only [maxIdentity_54]; exact int.add int)).2
  simp only [maxIdentity_54, mul_pow, integral_const_mul, second, mul_one] at sq
  exact sq.symm

variable {L : Type*} [CompleteRankLattice L]

theorem maxIdentity_18 (y : L2Filtration L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂ L2Filtration.jointRankMeasure y 0 = ∫ a, max (a - ϑ) 0 ∂y.rankMeasure := by
  have e := L2Filtration.measureIdentity_13 1 0 y y
  rw [L2Filtration.evalIffEqX, L2Filtration.evalIffEqConst, ← L2Filtration.constIdentity_2] at e
  rw [e, L2Filtration.rankMeasure, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp

theorem gaussianRealIdentity_5 {y : L2Filtration L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.rankMeasure = gaussianPositivePart d ϑ) :
    y.rankMeasure = (gaussianReal 0 1).map fun z => d * z := by
  refine IntegrableConstIsFiniteMeasureTheory.measureExtOfIciEq_2 ((L2Filtration.memLpInProof y).integrable one_le_two)
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (integrableGtGaussianReal d)) fun ϑ => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), gaussianPositivePart]

theorem gaussianRealIdentity_3 (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = gaussianRealReal d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem gaussianRealEqZero {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b)]
  exact Set.Subsingleton.measure_zero (Set.subsingleton_singleton.preimage (mul_right_injective₀ hd)) _

theorem yIdentity_17 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {x y : X} {ξ : ℝ≥0}
    (hn : radius y = ξ * radius x) (hd : dist y x = |(ξ : ℝ) - 1| * radius x) : y = ξ • x := by
  have prod := integrableOnEqIoi y x
  have sq := integrableOnEqIoi y (ξ • x)
  rw [hd, mul_pow, sq_abs, hn] at prod
  rw [matrixIdentity_2, valuationIdentity_3, hn] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination sq - ξ * prod))

end ArithmeticProofFramework.SubmoduleZModCondition_7
