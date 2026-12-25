module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.GaussianRealSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.MeasureEqProd

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace ArithmeticProofFramework.CongrDistLimUnderTheory

theorem continuousAtGt_2 {d : ℝ} (hd : d ≠ 0) (b : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => gaussianRealReal p.1 p.2) (d, b) := by
  have measurableGtENNReal : ∀ p : ℝ × ℝ, MeasurableSet {z : ℝ | p.2 ≤ p.1 * z} :=
    fun p => measurableSet_le measurable_const (by fun_prop)
  simp only [gaussianRealReal, fun p => (integral_indicator_one (μ := gaussianReal 0 1) (measurableGtENNReal p)).symm]
  refine continuousAt_of_dominated (bound := fun _ => 1) (.of_forall fun p => ?_)
    (.of_forall fun p => .of_forall fun z => ?_) (integrable_const 1) ?_
  · exact aestronglyMeasurable_const.indicator (measurableGtENNReal p)
  · exact (norm_indicator_le_norm_self _ _).trans_eq norm_one
  · have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero (α := NNReal))
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (b / d))] with z hz
    have ne : b ≠ d * z := fun e => hz (by rw [e, mul_div_cancel_left₀ _ hd]; rfl)
    have cont : Continuous fun p : ℝ × ℝ => p.1 * z := by fun_prop
    refine (continuousAt_const (y := {z : ℝ | b ≤ d * z}.indicator 1 z)).congr ?_
    rcases ne.lt_or_gt with lt | gt
    · filter_upwards [continuous_snd.continuousAt.eventually_lt cont.continuousAt lt] with p hp
      simp [lt.le, hp.le]
    · filter_upwards [cont.continuousAt.eventually_lt continuous_snd.continuousAt gt] with p hp
      simp [gt.not_ge, hp.not_ge]

theorem linearCombinationEq {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) : measureInProof_5 p q r = measureInProof_5 p' q' r' := by
  refine measureExtOfCharFunDualEq (measureInProof_9 _ _ _) (measureInProof_9 _ _ _) fun a _ b _ => ?_
  rw [expIdentity_24, expIdentity_24]
  congr 2
  linear_combination a ^ 2 * h₁ + 2 * a * b * h₂ + b ^ 2 * h₃

theorem powIdentity_56 {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (h : B ^ 2 ≤ A * C) :
    √A ^ 2 = A ∧ √A * (B / √A) = B ∧ (B / √A) ^ 2 + √(C - (B / √A) ^ 2) ^ 2 = C := by
  rcases hA.eq_or_lt with rfl | pos
  · have : B = 0 := by simpa using h
    simp [this, hC]
  · have le : (B / √A) ^ 2 ≤ C := by rwa [div_pow, Real.sq_sqrt hA, div_le_iff₀' pos]
    exact ⟨Real.sq_sqrt hA, mul_div_cancel₀ _ (Real.sqrt_pos.2 pos).ne', by
      rw [Real.sq_sqrt (sub_nonneg.2 le), add_sub_cancel]⟩

theorem tendstoGtAtTop_31 {p q r : ℕ → ℝ} {p' q' r' : ℝ} (hp : Tendsto p atTop (𝓝 p'))
    (hq : Tendsto q atTop (𝓝 q')) (hr : Tendsto r atTop (𝓝 r')) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (bound : ∀ z, |f z| ≤ 1) :
    Tendsto (fun k => ∫ z, f z ∂measureInProof_5 (p k) (q k) (r k)) atTop (𝓝 (∫ z, f z ∂measureInProof_5 p' q' r')) := by
  simp only [integralEqGaussianReal _ _ _ hf]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => by fun_prop) (integrable_const 1)
    (fun k => .of_forall fun z => bound _) (.of_forall fun z => (hf.tendsto _).comp ?_)
  exact (hp.mul_const _).prodMk_nhds ((hq.mul_const _).add (hr.mul_const _))

end ArithmeticProofFramework.CongrDistLimUnderTheory
