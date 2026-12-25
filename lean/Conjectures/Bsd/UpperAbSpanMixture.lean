import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1

open MeasureTheory Filter Real
open scoped Topology

noncomputable section

namespace Conjectures.Bsd.UpperAirBudgetV1.RailLift

namespace Farm21Mix

variable {I : Type*} (M : Span I)

private theorem span_le (f g : I → ℝ) {C : ℝ}
    (h : ∀ i, f i ≤ g i ∧ g i - f i ≤ C) : M.eval f ≤ M.eval g := by
  have a := M.pos (g - f) C (fun i => ⟨sub_nonneg.mpr (h i).1, (h i).2⟩)
  rw [map_sub, sub_nonneg] at a
  exact a

private theorem span_const (c : ℝ) : M.eval (fun _ => c) = c * M.mass := by
  rw [Span.mass, ← smul_eq_mul, ← map_smul]
  congr 1
  ext i
  simp

private theorem span_bound {f : I → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) :
    |M.eval f| ≤ c * M.mass := by
  apply abs_le.mpr
  rw [← neg_mul, ← span_const M, ← span_const M]
  constructor
  · exact span_le M _ _ (C := 2 * c) fun i => by
      have := abs_le.mp (h i)
      constructor <;> linarith
  · exact span_le M _ _ (C := 2 * c) fun i => by
      have := abs_le.mp (h i)
      constructor <;> linarith

private lemma intable_c_prob {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
    {f : E → ℝ} (hf : AEStronglyMeasurable f ν) (C : ℝ) (h : ∀ z, |f z| ≤ C) :
    Integrable f ν := by
  exact Integrable.of_bound (μ := ν) hf C (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact h z)

private lemma abs_int_bound_prob {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {f g : E → ℝ} {c : ℝ} (hg : Integrable g ν)
    (h : ∀ z, |f z| ≤ g z) (h' : ∫ z, g z ∂ν ≤ c) :
    |∫ z, f z ∂ν| ≤ c := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall fun z => ?_)).trans h'
  rw [Real.norm_eq_abs]; exact h z

private lemma abs_int_le_prob {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [IsProbabilityMeasure ν] {f : E → ℝ} {c : ℝ} (h : ∀ z, |f z| ≤ c) :
    |∫ z, f z ∂ν| ≤ c := by
  rw [← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le (f := f) (integrable_const (μ := ν) c)
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h z)
  simpa using this

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

private def func (μ : I → Measure E) [∀ i, IsProbabilityMeasure (μ i)] :
    CompactlySupportedContinuousMap E ℝ →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk
    { toFun := fun f => M.eval fun i => ∫ z, f z ∂μ i
      map_add' := by
        intro f g
        rw [← map_add]
        congr 1
        ext i
        exact integral_add f.integrable g.integrable
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply]
        rw [← map_smul]
        congr 1
        ext i
        exact integral_const_mul c f }
    (by
      intro f g h
      refine span_le M _ _ (C := ‖(g - f).toBoundedContinuousFunction‖) fun i => ?_
      constructor
      · exact integral_mono f.integrable g.integrable h
      · rw [← integral_sub g.integrable f.integrable]
        apply le_of_abs_le
        exact abs_int_le_prob (ν := μ i) (f := fun z => (g - f) z)
          (c := ‖(g - f).toBoundedContinuousFunction‖) fun z => by
            have := (g - f).toBoundedContinuousFunction.norm_coe_le_norm z
            simpa [Real.norm_eq_abs] using this)

private noncomputable def mix (μ : I → Measure E) [∀ i, IsProbabilityMeasure (μ i)] : Measure E :=
  RealRMK.rieszMeasure (func M μ)

private theorem finiteMix (μ : I → Measure E) [∀ i, IsProbabilityMeasure (μ i)] :
    IsFiniteMeasure (mix M μ) := by
  constructor
  unfold mix
  rw [isOpen_univ.measure_eq_iSup_isCompact (RealRMK.rieszMeasure (func M μ))]
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := M.mass))
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hk => ?_
  obtain ⟨f, hf, -, hc, h⟩ := exists_continuous_one_zero_of_isCompact hk isClosed_empty (by simp)
  apply (RealRMK.rieszMeasure_le_of_eq_one (func M μ) (f := ⟨f, hc⟩) (fun z => (h z).1) hk
    (fun z hz => hf hz)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [← one_mul M.mass]
  apply le_of_abs_le
  refine span_bound M (f := fun i => ∫ z, f z ∂μ i) (c := 1) fun i => ?_
  exact abs_int_le_prob (ν := μ i) (f := fun z => f z) (c := 1) fun z => by
    have hz := h z
    rw [abs_of_nonneg hz.1]
    exact hz.2

private theorem mixture (μ : I → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (K : ℝ)
    (hi : ∀ i, Integrable (fun z => ‖z‖) (μ i))
    (hk : ∀ i, ∫ z, ‖z‖ ∂μ i ≤ K) :
    ∃ ν : Measure E, IsFiniteMeasure ν ∧
      ∀ (f : E → ℝ), Continuous f → ∀ {C : ℝ}, (∀ z, |f z| ≤ C) →
        ∫ z, f z ∂ν = M.eval (fun i => ∫ z, f z ∂μ i) := by
  letI : IsFiniteMeasure (mix M μ) := finiteMix M μ
  refine ⟨mix M μ, inferInstance, ?_⟩
  intro f hf C hc
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  let g (n : ℕ) : CompactlySupportedContinuousMap E ℝ :=
    ⟨⟨fun z => f z * max 0 (1 - ‖z‖ / (n + 1)), by fun_prop⟩, by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (n + 1 : ℝ))
      intro z hz
      change f z * max 0 (1 - ‖z‖ / ((n : ℝ) + 1)) ≠ 0 at hz
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! h
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      have hle : 1 - ‖z‖ / ((n : ℝ) + 1) ≤ 0 := by
        rw [sub_nonpos]
        exact (one_le_div hpos).mpr (by linarith)
      rw [max_eq_left hle, mul_zero] at hz
      exact hz rfl⟩
  have zero (c : ℝ) : Tendsto (fun n : ℕ => c / (n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun n => ∫ z, g n z ∂mix M μ) atTop (𝓝 (∫ z, f z ∂mix M μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun _ => (g _).continuous.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      refine Eventually.of_forall fun z => ?_
      change ‖f z * max 0 (1 - ‖z‖ / ((n : ℝ) + 1))‖ ≤ C
      have hmax : max 0 (1 - ‖z‖ / ((n : ℝ) + 1)) ≤ 1 := by
        apply max_le (by norm_num)
        have hnn : 0 ≤ ‖z‖ / ((n : ℝ) + 1) := by positivity
        linarith
      have h1 : |max 0 (1 - ‖z‖ / ((n : ℝ) + 1))| = max 0 (1 - ‖z‖ / ((n : ℝ) + 1)) :=
        abs_of_nonneg (le_max_left _ _)
      rw [norm_eq_abs, abs_mul, h1]
      calc |f z| * max 0 (1 - ‖z‖ / ((n : ℝ) + 1))
          ≤ C * 1 := mul_le_mul (hc z) hmax (le_max_left _ _) hC
        _ = C := mul_one C
    · refine Eventually.of_forall fun z => ?_
      have h0 : Tendsto (fun n : ℕ => ‖z‖ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using zero ‖z‖
      have h1 : Tendsto (fun n : ℕ => 1 - ‖z‖ / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have hz : Tendsto (fun n : ℕ => max 0 (1 - ‖z‖ / ((n : ℝ) + 1))) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (0 : ℝ))).max h1
      have := hz.const_mul (f z)
      change Tendsto (fun n : ℕ => f z * max 0 (1 - ‖z‖ / ((n : ℝ) + 1))) atTop (𝓝 (f z))
      simpa using this
  have ha := (ht.sub_const (M.eval (fun i => ∫ z, f z ∂μ i))).abs
  have b := ((zero C).mul_const K).mul_const M.mass
  rw [zero_mul, zero_mul] at b
  suffices h : |(∫ z, f z ∂mix M μ) - M.eval (fun i => ∫ z, f z ∂μ i)| ≤ 0 by
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  refine le_of_tendsto_of_tendsto' ha b fun n => ?_
  rw [mix, RealRMK.integral_rieszMeasure]
  change |M.eval _ - M.eval _| ≤ _
  rw [← map_sub]
  refine span_bound M (f := fun i => (∫ z, g n z ∂μ i) - ∫ z, f z ∂μ i)
    (c := C / ((n : ℝ) + 1) * K) fun i => ?_
  rw [← integral_sub (g n).integrable
    (intable_c_prob (ν := μ i) hf.aestronglyMeasurable C hc)]
  apply abs_int_bound_prob (ν := μ i)
    (g := fun z => C / ((n : ℝ) + 1) * ‖z‖) ((hi i).const_mul _)
  · intro z
    change |f z * max 0 (1 - ‖z‖ / ((n : ℝ) + 1)) - f z| ≤ _
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    have hmax_le : max 0 (1 - ‖z‖ / ((n : ℝ) + 1)) ≤ 1 := by
      apply max_le (by norm_num)
      have hnn : 0 ≤ ‖z‖ / ((n : ℝ) + 1) := by positivity
      linarith
    have hmax_nn : 0 ≤ max 0 (1 - ‖z‖ / ((n : ℝ) + 1)) := le_max_left _ _
    have hdiff : |max 0 (1 - ‖z‖ / ((n : ℝ) + 1)) - 1| ≤ ‖z‖ / ((n : ℝ) + 1) := by
      rw [abs_le]
      constructor
      · have h1 : 1 - ‖z‖ / ((n : ℝ) + 1) ≤ max 0 (1 - ‖z‖ / ((n : ℝ) + 1)) := le_max_right _ _
        linarith
      · have h1 : max 0 (1 - ‖z‖ / ((n : ℝ) + 1)) ≤ 1 := hmax_le
        have h2 : 0 ≤ ‖z‖ / ((n : ℝ) + 1) := by positivity
        linarith
    calc |f z * max 0 (1 - ‖z‖ / ((n : ℝ) + 1)) - f z|
        = |f z| * |max 0 (1 - ‖z‖ / ((n : ℝ) + 1)) - 1| := by
          rw [← abs_mul]
          congr 1
          ring
      _ ≤ C * (‖z‖ / ((n : ℝ) + 1)) := by
          exact mul_le_mul (hc z) hdiff (abs_nonneg _) hC
      _ = C / ((n : ℝ) + 1) * ‖z‖ := by
          field_simp
  · rw [integral_const_mul]
    rw [div_eq_mul_inv]
    have hmul : C * (∫ z, ‖z‖ ∂μ i) * ((n : ℝ) + 1)⁻¹ ≤ C * K * ((n : ℝ) + 1)⁻¹ := by
      have h1 : C * (∫ z, ‖z‖ ∂μ i) ≤ C * K :=
        mul_le_mul_of_nonneg_left (hk i) hC
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith [hmul]

end Farm21Mix

end Conjectures.Bsd.UpperAirBudgetV1.RailLift

theorem Conjectures.Bsd.UpperAbSpanMixture :
    (Conjectures.Bsd.UpperAirBudgetV1.RailLift.AbSpanMixture) := by
  intro I M E _ _ _ _ μ _ K hi hk
  exact Conjectures.Bsd.UpperAirBudgetV1.RailLift.Farm21Mix.mixture M μ K hi hk
