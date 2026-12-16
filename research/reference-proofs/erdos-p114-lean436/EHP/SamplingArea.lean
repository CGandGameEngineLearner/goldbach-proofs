module

public import EHP.SamplingDensity

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal

namespace EHP

theorem measurable_samplingDirection (f : ℂ → ℂ) (hf : Measurable f) (k j : ℕ) :
    Measurable (samplingDirection f k j) := by
  unfold samplingDirection projectiveArgument
  exact ((measurable_const.sub (Real.continuous_arctan.measurable.comp
    ((Complex.measurable_im.comp hf).div (Complex.measurable_re.comp hf)))).add
    measurable_const).div_const _

theorem measurable_sampling_jacobian (p : ℂ[X]) (k j : ℕ) :
    Measurable (fun z : ℂ =>
      (samplingPlaneDerivative k (samplingDirection p.eval k j z) z
        (p.derivative.eval z/p.eval z)).det) := by
  simp_rw [samplingPlaneDerivative_det]
  have hθ := measurable_samplingDirection p.eval p.continuous.measurable k j
  have hv : Measurable (fun z : ℂ => p.derivative.eval z/p.eval z) := by fun_prop
  exact ((Complex.measurable_im.comp
    ((Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp hθ).mul_const Complex.I)).mul hv)).neg).div_const _

theorem sampling_branch_area (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k j : ℕ) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ y : ℂ, planeFiberCount (samplingPlaneMap p.eval k j)
      (S \ {z : ℂ | (p.eval z).re = 0}) y) =
      ∫⁻ z in S, ENNReal.ofReal |(samplingPlaneDerivative k
        (samplingDirection p.eval k j z) z (p.derivative.eval z/p.eval z)).det| := by
  let C : Set ℂ := {z | (p.eval z).re = 0}
  have hC : MeasurableSet C := (Complex.continuous_re.comp p.continuous).measurable
    (measurableSet_singleton 0)
  have hnC : volume C = 0 := polynomial_inverse_imaginary_line_volume_zero p hn
  have he : S \ C =ᵐ[volume] S := by
    filter_upwards [compl_mem_ae_iff.mpr hnC] with z hz
    simp only [Set.mem_sdiff]
    simp only [Set.mem_compl_iff] at hz
    simp [hz]
  rw [plane_area_formula (samplingPlaneMap p.eval k j)
    (fun z => samplingPlaneDerivative k (samplingDirection p.eval k j z) z
      (p.derivative.eval z/p.eval z)) (S \ C) (hS.diff hC)
    (measurable_sampling_jacobian p k j)
    (fun z hz => samplingPlaneMap_hasStrictFDerivAt (p.hasStrictDerivAt z) hz.2 k j),
    Measure.restrict_congr_set he]

theorem sampling_branch_count_aemeasurable (p : ℂ[X]) (k j : ℕ)
    (S : Set ℂ) (hS : MeasurableSet S) :
    AEMeasurable (planeFiberCount (samplingPlaneMap p.eval k j)
      (S \ {z : ℂ | (p.eval z).re = 0})) volume := by
  have hC : MeasurableSet {z : ℂ | (p.eval z).re = 0} :=
    (Complex.continuous_re.comp p.continuous).measurable (measurableSet_singleton 0)
  exact planeFiberCount_aemeasurable (samplingPlaneMap p.eval k j)
    (fun z => samplingPlaneDerivative k (samplingDirection p.eval k j z) z
      (p.derivative.eval z/p.eval z)) _ (hS.diff hC)
    (measurable_sampling_jacobian p k j)
    (fun z hz => samplingPlaneMap_hasStrictFDerivAt (p.hasStrictDerivAt z) hz.2 k j)

theorem sampling_area_density (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (S : Set ℂ) (hS : MeasurableSet S) :
    (∫⁻ y : ℂ, ∑ j ∈ Finset.range k,
      planeFiberCount (samplingPlaneMap p.eval k j)
        (S \ {z : ℂ | (p.eval z).re = 0}) y) =
      ∫⁻ z in S, ENNReal.ofReal (‖p.derivative.eval z/p.eval z‖*
        sampledSine k (Real.pi/2-projectiveArgument (p.eval z)+
          (k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  rw [lintegral_finsetSum' _ (fun j _ => sampling_branch_count_aemeasurable p k j S hS)]
  simp_rw [sampling_branch_area p hn k _ S hS]
  have hd (j : ℕ) : Measurable (fun z : ℂ => ENNReal.ofReal
      |(samplingPlaneDerivative k (samplingDirection p.eval k j z) z
        (p.derivative.eval z/p.eval z)).det|) := by
    simpa only [Function.comp_def] using! ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (measurable_sampling_jacobian p k j))
  rw [← lintegral_finsetSum _ (fun j _ => hd j)]
  apply setLIntegral_congr_fun hS
  intro z hz
  dsimp only
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _),sum_sampling_jacobians]

end EHP
