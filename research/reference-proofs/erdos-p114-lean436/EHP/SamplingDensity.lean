module

public import EHP.SamplingMap
public import EHP.SampledFourierSeries

@[expose] public section

noncomputable section

open Complex Polynomial MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal

namespace EHP

theorem imaginary_rotated_product (V : ℂ) (θ : ℝ) :
    (Complex.exp ((θ : ℂ)*Complex.I)*V).im = ‖V‖*Real.sin (θ+V.arg) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I V]
  rw [mul_left_comm,← Complex.exp_add]
  rw [show (θ : ℂ)*Complex.I+(V.arg : ℂ)*Complex.I =
    ((θ+V.arg : ℝ) : ℂ)*Complex.I by push_cast; ring]
  rw [Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re,
    Complex.exp_ofReal_mul_I_im]

theorem sum_sampling_jacobians (f : ℂ → ℂ) (k : ℕ) (z V : ℂ) :
    (∑ j ∈ Finset.range k, |(samplingPlaneDerivative k (samplingDirection f k j z) z V).det|) =
      ‖V‖*sampledSine k (Real.pi/2-projectiveArgument (f z)+(k : ℝ)*V.arg) := by
  by_cases hk : k=0
  · simp [hk,sampledSine]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  simp_rw [samplingPlaneDerivative_det,abs_div,abs_neg,abs_of_nonneg (show (0 : ℝ) ≤ k by positivity),
    imaginary_rotated_product,abs_mul,abs_of_nonneg (norm_nonneg V)]
  unfold sampledSine
  rw [← Finset.sum_div,← Finset.mul_sum]
  rw [mul_div_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  congr 2
  dsimp [samplingDirection]
  field_simp
  ring

theorem sampling_jacobian_density_measurable (p : ℂ[X]) (k : ℕ) :
    Measurable (fun z : ℂ =>
      ‖p.derivative.eval z/p.eval z‖*sampledSine k
        (Real.pi/2-projectiveArgument (p.eval z)+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
  have ha : Measurable (fun z : ℂ => projectiveArgument (p.eval z)) := by
    dsimp [projectiveArgument]
    fun_prop
  have hv : Measurable (fun z : ℂ => p.derivative.eval z/p.eval z) := by fun_prop
  exact hv.norm.mul ((continuous_sampledSine k).measurable.comp
    ((measurable_const.sub ha).add (measurable_const.mul (Complex.measurable_arg.comp hv))))

end EHP
