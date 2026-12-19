import Conjectures.Goldbach.F8Direct.EMD2Finite

namespace F8Direct.EM10
noncomputable section

theorem horizontalPower_re {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    (horizontalPower x σ).re = x^(-σ)*Real.cos (1000*Real.log x) := by
  rw [horizontalPower,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le,Complex.exp_re,Real.rpow_def_of_pos hx]
  simp [Complex.mul_re,Complex.mul_im,Real.cos_neg,mul_comm]

theorem horizontalPower_im {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    (horizontalPower x σ).im = -(x^(-σ)*Real.sin (1000*Real.log x)) := by
  rw [horizontalPower,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le,Complex.exp_im,Real.rpow_def_of_pos hx]
  simp [Complex.mul_re,Complex.mul_im,Real.sin_neg,mul_comm]

theorem horizontalPower_endpoint_re {x : ℝ} (hx : 0 < x) :
    (horizontalPower x (1/2)).re = (Real.sqrt x)⁻¹*Real.cos (1000*Real.log x) := by
  rw [horizontalPower_re hx,Real.rpow_neg hx.le,← Real.sqrt_eq_rpow]

theorem horizontalPower_endpoint_im {x : ℝ} (hx : 0 < x) :
    (horizontalPower x (1/2)).im = -((Real.sqrt x)⁻¹*Real.sin (1000*Real.log x)) := by
  rw [horizontalPower_im hx,Real.rpow_neg hx.le,← Real.sqrt_eq_rpow]

theorem horizontalPower_derivative_re {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    (-(Real.log x:ℂ)*horizontalPower x σ).re =
      -(Real.log x)*(x^(-σ)*Real.cos (1000*Real.log x)) := by
  simp [Complex.mul_re,horizontalPower_re hx]

end
end F8Direct.EM10
