module

public import EHP.QuadraticMissingIntegral
public import EHP.SineRootIntegral

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

/-- Every target direction has an explicit deficit for a centered quadratic,
including directions through its critical value. -/
theorem quadratic_affineLineDeficit (A : ℂ) (φ : ℝ) :
    affineLineDeficit (X^2 + C A) 0 (Complex.exp ((φ:ℂ)*Complex.I)) =
      sineRootIntegral * Real.sqrt |(Complex.exp (-(φ:ℂ)*Complex.I)*A).im| := by
  have hp : (X^2 + C A : ℂ[X]).Monic := monic_X_pow_add_C _ (by decide)
  have hn : 0 < (X^2 + C A : ℂ[X]).natDegree := by rw [natDegree_X_pow_add_C]; decide
  have hu : ‖Complex.exp ((φ:ℂ)*Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hae : ∀ᵐ θ : ℝ, Real.sin (2*θ-φ) ≠ 0 := by
    rw [ae_iff]
    simpa [sub_eq_add_neg] using (countable_sine_zero_directions 2 (by decide) (-φ)).measure_zero volume
  have hi :
      ENNReal.ofReal (2 * affineLineDeficit (X^2 + C A) 0
        (Complex.exp ((φ:ℂ)*Complex.I))) =
      ENNReal.ofReal (2*sineRootIntegral *
        Real.sqrt |(Complex.exp (-(φ:ℂ)*Complex.I)*A).im|) := by
    rw [affineLineDeficit_crofton _ hp hn _ _ hu, natDegree_X_pow_add_C]
    calc
      _ = ∫⁻ θ in Icc (0:ℝ) Real.pi,
          ENNReal.ofReal (4 * Real.sqrt (Real.sin (2*θ-φ) *
            (Complex.exp (-(φ:ℂ)*Complex.I)*A).im)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hae] with θ hθ
        simp_rw [← polynomialAngularCount_eq_intersections]
        exact quadratic_angular_missing_integral A φ θ hθ
      _ = _ := by
        simpa only [mul_comm] using lintegral_sqrt_sin_product
          (Complex.exp (-(φ:ℂ)*Complex.I)*A).im φ
  have hd := affineLineDeficit_nonneg (X^2 + C A) hp hn 0 _ hu
  have hI := sineRootIntegral_nonneg
  have he := congrArg ENNReal.toReal hi
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at he
  linarith

end EHP

