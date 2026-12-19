module

public import EHP.PolynomialAngleVariation
public import Mathlib.Probability.Distributions.Cauchy

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace EHP

theorem absolute_inverse_im_eq_cauchy (a : ℂ) (x : ℝ) :
    |((1 : ℂ) / ((x : ℂ) - a)).im| =
      Real.pi * cauchyPDFReal a.re ⟨|a.im|, abs_nonneg _⟩ x := by
  have he : ((1 : ℂ) / ((x : ℂ) - a)).im =
      a.im / Complex.normSq ((x : ℂ) - a) := by
    simp
  rw [he, abs_div, abs_of_nonneg (Complex.normSq_nonneg _)]
  change |a.im| / Complex.normSq ((x : ℂ) - a) =
    Real.pi * (Real.pi⁻¹ * |a.im| * ((x - a.re) ^ 2 + |a.im| ^ 2)⁻¹)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im, zero_sub, neg_mul_neg, sq_abs]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  congr 1
  ring

theorem integral_absolute_inverse_im (a : ℂ) (ha : a.im ≠ 0) :
    (∫ x : ℝ, |((1 : ℂ) / ((x : ℂ) - a)).im|) = Real.pi := by
  have hγ : (⟨|a.im|, abs_nonneg _⟩ : ℝ≥0) ≠ 0 := by
    intro he
    have hh := congrArg (fun t : ℝ≥0 => (t : ℝ)) he
    change |a.im| = 0 at hh
    exact ha (abs_eq_zero.mp hh)
  simp_rw [absolute_inverse_im_eq_cauchy]
  rw [integral_const_mul, integral_cauchyPDFReal_eq_one _ hγ, mul_one]

theorem integrable_absolute_inverse_im (a : ℂ) :
    Integrable (fun x : ℝ => |((1 : ℂ) / ((x : ℂ) - a)).im|) := by
  simp_rw [absolute_inverse_im_eq_cauchy]
  exact (integrable_cauchyPDFReal a.re (γ := ⟨|a.im|, abs_nonneg _⟩)).const_mul _

theorem lintegral_absolute_inverse_im (a : ℂ) (ha : a.im ≠ 0) :
    (∫⁻ x : ℝ, ENNReal.ofReal |((1 : ℂ) / ((x : ℂ) - a)).im|) =
      ENNReal.ofReal Real.pi := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_absolute_inverse_im a)
    (Eventually.of_forall (fun _ => abs_nonneg _)), integral_absolute_inverse_im a ha]

/-- A single root contributes exactly pi of argument variation along
every source line not containing that root. -/
theorem lintegral_root_argument (u ξ : ℂ) (h : ℝ) (hu : u ≠ 0)
    (hh : h ≠ (ξ / u).im) :
    (∫⁻ x : ℝ, ENNReal.ofReal
      |(u / (u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ)).im|) =
        ENNReal.ofReal Real.pi := by
  let a : ℂ := ξ / u - (h : ℂ) * Complex.I
  have ha : a.im ≠ 0 := by
    dsimp [a]
    simpa [Complex.sub_im, Complex.mul_im] using sub_ne_zero.mpr hh.symm
  have he (x : ℝ) : u / (u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ) =
      1 / ((x : ℂ) - a) := by
    have hd : u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ = u * ((x : ℂ) - a) := by
      dsimp [a]
      field_simp
      ring
    rw [hd, div_mul_eq_div_div, div_self hu]
  simp_rw [he]
  exact lintegral_absolute_inverse_im a ha

end EHP
