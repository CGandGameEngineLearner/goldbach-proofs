-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps
import GaussianModel.Foundations.Zeros.EulerProduct.Laplace

open Filter Complex MeasureTheory Set
open GaussianFoundations GaussianFoundations.Zeros QuaternionForms.Cone
open GaussianFoundations.SlidingFunctions.Consequences (transform)
open Automorphic (IsChar)
open scoped ContDiff Topology

noncomputable section
namespace GeneralLinearForms.B.zeros

theorem swap {μ : Measure ℝ} {F : ℝ → ℝ → ℝ} {a w g : ℝ → ℝ} (ha : Summable a) (hw : Integrable w μ) (hg : Integrable g μ)
    (hF : ∀ x, AEStronglyMeasurable (F x) μ) (hb : ∀ᵐ u ∂μ, ∀ x, |F x u| ≤ a x * w u) (h : ∀ᵐ u ∂μ, ∑' x, F x u ≤ g u) :
    ∑' x, ∫ u, F x u ∂μ ≤ ∫ u, g u ∂μ := by
  have i x : Integrable (F x) μ := (hw.const_mul (a x)).mono' (hF x) (hb.mono fun u h => h x)
  have n x : ∫ u, ‖F x u‖ ∂μ ≤ a x * ∫ u, w u ∂μ := by
    rw [← integral_const_mul]; exact integral_mono_ae (i x).norm (hw.const_mul _) (hb.mono fun u h => h x)
  have := ha.countable_support.to_subtype
  have s : Summable fun x => ∫ u, ‖F x u‖ ∂μ := (ha.mul_right _).of_nonneg_of_le (fun _ => by positivity) n
  rw [← tsum_subtype_eq_of_support_subset (s := a.support) fun x hx h0 => hx (norm_le_zero_iff.1 <| (norm_integral_le_integral_norm _).trans (by simpa [h0] using n x)),
    integral_tsum_of_summable_integral_norm (fun x : a.support => i x) (s.subtype _)]
  refine integral_mono_ae ((hw.const_mul (∑' x : a.support, a x)).mono' ?_ ?_) hg ?_
  · exact (AEMeasurable.tsum fun x : a.support => (hF x).aemeasurable).aestronglyMeasurable
  · exact hb.mono fun u h => tsum_of_norm_bounded ((ha.subtype _).hasSum.mul_right _) fun x => h x
  · filter_upwards [hb, h] with u hb h
    rwa [tsum_subtype_eq_of_support_subset (f := fun x => F x u) (s := a.support) fun x hx h0 => hx (by simpa [h0] using hb x)]

theorem poisson {y : ℝ} (hy : 0 < y) (x : ℝ) : ∫ u in Ioi 0, Real.exp (-y * u) * Real.cos (x * u) = y / (y ^ 2 + x ^ 2) := by
  have h : (-y + x * I : ℂ).re < 0 := by simpa
  have := congrArg re (integral_exp_mul_complex_Ioi h 0)
  rw [← RCLike.re_to_complex, ← integral_re (integrableOn_exp_mul_complex_Ioi h 0)] at this
  simpa [exp_re, div_re, normSq_apply, sq] using this

def test (b : ℝ → ℝ) (t ξ : ℝ) : ℂ := b ξ * exp (-((1 / 2 + t * I) * ξ))
variable {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
include hb in
theorem smooth (t : ℝ) : ContDiff ℝ ∞ (test b t) :=
  (ofRealCLM.contDiff.comp hb).mul ((contDiff_const.mul ofRealCLM.contDiff).neg.cexp)
include hc in
theorem compact (t : ℝ) : HasCompactSupport (test b t) := (hc.comp_left ofReal_zero).mul_right
include hb hc
theorem re_transform (t x : ℝ) : (transform (test b t) (x + t)).re = ∫ ξ, b ξ * Real.cos (x * ξ) := by
  have := (smooth hb t).continuous
  rw [transform, ← RCLike.re_to_complex, ← integral_re (by exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (compact hc t).mul_right)]
  congr; ext ξ
  rw [test, mul_assoc, ← exp_add]
  simp [exp_re]; left; congr; ring
theorem int {h : ℝ → ℝ} (hh : Continuous h) : Integrable fun ξ => b ξ * h ξ := (hb.continuous.mul hh).integrable_of_hasCompactSupport hc.mul_right
theorem pair {h : ℝ → ℝ} (hh : Continuous h) (u : ℝ) : ∫ ξ, (b (ξ - u) + b (ξ + u)) * h ξ = ∫ ξ, b ξ * (h (ξ + u) + h (ξ - u)) := by
  have i1 := int hb hc (h := fun ξ => h (ξ + u)) (by fun_prop)
  have i2 := int hb hc (h := fun ξ => h (ξ - u)) (by fun_prop)
  simp_rw [mul_add, add_mul]
  rw [integral_add i1 i2, ← integral_sub_right_eq_self (fun ξ => b ξ * h (ξ + u)) u, ← integral_add_right_eq_self (fun ξ => b ξ * h (ξ - u)) u, ← integral_add (i1.comp_sub_right u) (i2.comp_add_right u)]
  simp

end zeros
open zeros

end GeneralLinearForms.B
