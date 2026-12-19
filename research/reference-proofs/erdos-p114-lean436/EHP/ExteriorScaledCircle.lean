module

public import EHP.ExteriorLevelLength
public import EHP.PolynomialScaleLength

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal

namespace EHP

def scaledExteriorInverse (g : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  (t : ℂ) * inverseFromMultiplier g (z / (t : ℂ))

theorem scaledExteriorInverse_eq (g : ℂ → ℂ) (t : ℝ) (ht : t ≠ 0) (z : ℂ) :
    scaledExteriorInverse g t z = z * g ((t : ℂ) / z) := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  simp only [scaledExteriorInverse, inverseFromMultiplier, div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

theorem scaledExteriorInverse_geometry (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    scaledExteriorInverse g t '' sphere (0 : ℂ) 1 = lemniscate (p.scaleRoots (t : ℂ)) ∧
    InjOn (scaledExteriorInverse g t) (sphere (0 : ℂ) 1) ∧
    ContinuousOn (fun z => exteriorJacobian g ((t : ℂ) / z)) (sphere (0 : ℂ) 1) ∧
    (∀ z ∈ sphere (0 : ℂ) 1,
      HasStrictDerivAt (scaledExteriorInverse g t) (exteriorJacobian g ((t : ℂ) / z)) z) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, exteriorJacobian g ((t : ℂ) / z) ≠ 0) := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hnorm (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖z‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using hz
  have hout (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : 1 < ‖z / (t : ℂ)‖ := by
    simp only [norm_div, hnorm z hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, one_div]
    exact (one_lt_inv₀ ht).mpr ht1
  have hin (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : (t : ℂ) / z ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_div, hnorm z hz, div_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using ht1
  have hi := inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg
  have hd (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) :
      HasDerivAt (scaledExteriorInverse g t) (exteriorJacobian g ((t : ℂ) / z)) z := by
    have H := ((inverseFromMultiplier_hasDerivAt g hga (z / (t : ℂ)) (hout z hz)).comp z
      ((hasDerivAt_id z).div_const (t : ℂ))).const_mul (t : ℂ)
    convert! H using 1
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    field_simp
  have ha (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : AnalyticAt ℂ (scaledExteriorInverse g t) z := by
    exact analyticAt_const.mul ((inverseFromMultiplier_analyticAt g _ (hout z hz) hga).comp
      (f := fun z : ℂ => z / (t : ℂ)) analyticAt_id.div_const)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hscale := scaleRoots_lemniscate_level p t⁻¹ (inv_pos.mpr ht)
    simp only [Complex.ofReal_inv, inv_inv] at hscale
    rw [hscale, exterior_inverse_level_image p hn _ hi (inverseFromMultiplier_power p g hg)
      t⁻¹ ((one_lt_inv₀ ht).mpr ht1)]
    have hs : (fun z : ℂ => z / (t : ℂ)) '' sphere (0 : ℂ) 1 = sphere 0 t⁻¹ := by
      simpa only [Complex.ofReal_inv, div_eq_mul_inv, mul_comm] using
        mul_unitCircle_image t⁻¹ (inv_pos.mpr ht)
    rw [← hs, image_image, image_image]
    rfl
  · intro z hz w hw he
    have H := hi (hout z hz) (hout w hw) (mul_left_cancel₀ htc he)
    exact (div_left_inj₀ htc).mp H
  · intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hnorm z hz]; norm_num)
    exact ((exteriorJacobian_analytic g hga _ (hin z hz)).comp
      (f := fun z : ℂ => (t : ℂ) / z) (analyticAt_const.div analyticAt_id hz0)).continuousAt.continuousWithinAt
  · intro z hz
    rw [← (hd z hz).deriv]
    exact (ha z hz).hasStrictDerivAt
  · intro z hz
    exact exteriorJacobian_ne_zero p hn g hg0 hga hg _ (hin z hz)

end EHP
