module

public import EHP.InverseSpeedScaling
public import EHP.ExteriorStraightFamily
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

noncomputable section

open Polynomial Complex Set MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem twoRayRelativeDensity_scaleRoots (p : ℂ[X]) (hn : 0 < p.natDegree)
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
    twoRayRelativeDensity (p.scaleRoots (s : ℂ)) (s^p.natDegree*r) =
      (s/s^p.natDegree)*twoRayRelativeDensity p r := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsN : ‖(s : ℂ)‖ = s := by simp [abs_of_pos hs]
  have hnR : 0 < (p.natDegree : ℝ) := by exact_mod_cast hn
  have hf : 0 ≤ s/s^p.natDegree := (div_pos hs (pow_pos hs _)).le
  have hplus := inverseSpeed_scaleRoots p (s : ℂ) (r : ℂ) hsC
  have hminus := inverseSpeed_scaleRoots p (s : ℂ) (-(r : ℂ)) hsC
  simp only [hsN, ← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_neg] at hplus hminus
  have hpower : (s^p.natDegree*r)^((p.natDegree : ℝ)⁻¹-1) =
      (s/s^p.natDegree)*r^((p.natDegree : ℝ)⁻¹-1) := by
    rw [Real.mul_rpow (pow_pos hs _).le hr.le]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
      mul_sub, mul_inv_cancel₀ hnR.ne', mul_one, Real.rpow_sub hs,
      Real.rpow_one, Real.rpow_natCast]
  unfold twoRayRelativeDensity
  rw [natDegree_scaleRoots, hplus, hminus, ← mul_add, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hf, hpower]
  ring

/-- Positive root scaling acts on the exterior excess integral by its
ordinary length factor. The change of variables is exact. -/
theorem twoRayRelativeDensity_integral_scaleRoots (p : ℂ[X])
    (hn : 0 < p.natDegree) (s R : ℝ) (hs : 0 < s) (hR : 0 < R) :
    (∫ r in Ioi (s^p.natDegree*R), twoRayRelativeDensity (p.scaleRoots (s : ℂ)) r) =
      s*(∫ r in Ioi R, twoRayRelativeDensity p r) := by
  have he : (fun r => twoRayRelativeDensity (p.scaleRoots (s : ℂ)) (s^p.natDegree*r))
      =ᵐ[volume.restrict (Ioi R)]
        (fun r => (s/s^p.natDegree)*twoRayRelativeDensity p r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact twoRayRelativeDensity_scaleRoots p hn s r hs (hR.trans hr)
  rw [← integral_comp_mul_left_Ioi' (twoRayRelativeDensity (p.scaleRoots (s : ℂ)))
    R (pow_pos hs p.natDegree), integral_congr_ae he, integral_const_mul]
  simp only [smul_eq_mul]
  field_simp

theorem twoRayRelativeDensity_integrable_scaleRoots (p : ℂ[X])
    (hn : 0 < p.natDegree) (s R : ℝ) (hs : 0 < s) (hR : 0 < R) :
    IntegrableOn (twoRayRelativeDensity (p.scaleRoots (s : ℂ)))
      (Ioi (s^p.natDegree*R)) ↔ IntegrableOn (twoRayRelativeDensity p) (Ioi R) := by
  have he : (fun r => twoRayRelativeDensity (p.scaleRoots (s : ℂ)) (s^p.natDegree*r))
      =ᵐ[volume.restrict (Ioi R)]
        (fun r => (s/s^p.natDegree)*twoRayRelativeDensity p r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact twoRayRelativeDensity_scaleRoots p hn s r hs (hR.trans hr)
  rw [← integrableOn_Ioi_comp_mul_left_iff _ R (pow_pos hs p.natDegree)]
  unfold IntegrableOn
  rw [integrable_congr he]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (div_ne_zero hs.ne' (pow_ne_zero _ hs.ne'))) (twoRayRelativeDensity p)

end EHP
