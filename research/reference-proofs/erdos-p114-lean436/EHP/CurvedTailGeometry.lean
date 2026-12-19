module

public import EHP.ExteriorCurvedNegativeIntegral
public import EHP.CurvedTailPairChange
public import EHP.LineRelativeIntegral
public import EHP.AffineDeficitPositive

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace EHP

theorem power_critical_values_unit_bound (n : ℕ) (hn : 2 ≤ n) :
    ∀ ζ, IsCriticalPoint (X^n : ℂ[X]) ζ → ‖(X^n : ℂ[X]).eval ζ‖ ≤ 1 := by
  intro ζ hζ
  have hh := critical_value_power_add_C n hn 0 ζ (by simpa using hζ)
  simpa using congrArg norm hh |>.le.trans (by norm_num : ‖(0:ℂ)‖ ≤ 1)

theorem curvedInverseDensity_power (n : ℕ) (hn : 2 ≤ n) (τ θ ε r : ℝ) (hr : 0 < r) :
    curvedInverseDensity (X^n : ℂ[X]) τ θ ε r =
      r^((n:ℝ)⁻¹-1)/Real.sqrt (1-(τ*r)^2) := by
  have he : (r:ℂ)*Complex.exp (((θ+ε*Real.arcsin (τ*r):ℝ):ℂ)*I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  unfold curvedInverseDensity
  rw [inverseSpeed_X_pow n hn _ he]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]

/-- Both outer-arm integrals represent the full Hausdorff lengths,
even when the bounded part contains critical values. -/
theorem curved_arm_length_integrals (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) (hs : 1 < curvedRayStart τ R) :
    IntegrableOn (curvedInverseDensity p τ 0 1) (Ioo (curvedRayStart τ R) (1/τ)) ∧
    IntegrableOn (curvedInverseDensity p τ Real.pi (-1)) (Ioo (curvedRayStart τ R) (1/τ)) ∧
    (∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseDensity p τ 0 1 r) =
      (μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi R)))).toReal ∧
    (∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseDensity p τ Real.pi (-1) r) =
      (μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R))).toReal := by
  have hn0 : 0 < p.natDegree := by omega
  let : NeZero p.natDegree := ⟨hn0.ne'⟩
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp hn0 hcv
  obtain ⟨H, hH0, hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root p hn0
    g hg0 hga (fun t ht => (hg t ht).1)
  have hst := (curvedRayStart_mem τ R hτ hR).2
  have hpos := exterior_curved_integral_hasSum p hp hn0 hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa (fun t ht => (hH t ht).1)
    τ 0 1 (curvedRayStart τ R) hτ hs hst
  have hneg := exterior_curved_integral_hasSum p hp hn0 hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa (fun t ht => (hH t ht).1)
    τ Real.pi (-1) (curvedRayStart τ R) hτ hs hst
  have hpl := exterior_curved_ray_length_hasSum p hp hn0 hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa (fun t ht => (hH t ht).1) τ R hτ hR hs
  have hnl := exterior_curved_negative_ray_length_hasSum p hp hn0 hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa (fun t ht => (hH t ht).1) τ R hτ hR hs
  exact ⟨hpos.1, hneg.1, Complex.ofReal_injective (hpos.2.unique hpl),
    Complex.ofReal_injective (hneg.2.unique hnl)⟩

theorem curved_relative_arm_lengths (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) (hs : 1 < curvedRayStart τ R) :
    (∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseRelativeDensity p τ 0 1 r) =
      (μH[1] (p.eval ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi R)))).toReal -
      (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' Ioi R)))).toReal ∧
    (∫ r in Ioo (curvedRayStart τ R) (1/τ), curvedInverseRelativeDensity p τ Real.pi (-1) r) =
      (μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R))).toReal -
      (μH[1] ((fun z : ℂ => z^p.natDegree) ⁻¹' ((fun r : ℝ => mobius ((τ:ℂ)*I) (-r:ℂ)) '' Ioi R))).toReal := by
  have hpa := curved_arm_length_integrals p hp hn hcv τ R hτ hR hs
  have hqa := curved_arm_length_integrals (X^p.natDegree : ℂ[X]) (monic_X_pow _)
    (by simpa using hn) (power_critical_values_unit_bound _ hn) τ R hτ hR hs
  have he (θ ε : ℝ) : curvedInverseRelativeDensity p τ θ ε =ᵐ[volume.restrict
      (Ioo (curvedRayStart τ R) (1/τ))]
      (fun r => curvedInverseDensity p τ θ ε r-curvedInverseDensity (X^p.natDegree : ℂ[X]) τ θ ε r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [curvedInverseDensity_power p.natDegree hn τ θ ε r (zero_lt_one.trans (hs.trans hr.1))]
    rfl
  have hpos := integral_congr_ae (he 0 1)
  have hneg := integral_congr_ae (he Real.pi (-1))
  rw [integral_sub hpa.1 hqa.1, hpa.2.2.1, hqa.2.2.1] at hpos
  rw [integral_sub hpa.2.1 hqa.2.1, hpa.2.2.2, hqa.2.2.2] at hneg
  simpa only [eval_pow, eval_X] using And.intro hpos hneg

theorem straight_relative_arm_sum (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 1 < R) :
    (∫ r in Ioi R, straightInverseRelativeDensity p 0 r) +
      (∫ r in Ioi R, straightInverseRelativeDensity p Real.pi r) =
        ∫ r in Ioi R, twoRayRelativeDensity p r := by
  have hn0 : 0 < p.natDegree := by omega
  let : NeZero p.natDegree := ⟨hn0.ne'⟩
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp hn0 hcv
  obtain ⟨H, hH0, hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root p hn0
    g hg0 hga (fun t ht => (hg t ht).1)
  have hi (θ : ℝ) := (exterior_straight_pair_integral_hasSum p hp hn hcv g H hg0 hga
    (fun t ht => (hg t ht).1) hHa hH0 (fun t ht => (hH t ht).1) θ R hR).1
  rw [← integral_add (hi 0) (hi Real.pi)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [twoRayRelativeDensity_eq_sum p hn0 hcv r (hR.trans hr)]
  simp only [straightInverseRelativeDensity, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, Complex.exp_pi_mul_I, mul_neg_one]
  ring

end EHP
