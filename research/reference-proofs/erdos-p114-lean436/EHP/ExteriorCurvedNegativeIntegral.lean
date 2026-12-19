module

public import EHP.ExteriorCurvedIntegral
public import EHP.Deformation.MobiusNegativeRayLength

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ComplexConjugate

namespace EHP

/-- The negative arm uses angle pi minus arcsin, not the positive-arm
angle. This retains the phase needed in the first off-diagonal terms. -/
theorem exterior_curved_negative_ray_length_hasSum (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) (hs : 1 < curvedRayStart τ R) :
    let x : ℝ := (p.natDegree : ℝ)⁻¹
    let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
    HasSum (fun jk => ∫ r in Ioo (curvedRayStart τ R) (1/τ),
        curvedPairTerm p.natDegree a x τ Real.pi (-1) jk r)
      (((μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R))).toReal : ℝ) : ℂ) := by
  dsimp only
  let s := curvedRayStart τ R
  have hst := (curvedRayStart_mem τ R hτ hR).2
  obtain ⟨hi, hsum⟩ := exterior_curved_integral_hasSum p hp hn hcv g H hg0 hga hg hHa hH
    τ Real.pi (-1) s hτ hs hst
  have hpoint (r : ℝ) (hr : r ∈ Ioo s (1/τ)) :
      ENNReal.ofReal (curvedInverseDensity p τ Real.pi (-1) r) =
        ENNReal.ofReal (1/Real.sqrt (1-(τ*r)^2))*inverseSpeed p (-conj (curvedTargetArm τ r)) := by
    have hr0 : 0 < r := zero_lt_one.trans (hs.trans hr.1)
    have htr : |τ*r| ≤ 1 := by
      rw [abs_of_pos (mul_pos hτ hr0)]
      nlinarith [(lt_div_iff₀ hτ).mp hr.2]
    have hfinite : inverseSpeed p (-conj (curvedTargetArm τ r)) ≠ ⊤ := by
      rw [curvedTargetArm_negative_eq_polar τ r htr,
        exterior_inverse_speed_polar p hp hn hcv g H hg0 hga hg hH r _ (hs.trans hr.1)]
      exact ENNReal.ofReal_ne_top
    unfold curvedInverseDensity
    rw [neg_one_mul, ← sub_eq_add_neg, ← curvedTargetArm_negative_eq_polar τ r htr]
    rw [div_eq_mul_inv, mul_comm, ← one_div, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hfinite]
  have he : μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R)) =
      ENNReal.ofReal (∫ r in Ioo s (1/τ), curvedInverseDensity p τ Real.pi (-1) r) := by
    rw [inverse_mobius_negative_ray_radial_length p hn τ R hτ hR,
      ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (curvedInverseDensity_nonneg p τ Real.pi (-1)))]
    exact setLIntegral_congr_fun measurableSet_Ioo (fun r hr => (hpoint r hr).symm)
  rw [he, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
    (fun r _ => curvedInverseDensity_nonneg p τ Real.pi (-1) r))]
  exact hsum

end EHP
