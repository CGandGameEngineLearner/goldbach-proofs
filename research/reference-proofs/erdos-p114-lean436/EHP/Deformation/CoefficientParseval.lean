module

public import EHP.Deformation.CoefficientEnergy
public import EHP.Deformation.AveragedLength

@[expose] public section

noncomputable section

open Polynomial Metric Set MeasureTheory Complex
open scoped Topology ENNReal

namespace EHP

/-- Parameter Parseval with the actual polynomial coefficient functions.
Both the moving inverse image and the initial measure are geometric sets. -/
theorem source_polynomial_coefficient_parseval (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (r : ℝ) (hr : 0 < r) (hrR : r < R) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi),
        μH[1] ((F (circleMap 0 r θ)).eval ⁻¹'
          (mobius (circleMap 0 r θ) '' sphere (0 : ℂ) 1)) =
    ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
      ∫⁻ z in lemniscate (F 0), ENNReal.ofReal
        (‖(sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z‖ ^ 2)
        ∂(μH[1] : Measure ℂ) := by
  obtain ⟨H, hH0, hHa, hpow, _hfirst, _hcoeff, hP⟩ :=
    source_averaged_length_parseval n hn F R hR hR1 Φ hF hder hΦ0 hΦ hcomp han hinj
  rw [hP r hr hrR]
  apply tsum_congr
  intro k
  congr 1
  have hs : MeasurableSet (lemniscate (F 0)) := (isClosed_lemniscate (F 0)).measurableSet
  calc
    _ = ∫⁻ z : lemniscate (F 0), ENNReal.ofReal
        (‖(sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval (z : ℂ)‖ ^ 2)
        ∂((μH[1] : Measure ℂ).comap Subtype.val) := by
      apply lintegral_congr
      intro z
      have hz : R * ‖(F 0).eval (z : ℂ)‖ < 1 := by
        rw [show ‖(F 0).eval (z : ℂ)‖ = 1 from z.property, mul_one]
        exact hR1
      rw [source_square_root_coefficient n hn F R hR Φ hF hder hΦ0 hΦ hcomp han
        z hz (H z) (hH0 z) (hHa z) (hpow z) k]
    _ = _ := by
      simpa only using! (lintegral_subtype_comap (μ := (μH[1] : Measure ℂ)) hs
        (fun z : ℂ => ENNReal.ofReal
          (‖(sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z‖ ^ 2)))

end EHP
