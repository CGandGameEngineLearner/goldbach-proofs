module

public import EHP.CurvedTailSummation
public import EHP.ExteriorEnergyBound

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set MeasureTheory
open scoped Topology BigOperators

namespace EHP

/-- The complete curved-tail estimate for the actual inverse fibres of a
monic polynomial. Only the two explicitly stated scalar summation bounds
remain to be specialized to the degree and cutoff. -/
theorem exterior_curved_tail_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (τ R T E A : ℝ) (hτ : 0 < τ) (hR : 1 < R)
    (hs : 1 < curvedRayStart τ R) (hsmall : τ*R ≤ 1/2)
    (hT0 : 0 ≤ T) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (henergy : mobiusUniversalBound p.natDegree/(2*Real.pi)-1 ≤ E^2)
    (hrow : ∀ j, Summable (fun k => highPairKernel p.natDegree
      (p.natDegree : ℝ)⁻¹ (curvedRayStart τ R) (j+2) (k+2)))
    (hT : ∀ j, (∑' k, highPairKernel p.natDegree
      (p.natDegree : ℝ)⁻¹ (curvedRayStart τ R) (j+2) (k+2)) ≤ T)
    (hw : Summable (fun q => (curvedLinearWeight
      (p.natDegree : ℝ)⁻¹ (curvedRayStart τ R) q)^2))
    (hwA : (∑' q, (curvedLinearWeight
      (p.natDegree : ℝ)⁻¹ (curvedRayStart τ R) q)^2) ≤ A^2) :
    curvedTailRelativeChange p τ R ≤
      2*max 0 (iteratedDeriv p.natDegree H 0/(p.natDegree.factorial : ℂ)).im*
        realBetaIntegral ((p.natDegree : ℝ)⁻¹/2) (1/2)*τ^(1-(p.natDegree : ℝ)⁻¹) +
      2*τ*(curvedRayStart τ R)^(1+(p.natDegree : ℝ)⁻¹)*(T*E^2+2*E*A) := by
  have hnR : 1 < (p.natDegree : ℝ) := by exact_mod_cast (show 1 < p.natDegree by omega)
  have hx : 0 < (p.natDegree : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hnR)
  have hx1 : (p.natDegree : ℝ)⁻¹ < 1 := (inv_lt_one₀ (zero_lt_one.trans hnR)).mpr hnR
  have hnx : (p.natDegree : ℝ)*(p.natDegree : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ (zero_lt_one.trans hnR).ne'
  let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
  have ha0 : a 0 = 1 := by simp [a, hH0]
  have ha1 : a 1 = 0 := by simp [a, iteratedDeriv_one, hH1]
  obtain ⟨hall, hsum⟩ := exterior_coefficient_square_sum_bound p hp hn hcv g H hg0 hga hg
    hH0 hH1 hHa hH
  have ha : Summable (fun j => ‖a (j+2)‖^2) :=
    (summable_nat_add_iff 2).mpr hall
  have hS := exterior_curved_tail_change_hasSum p hp hn hcv g H hg0 hga hg
    hHa hH0 hH τ R hτ hR hs
  exact curved_tail_bound_from_pair_sum p.natDegree hn a (p.natDegree : ℝ)⁻¹ τ R T E A
    (curvedTailRelativeChange p τ R) hx hx1 hnx hτ (zero_lt_one.trans hR) hsmall
    hT0 hE hA ha0 ha1 hrow hT ha (hsum.trans henergy) hw hwA hS

end EHP

