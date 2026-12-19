module

public import EHP.Deformation.FiberCoverage
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

noncomputable section

open Polynomial Metric Set Filter
open scoped Topology NNReal

namespace EHP

theorem derivative_ne_zero_of_lower_lipschitz (f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (K : ℝ) (z d : ℂ) (hz : z ∈ U) (hd : HasDerivAt f d z)
    (hlower : ∀ w ∈ U, ‖w - z‖ ≤ K * ‖f w - f z‖) : d ≠ 0 := by
  have H : 1 ≤ K * ‖d‖ := by
    apply ge_of_tendsto (hd.tendsto_slope.norm.const_mul K)
    filter_upwards [show U ∈ 𝓝[≠] z from nhdsWithin_le_nhds (hU.mem_nhds hz),
      self_mem_nhdsWithin] with w hw hwz
    have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
    rw [slope_def_field, norm_div, ← mul_div_assoc]
    apply (le_div_iff₀ hpos).mpr
    simpa only [one_mul] using hlower w hw
  intro hd0
  simp only [hd0, norm_zero, mul_zero] at H
  linarith

theorem source_family_derivative_ne_zero (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hanalytic : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : R * ‖(F 0).eval z‖ < 1) :
    deriv (Φ β) z ≠ 0 := by
  obtain ⟨K, _, hlow⟩ := source_family_bilipschitz n hn F R hR Φ hF hder hΦ0 hΦ hcomp β hβ
  apply derivative_ne_zero_of_lower_lipschitz (Φ β) {z | R * ‖(F 0).eval z‖ < 1}
    (isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const)
    K z (deriv (Φ β) z) hz (hanalytic β hβ z hz).differentiableAt.hasDerivAt
  exact fun w hw => hlow w z hw hz

end EHP
