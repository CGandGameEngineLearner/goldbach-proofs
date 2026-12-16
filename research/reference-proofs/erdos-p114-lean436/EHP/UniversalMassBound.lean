module

public import EHP.Deformation.ScalarMassLimit
public import EHP.MaximizerExistence

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace EHP

theorem gamma_negative_inverse_degree (n : ℕ) (hn : 2 ≤ n) :
    Real.Gamma (-(n : ℝ)⁻¹) < 0 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
  have hx1 : (n : ℝ)⁻¹ < 1 := (inv_lt_one₀ hn0).mpr (by linarith)
  have hpos := Real.Gamma_pos_of_pos (show 0 < 1 - (n : ℝ)⁻¹ by linarith)
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  rw [show -(n : ℝ)⁻¹ + 1 = 1 - (n : ℝ)⁻¹ by ring] at hrec
  rw [hrec] at hpos
  nlinarith

def mobiusUniversalBound (n : ℕ) : ℝ :=
  2 * Real.pi - 2 * Real.pi *
    (Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma ((1 - (n : ℝ)⁻¹) / 2) ^ 2)

theorem mobius_boundary_mass_bound (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) :
    length (F 0) +
      (∑' k : ℕ, ENNReal.ofReal
        (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) (k + 1))) +
      (∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability) ≤
        ENNReal.ofReal (mobiusUniversalBound n) := by
  have H := mobius_boundary_mass n hn F hF hder hcv
  have hx := (degree_hypergeometric_parameter n hn).2.2
  have hb : 1 - ((n : ℝ) + 1) / (2 * n) = (1 - (n : ℝ)⁻¹) / 2 := by linarith
  rw [hb] at H
  have hnonneg : 0 ≤ (-2 * Real.pi) *
      (Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma ((1 - (n : ℝ)⁻¹) / 2) ^ 2) :=
    mul_nonneg_of_nonpos_of_nonpos (by nlinarith [Real.pi_pos])
      (div_nonpos_of_nonpos_of_nonneg (gamma_negative_inverse_degree n hn).le (sq_nonneg _))
  rw [← ENNReal.ofReal_add Real.two_pi_pos.le hnonneg] at H
  convert H using 1; unfold mobiusUniversalBound; congr 1; ring

/-- A universal bound for every monic polynomial, with no restriction
on its critical values. This is weaker than the open sharp comparison. -/
theorem length_le_mobiusUniversalBound (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) :
    length p ≤ ENNReal.ofReal (mobiusUniversalBound n) := by
  obtain ⟨q, hq, hdq, hcq, hcv, hm⟩ := exists_length_maximizer_on_unit_circle n hn
  have hcvq : ∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖ = 1 :=
    fun ζ hζ => hcv _ ⟨ζ, hζ, rfl⟩
  obtain ⟨F, hF0, hF, hder⟩ := exists_global_mobius_polynomial_flow n hn q hq hdq hcq
    (fun ζ hζ => (hcvq ζ hζ).le)
  have H := mobius_boundary_mass_bound n hn F hF hder (by simpa only [hF0] using hcvq)
  have hbase : length (F 0) ≤ length (F 0) +
      (∑' k : ℕ, ENNReal.ofReal
        (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) (k + 1))) +
      (∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability) := by
    exact (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hqbound := hbase.trans H
  rw [hF0] at hqbound
  exact (hm p hp hd).trans hqbound

end EHP
