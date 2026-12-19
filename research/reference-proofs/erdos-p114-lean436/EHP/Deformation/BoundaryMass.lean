module

public import EHP.Deformation.MassBalance
public import EHP.FatouMass

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- The geometric and measure-theoretic part of the mass argument.
The remaining scalar asymptotic is an explicit hypothesis here, not an
assumed special-function identity or an assertion of the main theorem. -/
theorem boundary_mass_of_scalar_limit (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (B : ℝ≥0∞)
    (hB : Tendsto (fun k => scalarMassRemainder n (boundaryRadius k)) atTop (𝓝 B)) :
    (∑' k : ℕ, ENNReal.ofReal
      (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) k)) +
      (∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability) ≤ B := by
  classical
  let e (k : ℕ) := ENNReal.ofReal
    (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) k)
  have hfinite (S : Finset ℕ) :
      (∑ j ∈ S, e j) + (∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability) ≤ B := by
    let A (k : ℕ) := ∑ j ∈ S, ENNReal.ofReal (boundaryRadius k ^ (2 * j)) * e j
    have hA : Tendsto A atTop (𝓝 (∑ j ∈ S, e j)) := by
      have hrad : Tendsto boundaryRadius atTop (𝓝 (1 : ℝ)) :=
        tendsto_boundaryRadius.mono_right nhdsWithin_le_nhds
      apply tendsto_finsetSum
      intro j hj
      have ht := (ENNReal.continuous_ofReal.tendsto _).comp (hrad.pow (2 * j))
      have he : e j ≠ ⊤ := ENNReal.ofReal_ne_top
      simpa only [one_pow, ENNReal.ofReal_one, one_mul] using!
        ENNReal.Tendsto.mul_const ht (Or.inr he)
    apply fatou_mass_of_vanishing_negative unitCircleProbability A
      (fun k => scalarMassRemainder n (boundaryRadius k))
      (fun k => ∫⁻ ξ, ENNReal.ofReal (-normalizedLengthDeficit n F (boundaryRadius k) ξ)
        ∂unitCircleProbability) (∑ j ∈ S, e j) B
      (fun k ξ => ENNReal.ofReal (normalizedLengthDeficit n F (boundaryRadius k) ξ))
      (boundaryLineDeficit n F) hA hB (tendsto_negative_boundary_average n hn F hF hder hcv)
      (fun k => (aemeasurable_normalizedLengthDeficit n hn F hF hder hcv (boundaryRadius k)
        (boundaryRadius_mem k).1.le (boundaryRadius_mem k).2).ennreal_ofReal)
      (ae_tendsto_boundaryLineDeficit n hn F hF hder hcv)
    apply Eventually.of_forall
    intro k
    have H := mass_balance_before_boundary n hn F hF hder hcv (boundaryRadius k)
      (boundaryRadius_mem k).1 (boundaryRadius_mem k).2
    exact (add_le_add (sum_le_tsum S) le_rfl).trans H
  change (∑' k : ℕ, e k) + _ ≤ B
  rw [tsum_eq_iSup_sum, ENNReal.iSup_add]
  exact iSup_le hfinite

/-- The zero-th coefficient is precisely the original length minus
the circle length; this puts the mass estimate in manuscript form. -/
theorem boundary_mass_with_length_of_scalar_limit (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (B : ℝ≥0∞)
    (hB : Tendsto (fun k => scalarMassRemainder n (boundaryRadius k)) atTop (𝓝 B)) :
    length (F 0) +
      (∑' k : ℕ, ENNReal.ofReal
        (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) (k + 1))) +
      (∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability) ≤ ENNReal.ofReal (2 * Real.pi) + B := by
  have H := boundary_mass_of_scalar_limit n hn F hF hder hcv B hB
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hfinite := length_lt_top (F 0) (by rw [(hF 0 h0).2.1]; omega)
  have he : ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal
      (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) 0) = length (F 0) := by
    rw [← ENNReal.ofReal_add Real.two_pi_pos.le (mobius_coefficient_excess_nonneg n hn F hF hcv 0),
      sourceCoefficientExcess_zero]
    rw [show 2 * Real.pi + ((length (F 0)).toReal - 2 * Real.pi) =
      (length (F 0)).toReal by ring, ENNReal.ofReal_toReal hfinite.ne]
  rw [tsum_eq_zero_add' CompleteLattice.summable] at H
  have H' := add_le_add (le_refl (ENNReal.ofReal (2 * Real.pi))) H
  simpa only [← add_assoc, he] using H'

end EHP
