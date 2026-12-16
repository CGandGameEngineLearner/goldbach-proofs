module

public import EHP.Deformation.SqrtCoefficientFamily
public import EHP.PolynomialWeightFiniteness

@[expose] public section

noncomputable section

open Polynomial Metric Set MeasureTheory
open scoped ENNReal

namespace EHP

theorem sourceSqrtCoefficient_energy (p : ℂ[X]) (hp : p.Monic) (hnp : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (n : ℕ) (hn : 0 < n) (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    ENNReal.ofReal (2 * Real.pi * modelSourceCoefficient n k ^ 2) ≤
      ∫⁻ z in lemniscate p, ENNReal.ofReal
        (‖(sourceSqrtCoefficient n Q k).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ) := by
  have H := weighted_lemniscate_length_ge_leadingCoeff p (sourceSqrtCoefficient n Q k)
    hp hnp hcv
  rwa [sourceSqrtCoefficient_leadingCoeff n hn Q U h0 hdeg hlead k,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (modelSourceCoefficient_pos n k hn)] at H

def sourceCoefficientExcess (p : ℂ[X]) (n : ℕ) (Q : ℂ → ℂ[X]) (k : ℕ) : ℝ :=
  (∫⁻ z in lemniscate p, ENNReal.ofReal
    (‖(sourceSqrtCoefficient n Q k).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)).toReal -
      2 * Real.pi * modelSourceCoefficient n k ^ 2

theorem sourceCoefficientExcess_nonneg (p : ℂ[X]) (hp : p.Monic) (hnp : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (n : ℕ) (hn : 0 < n) (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    0 ≤ sourceCoefficientExcess p n Q k := by
  apply sub_nonneg.mpr
  have H := ENNReal.toReal_mono (polynomial_weighted_length_lt_top p
    (sourceSqrtCoefficient n Q k) hnp).ne
    (sourceSqrtCoefficient_energy p hp hnp hcv n hn Q U h0 hdeg hlead k)
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤
    2 * Real.pi * modelSourceCoefficient n k ^ 2)] using H

theorem sourceCoefficientExcess_zero (p : ℂ[X]) (n : ℕ) (Q : ℂ → ℂ[X]) :
    sourceCoefficientExcess p n Q 0 = (length p).toReal - 2 * Real.pi := by
  simp [sourceCoefficientExcess, sourceSqrtCoefficient, sourceSqrtJet,
    modelSourceCoefficient, length]

end EHP
