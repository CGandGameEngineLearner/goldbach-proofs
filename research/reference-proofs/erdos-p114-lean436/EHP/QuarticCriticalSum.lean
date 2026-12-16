module

public import EHP.QuarticInverseCoefficients

@[expose] public section

noncomputable section

open Polynomial Complex

namespace EHP

/-- Sum of the three critical values, with derivative-root multiplicity.
No simplicity assumption is made. -/
theorem quartic_sum_critical_values (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) :
    (p.derivative.roots.map p.eval).sum = 3 * p.coeff 0 - (p.coeff 2) ^ 2 / 2 := by
  classical
  have hc3 : p.coeff 3 = 0 := by simpa only [IsCentered, hd, Nat.reduceSub] using hc
  have hpoly := monic_quartic_expansion p hp hd
  rw [hc3, C_0, zero_mul, add_zero] at hpoly
  have hder : p.derivative = C 4 * X ^ 3 + C (2 * p.coeff 2) * X + C (p.coeff 1) := by
    conv_lhs => rw [hpoly]
    simp only [derivative_add, derivative_C, derivative_C_mul, derivative_X_pow,
      derivative_X, mul_one, add_zero, C_mul]
    norm_num
    ring
  have hdeg : p.derivative.natDegree = 3 := by rw [natDegree_derivative, hd]
  have hcard : p.derivative.roots.card = 3 := by
    rw [← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots, hdeg]
  obtain ⟨ζ₁, ζ₂, ζ₃, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hlc : p.derivative.leadingCoeff = 4 := by
    rw [← coeff_natDegree, hdeg, hder]
    simp
  have hprod := (IsAlgClosed.splits p.derivative).eq_prod_roots
  rw [hroots, hlc] at hprod
  simp at hprod
  have hexp : p.derivative = C 4 * X ^ 3 - C (4 * (ζ₁ + ζ₂ + ζ₃)) * X ^ 2 +
      C (4 * (ζ₁ * ζ₂ + ζ₁ * ζ₃ + ζ₂ * ζ₃)) * X - C (4 * ζ₁ * ζ₂ * ζ₃) := by
    rw [hprod]
    simp only [map_add, map_mul]
    ring
  have he2 := congrArg (fun q : ℂ[X] => q.coeff 2) (hder.symm.trans hexp)
  have he1 := congrArg (fun q : ℂ[X] => q.coeff 1) (hder.symm.trans hexp)
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at he2 he1
  norm_num at he2 he1
  have hz : ζ₃ = -ζ₁ - ζ₂ := by linear_combination he2
  have hA : p.coeff 2 = -2 * (ζ₁ ^ 2 + ζ₁ * ζ₂ + ζ₂ ^ 2) := by
    rw [hz] at he1
    linear_combination he1 / 2
  rw [hroots]
  simp
  conv_lhs => rw [hpoly]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  rw [hz, hA]
  ring

/-- The quartic form of the inverse logarithm identity, specialized to
the actual analytic exterior branch. -/
theorem quartic_exterior_coefficient_critical_sum (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) 1))
    (hH : ∀ t ∈ Metric.ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    iteratedDeriv 4 H 0 / ((4 : ℕ).factorial : ℂ) =
      (p.derivative.roots.map p.eval).sum / 8 + (-p.coeff 2 / 4) ^ 2 / 8 := by
  rw [quartic_exterior_sqrt_coefficient p hp hd hc g H hg0 hga hg hH0 hHa hH,
    quartic_sum_critical_values p hp hd hc]
  ring

end EHP
