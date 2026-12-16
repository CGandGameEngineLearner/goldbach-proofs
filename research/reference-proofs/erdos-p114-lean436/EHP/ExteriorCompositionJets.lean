module

public import EHP.AffineExteriorCoefficient
public import EHP.ExteriorAreaTheorem
public import EHP.ShortArcPolynomialInverse
public import Mathlib.Algebra.Polynomial.EraseLead

@[expose] public section
noncomputable section

open Complex Polynomial Filter Metric Set Finset
open scoped Topology BigOperators

namespace EHP

/-- Homogenization respects composition when the outer variable is
given weight equal to the degree of the inner polynomial. -/
theorem homogenized_comp_eval (p Q : ℂ[X]) (hp : p.Monic) (hQ : Q.Monic)
    (hn : 0 < p.natDegree) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial (Q.comp p)) t y =
    bivariateEval (homogenizedPolynomial Q) (t^p.natDegree)
      (bivariateEval (homogenizedPolynomial p) t y) := by
  by_cases ht : t = 0
  · subst t
    rw [zero_pow hn.ne', homogenizedPolynomial_eval_zero p hp,
      homogenizedPolynomial_eval_zero Q hQ,
      homogenizedPolynomial_eval_zero _ (hQ.comp hp hn.ne'), natDegree_comp,
      Nat.mul_comm Q.natDegree p.natDegree, pow_mul]
  · rw [homogenizedPolynomial_eval_nonzero _ _ _ ht,
      homogenizedPolynomial_eval_nonzero _ _ _ (pow_ne_zero _ ht),
      homogenizedPolynomial_eval_nonzero _ _ _ ht, eval_comp, natDegree_comp,
      Nat.mul_comm Q.natDegree p.natDegree, pow_mul,
      mul_div_cancel_left₀ _ (pow_ne_zero _ ht)]

/-- Composing on the target preserves centering when the inner degree
is at least two. The terms below the leading term of the outer
polynomial contribute at least two degrees below the leading term
of the composite. -/
theorem centered_target_composition (p Q : ℂ[X]) (hp : p.Monic) (hQ : Q.Monic)
    (hn : 2 ≤ p.natDegree) (hm : 0 < Q.natDegree) (hc : IsCentered p) :
    IsCentered (Q.comp p) := by
  have htop : Q.eraseLead + X^Q.natDegree = Q := by
    simpa only [hQ.leadingCoeff, C_1, one_mul] using Q.eraseLead_add_C_mul_X_pow
  have hcomp : Q.comp p = Q.eraseLead.comp p + p^Q.natDegree := by
    conv_lhs => rw [← htop]
    rw [add_comp, pow_comp, X_comp]
  have hgap : (Q.eraseLead.comp p).natDegree < Q.natDegree*p.natDegree-1 := by
    rw [natDegree_comp]
    have hprev := Nat.mul_le_mul_right p.natDegree Q.eraseLead_natDegree_le
    have hprod : (Q.natDegree-1)*p.natDegree+p.natDegree =
        Q.natDegree*p.natDegree := by
      rw [← Nat.succ_mul, show (Q.natDegree-1).succ = Q.natDegree by omega]
    omega
  have hnext : p.nextCoeff = 0 := (nextCoeff_of_natDegree_pos (by omega)).trans hc
  unfold IsCentered
  rw [natDegree_comp, hcomp, coeff_add, coeff_eq_zero_of_natDegree_lt hgap, zero_add,
    ← natDegree_pow p Q.natDegree,
    ← nextCoeff_of_natDegree_pos (by rw [natDegree_pow]; exact Nat.mul_pos hm (by omega)),
    hp.nextCoeff_pow, hnext, nsmul_zero]

/-- All inverse coefficients of orders strictly below the inner degree
are preserved under monic target composition. The two normalized
inverse multipliers need only exist near zero. -/
theorem exterior_multiplier_composition_coeff (p Q : ℂ[X])
    (hp : p.Monic) (hQ : Q.Monic) (hn : 0 < p.natDegree) (hm : 0 < Q.natDegree)
    (g k : ℂ → ℂ) (hg0 : g 0 = 1) (hk0 : k 0 = 1)
    (hga : AnalyticAt ℂ g 0) (hka : AnalyticAt ℂ k 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hk : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial (Q.comp p)) t (k t) = 1)
    {j : ℕ} (hj : j < p.natDegree) :
    PowerSeries.coeff j (analyticTaylorSeries g) =
      PowerSeries.coeff j (analyticTaylorSeries k) := by
  obtain ⟨D, hDa, hD0, hD⟩ := bivariate_analytic_divided_difference
    (homogenizedPolynomial (Q.comp p)) g k hga hka (hg0.trans hk0.symm)
  rw [hg0, homogenizedPolynomial_partial_y_origin _ (hQ.comp hp hn.ne'), natDegree_comp] at hD0
  have hDne : D 0 ≠ 0 := hD0 ▸ Nat.cast_ne_zero.mpr (Nat.mul_pos hm hn).ne'
  let B : ℂ → ℂ := fun t => Q.reverse.divX.eval (t^p.natDegree)
  have hB : AnalyticAt ℂ B 0 :=
    (AnalyticOnNhd.eval_polynomial Q.reverse.divX _ (Set.mem_univ _)).comp (analyticAt_id.pow _)
  have hQ0 : Q.reverse.coeff 0 = 1 := by rw [coeff_zero_reverse, hQ.leadingCoeff]
  have hrev (t : ℂ) : Q.reverse.eval (t^p.natDegree) =
      t^p.natDegree * B t + 1 := by
    have he := congrArg (fun q : ℂ[X] => q.eval (t^p.natDegree)) Q.reverse.X_mul_divX_add
    simpa only [eval_add, eval_mul, eval_X, eval_C, hQ0] using he.symm
  have he : (fun t => g t-k t) =ᶠ[𝓝 (0:ℂ)] (fun t => t^p.natDegree*(B t/D t)) := by
    filter_upwards [hg, hk, hDa.continuousAt.eventually_ne hDne] with t hg' hk' hdt
    have hd := hD t
    rw [hk', homogenized_comp_eval p Q hp hQ hn, hg', homogenizedPolynomial_eval_one Q hQ,
      hrev] at hd
    rw [← mul_div_assoc, eq_div_iff hdt]
    linear_combination -hd
  have hs := analyticTaylorSeries_congr _ _ he
  rw [analyticTaylorSeries_sub g k hga hka,
    analyticTaylorSeries_mul (fun t : ℂ => t^p.natDegree) (fun t => B t/D t)
      (analyticAt_id.pow _) (hB.div hDa hDne),
    analyticTaylorSeries_pow (fun t : ℂ => t) analyticAt_id, analyticTaylorSeries_id] at hs
  have h := congrArg (PowerSeries.coeff j) hs
  simpa only [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_lt hj),
    sub_eq_zero] using h

end EHP
