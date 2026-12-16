module

public import EHP.AnnularCircleAverage
public import EHP.CircleParseval
public import EHP.ExteriorJacobian
public import EHP.AnalyticTaylorSeries
public import EHP.ComplexAreaSubstitution
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section

open Complex Real Metric Set Finset Filter MeasureTheory
open scoped Topology BigOperators

namespace EHP

theorem circleAverage_reciprocal (f : ℂ → ℝ) (r : ℝ) :
    circleAverage (fun z : ℂ => f z⁻¹) 0 r = circleAverage f 0 r⁻¹ := by
  conv_lhs => rw [circleAverage_eq_circleAverage_zero_one]
  conv_rhs => rw [circleAverage_eq_circleAverage_zero_one]
  simp only [add_zero,mul_inv_rev,Complex.ofReal_inv]
  simpa only [mul_comm] using
    (circleAverage_zero_one_congr_inv (f:=fun z : ℂ => f ((r:ℂ)⁻¹*z)))

/-- The coefficient of order k in the exterior derivative is (1-k) times
the coefficient of order k in the inverse multiplier. -/
theorem exteriorJacobian_taylor_coeff (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    PowerSeries.coeff k (analyticTaylorSeries (exteriorJacobian g)) =
      (1-(k:ℂ))*PowerSeries.coeff k (analyticTaylorSeries g) := by
  change PowerSeries.coeff k (analyticTaylorSeries (fun t => g t-t*deriv g t))=_
  rw [analyticTaylorSeries_sub g (fun t => t*deriv g t) hg (analyticAt_id.mul hg.deriv),
    map_sub,analyticTaylorSeries_id_mul_deriv g hg]
  ring

theorem exterior_area_circle_lower (g : ℂ → ℂ) (hg0 : g 0=1)
    (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1)) (r : ℝ) (hr : 1<r) (N : ℕ) :
    1+∑ j∈range N, (j+1:ℝ)^2 * ‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2 *
      r⁻¹^(2*(j+2)) ≤ circleAverage (fun z : ℂ => ‖exteriorJacobian g z⁻¹‖^2) 0 r := by
  rw [circleAverage_reciprocal (fun z => ‖exteriorJacobian g z‖^2) r]
  have hr0 := zero_lt_one.trans hr
  have hf := (exteriorJacobian_analytic g hg).mono
    (closedBall_subset_ball ((inv_lt_one₀ hr0).mpr hr))
  have H := analytic_circle_parseval (exteriorJacobian g) _ (inv_pos.mpr hr0) hf
  have h := H.summable.sum_le_tsum (range (2+N)) (fun j _ => by positivity)
  rw [H.tsum_eq,Finset.sum_range_add] at h
  have hag := hg _ (mem_ball_self zero_lt_one)
  have he (j : ℕ) : iteratedDeriv (2+j) (exteriorJacobian g) 0 / ((2+j).factorial:ℂ) =
      -(j+1:ℂ)*PowerSeries.coeff (j+2) (analyticTaylorSeries g) := by
    rw [← analyticTaylorSeries_coeff,exteriorJacobian_taylor_coeff g hag,
      show 2+j=j+2 by omega]
    push_cast; ring
  have hz := (exteriorJacobian_hasDerivAt_zero g hag).deriv
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,iteratedDeriv_zero,
    iteratedDeriv_one,zero_add,add_zero,mul_zero,pow_zero,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,div_one,hz,norm_zero,zero_pow (by decide : 2≠0),zero_mul,mul_one] at h
  have e0 : exteriorJacobian g 0=1 := by simp [exteriorJacobian,hg0]
  simp only [e0,norm_one,one_pow] at h
  apply le_of_eq_of_le _ h
  congr 1
  apply sum_congr rfl
  intro j _
  rw [he,norm_mul,norm_neg,mul_pow,show 2+j=j+2 by omega]
  have hj : ‖(j:ℂ)+1‖=(j:ℝ)+1 := by
    have hreal : (j:ℂ)+1=(((j:ℝ)+1:ℝ):ℂ) := by push_cast; rfl
    rw [hreal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [hj]

/-- Integrating an individual nonconstant Laurent mode gives its
contribution to the area between two level curves. -/
theorem integral_exterior_area_mode (j : ℕ) (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b, 2*x*(j+1:ℝ)^2 * x⁻¹^(2*(j+2))) =
      (j+1:ℝ)*(a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1))) := by
  let m : ℤ := -(2*((j:ℤ)+1))-1
  have hm : m≠-1 := by dsimp [m]; omega
  have hzero : (0:ℝ)∉uIcc a b := by rw [uIcc_of_le hab]; exact fun h => (ha.not_ge h.1)
  have he : (∫ x in a..b, 2*x*(j+1:ℝ)^2*x⁻¹^(2*(j+2))) =
      2*(j+1:ℝ)^2*(∫ x in a..b, x^m) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x≠0 := (ha.trans_le hx.1).ne'
    have hz : x*x⁻¹^(2*(j+2))=x^m := by
      calc
        _ = x^(1:ℤ) * x^(-((2*(j+2):ℕ):ℤ)) := by
          rw [zpow_one,zpow_neg,zpow_natCast,inv_pow]
        _ = _ := by rw [←zpow_add₀ hx0]; congr 1
    linear_combination 2*((j:ℝ)+1)^2*hz
  rw [he,integral_zpow (.inr ⟨hm,hzero⟩)]
  have hme : m+1=-((2*(j+1):ℕ):ℤ) := by dsimp [m]; omega
  rw [hme,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,inv_pow,inv_pow]
  dsimp only [m]; push_cast
  field_simp; ring

end EHP
