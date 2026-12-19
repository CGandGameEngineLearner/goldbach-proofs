module

public import EHP.CenteredBetaGenerating

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Filter Finset Complex
open scoped Topology ENNReal

namespace EHP

def natBetaDensity (m q:ℕ) (x:ℝ) : ℝ := x^m*(1-x)^q/natBetaIntegral m q

def inverseBetaCenteredIntegrand (m q:ℕ) (w:Fin m→ℂ) (x:ℝ) : ℂ :=
  (natBetaDensity m q x:ℂ)*
    ∏ i,(1-w i*((m:ℂ)/(((m:ℂ)+q+1)*x)-1))

theorem natBetaDensity_nonneg (m q:ℕ) (x:ℝ) (hx:x∈Icc (0:ℝ) 1) :
    0≤natBetaDensity m q x := by
  unfold natBetaDensity
  exact div_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
    (natBetaIntegral_pos _ _).le

theorem natBetaDensity_integral (m q:ℕ) :
    (∫ x in (0:ℝ)..1,natBetaDensity m q x)=1 := by
  unfold natBetaDensity
  rw [intervalIntegral.integral_div]
  exact div_self (natBetaIntegral_pos m q).ne'

theorem inverseBetaCenteredIntegrand_eq (m q:ℕ) (w:Fin m→ℂ) (x:ℝ) (hx:x≠0) :
    inverseBetaCenteredIntegrand m q w x=
      ((1-(x:ℂ))^q*∏ i,((x:ℂ)-w i*((m:ℂ)/(m+q+1)-x)))/(natBetaIntegral m q:ℂ) := by
  have hxC : (x:ℂ)≠0 := by exact_mod_cast hx
  have hN : (m:ℂ)+q+1≠0 := by
    have hr : (m:ℝ)+q+1≠0 := by positivity
    exact_mod_cast hr
  have hprod : (x:ℂ)^m*(∏ i,(1-w i*((m:ℂ)/(((m:ℂ)+q+1)*x)-1)))=
      ∏ i,((x:ℂ)-w i*((m:ℂ)/(m+q+1)-x)) := by
    calc
      _=∏ i:Fin m,(x:ℂ)*(1-w i*((m:ℂ)/(((m:ℂ)+q+1)*x)-1)) := by
        rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
      _=_ := by
        apply Finset.prod_congr rfl
        intro i _
        field_simp
  unfold inverseBetaCenteredIntegrand natBetaDensity
  push_cast
  rw [← hprod]
  ring

theorem inverseBetaCenteredIntegrand_integrable (m q:ℕ) (w:Fin m→ℂ) :
    IntervalIntegrable (inverseBetaCenteredIntegrand m q w) volume 0 1 := by
  have hc : Continuous (fun x:ℝ =>
      ((1-(x:ℂ))^q*∏ i,((x:ℂ)-w i*((m:ℂ)/(m+q+1)-x)))/(natBetaIntegral m q:ℂ)) := by fun_prop
  apply (hc.intervalIntegrable 0 1).congr_uIoo
  intro x hx
  have hx' : x∈Ioo (0:ℝ) 1 := by simpa only [uIoo_of_le zero_le_one] using hx
  exact (inverseBetaCenteredIntegrand_eq m q w x hx'.1.ne').symm

theorem inverseBetaCenteredIntegrand_integral (m q:ℕ) (w:Fin m→ℂ) :
    (∫ x in (0:ℝ)..1,inverseBetaCenteredIntegrand m q w x)=centeredBetaProduct m q w := by
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    (fun x hx => inverseBetaCenteredIntegrand_eq m q w x hx.1.ne'),intervalIntegral.integral_div]
  rfl

/-- The full inverse-beta product estimate. The integral uses the actual
normalized beta density; the singular-looking product is proved integrable. -/
theorem inverse_beta_product_bound (n k:ℕ) (hn:256≤n) (hk:2≤k)
    (hkn:256*k≤33*n) (w:Fin (n-k)→ℂ) (hw:∑ i,‖w i‖≤(46/5:ℝ)) :
    IntervalIntegrable (inverseBetaCenteredIntegrand (n-k) (k-2) w) volume 0 1 ∧
    ‖(∫ x in (0:ℝ)..1,inverseBetaCenteredIntegrand (n-k) (k-2) w x)-1‖<(1/25:ℝ) := by
  refine ⟨inverseBetaCenteredIntegrand_integrable _ _ w,?_⟩
  rw [inverseBetaCenteredIntegrand_integral]
  exact centeredBetaProduct_small_error (n-k) (k-2) (by omega) (by omega) w hw

end EHP
