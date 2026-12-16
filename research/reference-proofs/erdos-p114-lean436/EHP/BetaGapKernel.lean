module

public import EHP.RealBetaIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped Topology

namespace EHP

/-- The real integral remaining after removal of the simple pole of the beta factor. -/
def betaGapIntegral (a : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, (1-u^2)^a / (1+u)

theorem betaGap_power_integrable (a : ℝ) (ha : -1 < a) :
    IntervalIntegrable (fun u : ℝ => (1-u^2)^a) volume 0 1 := by
  have h₁ : IntervalIntegrable (fun u : ℝ => (1-u)^a) volume 0 1 := by
    simpa using realBetaIntegral_convergent 1 (a+1) zero_lt_one (by linarith)
  have h₂ : ContinuousOn (fun u : ℝ => (1+u)^a) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro u hu
    exact ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by linarith [hu.1] : (1+u:ℝ) ≠ 0))).continuousWithinAt
  have hi := h₁.mul_continuousOn h₂
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi ⊢
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [← Real.mul_rpow (sub_nonneg.mpr hu.2.le) (by linarith [hu.1] : (0:ℝ) ≤ 1+u)]
  congr 1
  ring

theorem betaGap_quotient_integrable (a : ℝ) (ha : -1 < a) :
    IntervalIntegrable (fun u : ℝ => (1-u^2)^a/(1+u)) volume 0 1 := by
  simp only [div_eq_mul_inv]
  apply (betaGap_power_integrable a ha).mul_continuousOn
  rw [uIcc_of_le zero_le_one]
  exact (continuousOn_const.add continuousOn_id).inv₀
    (fun u hu => by dsimp; linarith [hu.1])

/-- The square substitution is applied on the open interval; it does not
assign a spurious value to the transformed integrand at zero. -/
theorem beta_half_square_integral (a : ℝ) :
    realBetaIntegral (1/2) (1+a) = 2 * ∫ u in (0:ℝ)..1, (1-u^2)^a := by
  let g : ℝ → ℝ := fun t => t^((1/2:ℝ)-1)*(1-t)^a
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*u) u := by
    simpa using (hasDerivAt_pow 2 u)
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := 1) (g := g) (f := fun u : ℝ => u^2)
    (by fun_prop) (fun u _ => hd u) (fun u hu => by
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
      linarith [hu.1])
  change (∫ u in (0:ℝ)..1, g (u^2) * (2*u)) = ∫ t in (0:ℝ)^2..(1:ℝ)^2, g t at he
  norm_num only [zero_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at he
  rw [realBetaIntegral, show (1:ℝ)+a-1 = a by ring]
  change (∫ t in (0:ℝ)..1, g t) = _
  rw [← he, ← intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only [g]
  rw [show (1/2:ℝ)-1 = -(1/2) by norm_num, Real.rpow_neg (sq_nonneg u),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hu.1.le]
  field_simp [hu.1.ne']

/-- An antiderivative regularizes the beta integral for positive and negative
exponents in a single formula. -/
theorem betaGap_integral_identity (a : ℝ) (ha : -1 < a) :
    (2*a+1) * (∫ u in (0:ℝ)..1, (1-u^2)^a) = 1+2*a*betaGapIntegral a := by
  let f : ℝ → ℝ := fun u => (1-u^2)^(a+1)/(1+u)
  have hc : ContinuousOn f (Icc 0 1) := by
    apply ContinuousOn.div
    · exact (continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
        (fun _ _ => Or.inr (by linarith))
    · fun_prop
    · intro u hu
      dsimp
      linarith [hu.1]
  have hf (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      HasDerivAt f (2*a*((1-u^2)^a/(1+u)) - (2*a+1)*(1-u^2)^a) u := by
    have hpos : 0 < 1-u^2 := by nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0<1+u by linarith [hu.1])]
    have hden : 1+u ≠ 0 := by linarith [hu.1]
    have h₁ := ((hasDerivAt_pow 2 u).const_sub 1).rpow_const (p := a+1) (Or.inl hpos.ne')
    have h₂ := (hasDerivAt_id u).const_add 1
    convert! h₁.div h₂ hden using 1
    simp only [id_eq, add_sub_cancel_right, Real.rpow_add_one hpos.ne', Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_one]
    field_simp [hden]
    ring
  have hi := betaGap_power_integrable a ha
  have hk := betaGap_quotient_integrable a ha
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hf
    ((hk.const_mul (2*a)).sub (hi.const_mul (2*a+1)))
  rw [intervalIntegral.integral_sub (hk.const_mul _) (hi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at he
  have hf₀ : f 0 = 1 := by simp [f]
  have hf₁ : f 1 = 0 := by simp [f, Real.zero_rpow (by linarith : a+1 ≠ 0)]
  rw [hf₀, hf₁] at he
  unfold betaGapIntegral
  linarith

end EHP
