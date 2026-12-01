import New.Colmez.RealWhittaker
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The real place of the derivative series: the Mellin transform of the Whittaker derivative

Yuan–Zhang, *On the averaged Colmez conjecture*, §7.2, item (1) before Lemma 7.6, and
[YZZ] Proposition 6.15. At a real place the derivative at `s = 0` of the Whittaker function of
the weight-one Eisenstein section at a negative frequency is an exponential integral
(`hasDerivAt_realWhittaker_of_neg`). The holomorphic projection integrates it against
`y ^ s * e^{-2 π a y}` over `y > 0`, and the result is the function

  `k_{v,s}(y) = Γ(s+1) / (2 (4π)^s) · ∫_1^∞ dt / (t (1 - λ t)^{s+1})`,  `λ = q(y₂)/q(y) < 0`

of the source. This file proves the two steps of analysis behind it.

* `integral_exp_div_add`: `∫_0^∞ e^{-2τ}/(τ + C) dτ = e^{2C} ∫_1^∞ e^{-2Ct} dt/t`.
* `integral_cpow_mul_exp_mul_expInt`: for `A, c > 0` and `Re s > -1`,
  `∫_0^∞ y^s e^{-Ay} (∫_1^∞ e^{-Acyt} dt/t) dy = Γ(s+1) ∫_1^∞ (1/(A(1+ct)))^{s+1} dt/t`
  (Tonelli and the Gamma integral).
* `deriv_realWhittaker_of_neg`: the derivative at `0` at a negative frequency in the form
  `π e^{-2πa} ∫_1^∞ e^{4πat} dt/t`.
* `integral_cpow_mul_deriv_realWhittaker`: the Mellin transform of the real-place term.
* `realProjKernel`, `integral_cpow_mul_deriv_realWhittaker_eq_kernel`: the same in terms of the
  source's `k_{v,s}`: it is `a^{-s}/(2a) · k_{v,s}(λ)` with `λ = -c`.
-/

noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped Real

namespace ERH.Colmez

/-- The exponential integral in its two forms. -/
theorem integral_exp_div_add {C : ℝ} (hC : 0 < C) :
    ∫ τ in Ioi (0 : ℝ), Real.exp (-(2 * τ)) / (τ + C) =
      Real.exp (2 * C) * ∫ t in Ioi (1 : ℝ), Real.exp (-(2 * C * t)) / t := by
  set g : ℝ → ℝ := fun x ↦ Real.exp (-(2 * (x - C))) / x with hg
  have h1 : ∫ τ in Ioi (0 : ℝ), Real.exp (-(2 * τ)) / (τ + C) = ∫ x in Ioi C, g x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (fun x ↦ (Ioi C).indicator g x) C]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    change (Ioi (0 : ℝ)).indicator _ τ = (Ioi C).indicator g (τ + C)
    by_cases hτ : 0 < τ
    · rw [indicator_of_mem (mem_Ioi.2 hτ), indicator_of_mem (mem_Ioi.2 (by linarith))]
      simp [hg]
    · rw [indicator_of_notMem (by simpa using hτ), indicator_of_notMem (by simp; linarith)]
  have h2 := integral_comp_mul_left_Ioi g 1 hC
  rw [mul_one, smul_eq_mul] at h2
  have h3 : ∫ t in Ioi (1 : ℝ), g (C * t) =
      C⁻¹ * (Real.exp (2 * C) * ∫ t in Ioi (1 : ℝ), Real.exp (-(2 * C * t)) / t) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (zero_lt_one.trans (mem_Ioi.1 ht)).ne'
    simp only [hg]
    rw [show -(2 * (C * t - C)) = 2 * C + -(2 * C * t) by ring, Real.exp_add]
    field_simp
  rw [h1]
  exact mul_left_cancel₀ (inv_ne_zero hC.ne') (h2.symm.trans h3)

/-- The integrand of the double integral. -/
private def projKernel (A c : ℝ) (s : ℂ) (y t : ℝ) : ℂ :=
  (y : ℂ) ^ s * cexp (-(((A * (1 + c * t) : ℝ) : ℂ) * y)) / t

private lemma norm_projKernel (A c : ℝ) (s : ℂ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    ‖projKernel A c s y t‖ = y ^ s.re * Real.exp (-(A * (1 + c * t) * y)) / t := by
  rw [projKernel, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_exp,
    Complex.norm_real, Real.norm_of_nonneg ht.le]
  congr 3
  simp

private lemma continuousOn_projKernel (A c : ℝ) (s : ℂ) :
    ContinuousOn (Function.uncurry (projKernel A c s)) (Ioi 0 ×ˢ Ioi 1) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ s) (Ioi 0 ×ˢ Ioi 1) :=
    (continuousOn_ofReal_cpow s).comp continuous_fst.continuousOn fun p hp ↦ hp.1
  have h2 : Continuous (fun p : ℝ × ℝ ↦ cexp (-(((A * (1 + c * p.2) : ℝ) : ℂ) * p.1))) := by
    fun_prop
  have h3 : Continuous (fun p : ℝ × ℝ ↦ ((p.2 : ℝ) : ℂ)) := by fun_prop
  refine ((h1.mul h2.continuousOn).div h3.continuousOn fun p hp ↦ ?_)
  exact ofReal_ne_zero.2 (zero_lt_one.trans (mem_Ioi.1 hp.2)).ne'

private lemma integrableOn_projKernel_left {A c : ℝ} (hA : 0 < A) (hc : 0 < c) {s : ℂ}
    (hs : -1 < s.re) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y ↦ projKernel A c s y t) (Ioi 0) := by
  have hr : 0 < A * (1 + c * t) := by positivity
  have hb := (integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one hr).div_const t
  refine Integrable.mono' hb ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) measurableSet_Ioi
    have h1 : ContinuousWithinAt (fun y : ℝ ↦ (y : ℂ) ^ s) (Ioi 0) y := continuousOn_ofReal_cpow s y hy
    have h2 : Continuous (fun y : ℝ ↦ cexp (-(((A * (1 + c * t) : ℝ) : ℂ) * y))) := by fun_prop
    exact (h1.mul h2.continuousWithinAt).div_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_projKernel A c s hy ht, Real.rpow_one, neg_mul]

private lemma integral_norm_projKernel {A c : ℝ} (hA : 0 < A) (hc : 0 < c) {s : ℂ}
    (hs : -1 < s.re) {t : ℝ} (ht : 0 < t) :
    ∫ y in Ioi (0 : ℝ), ‖projKernel A c s y t‖ =
      (1 / (A * (1 + c * t))) ^ (s.re + 1) * Real.Gamma (s.re + 1) / t := by
  have hr : 0 < A * (1 + c * t) := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s.re + 1) (by linarith) hr
  rw [add_sub_cancel_right] at h
  rw [← h, ← integral_div]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ norm_projKernel A c s hy ht

private lemma integrable_projKernel {A c : ℝ} (hA : 0 < A) (hc : 0 < c) {s : ℂ}
    (hs : -1 < s.re) :
    Integrable (Function.uncurry (projKernel A c s))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (1 : ℝ)))) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry (projKernel A c s))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (1 : ℝ)))) := by
    rw [Measure.prod_restrict]
    exact (continuousOn_projKernel A c s).aestronglyMeasurable
      (measurableSet_Ioi.prod measurableSet_Ioi)
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integrableOn_projKernel_left hA hc hs (zero_lt_one.trans (mem_Ioi.1 ht))
  · have hσ : 0 < s.re + 1 := by linarith
    have hdom : IntegrableOn (fun t : ℝ ↦ (1 / (A * c)) ^ (s.re + 1) * Real.Gamma (s.re + 1) *
        t ^ (-(s.re + 1) - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    have heq : ∀ t ∈ Ioi (1 : ℝ), ∫ y in Ioi (0 : ℝ), ‖projKernel A c s y t‖ =
        (1 / (A * (1 + c * t))) ^ (s.re + 1) * Real.Gamma (s.re + 1) / t := fun t ht ↦
      integral_norm_projKernel hA hc hs (zero_lt_one.trans (mem_Ioi.1 ht))
    refine Integrable.mono' hdom ?_ ?_
    · have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖Function.uncurry (projKernel A c s) p‖)
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (1 : ℝ)))) := hmeas.norm
      exact hm2.prod_swap.integral_prod_right'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans (mem_Ioi.1 ht)
      have hG : 0 < Real.Gamma (s.re + 1) := Real.Gamma_pos_of_pos hσ
      rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ norm_nonneg _)]
      change ∫ y in Ioi (0 : ℝ), ‖projKernel A c s y t‖ ≤ _
      rw [heq t ht, Real.rpow_sub_one ht0.ne', Real.rpow_neg ht0.le]
      have hle : (1 / (A * (1 + c * t))) ^ (s.re + 1) ≤
          (1 / (A * c)) ^ (s.re + 1) * (t ^ (s.re + 1))⁻¹ := by
        rw [← Real.inv_rpow ht0.le, ← Real.mul_rpow (by positivity) (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ hσ.le
        rw [one_div, one_div, ← mul_inv]
        exact inv_anti₀ (by positivity) (by nlinarith [mul_pos hA hc, mul_pos (mul_pos hA hc) ht0])
      calc (1 / (A * (1 + c * t))) ^ (s.re + 1) * Real.Gamma (s.re + 1) / t
          ≤ ((1 / (A * c)) ^ (s.re + 1) * (t ^ (s.re + 1))⁻¹) * Real.Gamma (s.re + 1) / t := by
            gcongr
        _ = _ := by ring

/-- **The Mellin transform of the exponential integral** (Tonelli and the Gamma integral). -/
theorem integral_cpow_mul_exp_mul_expInt {A c : ℝ} (hA : 0 < A) (hc : 0 < c) {s : ℂ}
    (hs : -1 < s.re) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ s * cexp (-((A : ℂ) * y)) *
        ((∫ t in Ioi (1 : ℝ), Real.exp (-(A * c * y * t)) / t : ℝ) : ℂ) =
      Gamma (s + 1) *
        ∫ t in Ioi (1 : ℝ), (1 / ((A * (1 + c * t) : ℝ) : ℂ)) ^ (s + 1) / t := by
  have hswap := integral_integral_swap (integrable_projKernel hA hc hs)
  have hL : ∀ y : ℝ, ∫ t in Ioi (1 : ℝ), projKernel A c s y t =
      (y : ℂ) ^ s * cexp (-((A : ℂ) * y)) *
        ((∫ t in Ioi (1 : ℝ), Real.exp (-(A * c * y * t)) / t : ℝ) : ℂ) := fun y ↦ by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [projKernel]
    push_cast
    rw [show -((A * (1 + c * t) : ℂ) * y) = -((A : ℂ) * y) + -(A * c * y * t) by ring, Complex.exp_add]
    ring
  have hR : ∀ t ∈ Ioi (1 : ℝ), ∫ y in Ioi (0 : ℝ), projKernel A c s y t =
      Gamma (s + 1) * ((1 / ((A * (1 + c * t) : ℝ) : ℂ)) ^ (s + 1) / t) := fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans (mem_Ioi.1 ht)
    have hr : 0 < A * (1 + c * t) := by positivity
    have h := integral_cpow_mul_exp_neg_mul_Ioi (a := s + 1)
      (by rw [add_re, one_re]; linarith) hr
    rw [add_sub_cancel_right] at h
    simp only [projKernel]
    rw [integral_div, h]
    ring
  calc _ = ∫ y in Ioi (0 : ℝ), ∫ t in Ioi (1 : ℝ), projKernel A c s y t :=
        integral_congr_ae (Eventually.of_forall fun y ↦ (hL y).symm)
    _ = ∫ t in Ioi (1 : ℝ), ∫ y in Ioi (0 : ℝ), projKernel A c s y t := hswap
    _ = ∫ t in Ioi (1 : ℝ), Gamma (s + 1) * ((1 / ((A * (1 + c * t) : ℝ) : ℂ)) ^ (s + 1) / t) :=
        setIntegral_congr_fun measurableSet_Ioi hR
    _ = _ := integral_const_mul _ _

/-- The derivative at `s = 0` of the Whittaker function at a negative frequency, as an
exponential integral over `t > 1`. -/
theorem deriv_realWhittaker_of_neg {a : ℝ} (ha : a < 0) :
    deriv (realWhittaker a) 0 =
      π * cexp (-(2 * π * a)) *
        ((∫ t in Ioi (1 : ℝ), Real.exp (-(4 * π * -a * t)) / t : ℝ) : ℂ) := by
  have hC : 0 < -(2 * π * a) := by
    have := mul_pos Real.pi_pos (neg_pos.2 ha)
    linarith
  rw [(hasDerivAt_realWhittaker_of_neg ha).deriv, integral_exp_div_add hC]
  have e : ∀ t : ℝ, Real.exp (-(2 * -(2 * π * a) * t)) / t = Real.exp (-(4 * π * -a * t)) / t :=
    fun t ↦ by ring_nf
  simp only [e]
  push_cast
  rw [mul_assoc, mul_assoc, ← mul_assoc (cexp _), ← Complex.exp_add]
  ring_nf

/-- **The Mellin transform of the real-place term of the derivative series.** For a total
frequency `a > 0` split as `(1 + c) a + (-(c a))` with `c > 0` (so `λ = -c` in the source), the
Gaussian of the positive part times the derivative of the Whittaker function of the negative
part, integrated against `y ^ s e^{-2 π a y}`, is `π Γ(s+1) ∫_1^∞ (4 π a (1 + c t))^{-(s+1)} dt/t`. -/
theorem integral_cpow_mul_deriv_realWhittaker {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {s : ℂ}
    (hs : -1 < s.re) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ s * cexp (-(2 * π * a * y)) *
        (cexp (-(2 * π * ((1 + c) * a) * y)) * deriv (realWhittaker (-(c * a) * y)) 0) =
      π * (Gamma (s + 1) *
        ∫ t in Ioi (1 : ℝ), (1 / ((4 * π * a * (1 + c * t) : ℝ) : ℂ)) ^ (s + 1) / t) := by
  have hA : 0 < 4 * π * a := by positivity
  rw [← integral_cpow_mul_exp_mul_expInt hA hc hs, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy0 : 0 < y := mem_Ioi.1 hy
  have hneg : -(c * a) * y < 0 := by nlinarith [mul_pos (mul_pos hc ha) hy0]
  have e : ∀ t : ℝ, Real.exp (-(4 * π * -(-(c * a) * y) * t)) / t =
      Real.exp (-(4 * π * a * c * y * t)) / t := fun t ↦ by ring_nf
  simp only [deriv_realWhittaker_of_neg hneg, e]
  push_cast
  generalize ((∫ t in Ioi (1 : ℝ), Real.exp (-(4 * π * a * c * y * t)) / t : ℝ) : ℂ) = J
  have hE : cexp (-(2 * π * a * y)) * cexp (-(2 * π * ((1 + c) * a) * y)) *
      cexp (-(2 * π * (-(c * a) * y))) = cexp (-(4 * π * a * y)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  linear_combination ((y : ℂ) ^ s * π * J) * hE

/-- The function `k_{v,s}` of Yuan–Zhang §7.2 (1) at a real place, as a function of
`λ = q(y₂)/q(y) ≤ 0`: `Γ(s+1) / (2 (4π)^s) · ∫_1^∞ dt / (t (1 - λ t)^{s+1})`. -/
def realProjKernel (s : ℂ) (lam : ℝ) : ℂ :=
  Gamma (s + 1) / (2 * (((4 * π : ℝ) : ℂ)) ^ s) *
    ∫ t in Ioi (1 : ℝ), ((t : ℂ) * ((1 - lam * t : ℝ) : ℂ) ^ (s + 1))⁻¹

private lemma one_div_mul_cpow {x a w : ℝ} (hx : 0 < x) (ha : 0 < a) (hw : 0 < w) (s : ℂ) :
    (1 / ((x * a * w : ℝ) : ℂ)) ^ (s + 1) =
      ((x : ℂ) ^ s * (a : ℂ) ^ s * (x * a))⁻¹ * ((w : ℂ) ^ (s + 1))⁻¹ := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  rw [one_div, ← ofReal_inv, ofReal_inv, inv_cpow_ofReal_nonneg (by positivity), ofReal_mul,
    mul_cpow_ofReal_nonneg (by positivity) hw.le, ofReal_mul,
    mul_cpow_ofReal_nonneg hx.le ha.le, cpow_add _ _ hx', cpow_add _ _ ha', cpow_one, cpow_one,
    ← mul_inv]
  congr 1
  ring

/-- **The real-place term of the derivative series after the Mellin transform is the function
`k_{v,s}` of the source**, up to the factor `a^{-s} / (2a)` of the total frequency. -/
theorem integral_cpow_mul_deriv_realWhittaker_eq_kernel {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {s : ℂ} (hs : -1 < s.re) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ s * cexp (-(2 * π * a * y)) *
        (cexp (-(2 * π * ((1 + c) * a) * y)) * deriv (realWhittaker (-(c * a) * y)) 0) =
      (a : ℂ) ^ (-s) / (2 * a) * realProjKernel s (-c) := by
  have hx : (0 : ℝ) < 4 * π := by positivity
  have hx' : (((4 * π : ℝ) : ℂ)) ^ s ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h ↦ (ofReal_ne_zero.2 hx.ne') h.1
  have ha' : (a : ℂ) ^ s ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h ↦ (ofReal_ne_zero.2 ha.ne') h.1
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have key : ∫ t in Ioi (1 : ℝ), (1 / ((4 * π * a * (1 + c * t) : ℝ) : ℂ)) ^ (s + 1) / t =
      ((((4 * π : ℝ) : ℂ)) ^ s * (a : ℂ) ^ s * (((4 * π : ℝ) : ℂ) * a))⁻¹ *
        ∫ t in Ioi (1 : ℝ), ((t : ℂ) * ((1 - -c * t : ℝ) : ℂ) ^ (s + 1))⁻¹ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans (mem_Ioi.1 ht)
    have hw : 0 < 1 + c * t := by positivity
    rw [one_div_mul_cpow hx ha hw, show (1 - -c * t : ℝ) = 1 + c * t by ring, mul_inv]
    ring
  rw [integral_cpow_mul_deriv_realWhittaker ha hc hs, key, realProjKernel, cpow_neg]
  generalize (∫ t in Ioi (1 : ℝ), ((t : ℂ) * ((1 - -c * t : ℝ) : ℂ) ^ (s + 1))⁻¹) = J
  generalize (((4 * π : ℝ) : ℂ)) ^ s = X at hx' ⊢
  push_cast
  field_simp
  ring

end ERH.Colmez
