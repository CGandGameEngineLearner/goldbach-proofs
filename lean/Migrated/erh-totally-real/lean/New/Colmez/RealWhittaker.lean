import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Whittaker function of the weight-one Eisenstein section at a real place

Source: Yuan–Zhang, *On the averaged Colmez conjecture*, §6.1 and §7.1 (the archimedean terms
of the derivative of the Eisenstein series; the formulas are those of [YZZ, Proposition 2.11]).

The section of the weight-one Eisenstein series at a real place, on `w n(b)`, is (up to the
constant `-i`, see `New/Colmez/RealWhittakerSection.lean`)

`realEisSec s b = (1 + i b)^(-(s/2+1)) (1 - i b)^(-s/2) = (1 + b²)^(-s/2) / (1 + i b)`,

and its Whittaker integral is `W_a(s) = ∫ realEisSec s b · e^{2π i a b} db`.

## Main results

* `integral_gammaInt`: `∫_0^∞ t^(α-1) e^{-(1+iy)t} dt = Γ(α) (1+iy)^(-α)` for `Re α > 0`
  (the Gamma integral with a complex rate; Mathlib has real rates only).
* `integral_one_add_I_mul_cpow_mul_cexp`: Fourier inversion,
  `∫ (1+ib)^(-α) e^{ibc} db = 2π/Γ(α) · c^(α-1) e^{-c} 1_{c>0}` for `Re α > 1`.
* `integral_realEisSec_mul_cexp`: for `Re s > 0`, `W_a(s)` as a Gamma-type integral.
* `integral_realEisSec`: `W_0(s) = √π Γ((s+1)/2) / Γ(s/2+1)` (the intertwining constant, the
  formula in Gamma functions quoted in the proof of Yuan–Zhang, Lemma 7.6 (1); the comparison
  with their normalising factor is not made here).
* `realWhittaker a s`: a function of `s ∈ ℂ`, defined by integrals that converge near `s = 0`;
  `integral_realEisSec_mul_cexp_eq_realWhittaker`: `W_a(s) = realWhittaker a s` for `Re s > 0`,
  `a ≠ 0`; `continuousAt_realWhittaker`: it is continuous at `s = 0`.
* `realWhittaker_zero_of_pos`: `realWhittaker a 0 = 2π e^{-2πa}` for `a > 0`.
* `realWhittaker_zero_of_neg`, `hasDerivAt_realWhittaker_of_neg`: for `a < 0` the value at
  `s = 0` is `0` and the derivative there is `π e^{2πa} ∫_0^∞ e^{-2t} / (t + 2π|a|) dt`
  (`= π e^{-2πa} E₁(4π|a|)`).
* `integral_realEisSec_neg_mul_cexp`: the reflected section (negative definite form) has the
  Whittaker integral `realWhittaker (-a) s`.
-/

open Complex MeasureTheory Set Filter Topology

open scoped FourierTransform Real

namespace ERH.Colmez

/-! ### The Gamma integral with a complex rate `1 + i y` -/

section GammaComplexRate

/-- The integrand `t ^ (α - 1) * exp (-(1 + i y) t)`. -/
noncomputable def gammaInt (α : ℂ) (y t : ℝ) : ℂ :=
  (t : ℂ) ^ (α - 1) * cexp (-((1 + I * y) * t))

lemma norm_cexp_neg_rate (y t : ℝ) : ‖cexp (-((1 + I * (y : ℂ)) * t))‖ = Real.exp (-t) := by
  rw [Complex.norm_exp]
  congr 1
  simp

lemma norm_gammaInt (α : ℂ) (y : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖gammaInt α y t‖ = t ^ (α.re - 1) * Real.exp (-t) := by
  rw [gammaInt, norm_mul, norm_cexp_neg_rate, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp

lemma continuousOn_gammaInt (α : ℂ) (y : ℝ) : ContinuousOn (gammaInt α y) (Ioi 0) := by
  refine ContinuousOn.mul (fun t ht ↦ ?_) (by fun_prop)
  exact ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 ht)).comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

lemma integrableOn_gammaInt {α : ℂ} (hα : 0 < α.re) (y : ℝ) :
    IntegrableOn (gammaInt α y) (Ioi 0) := by
  refine Integrable.mono' (Real.GammaIntegral_convergent hα)
    ((continuousOn_gammaInt α y).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_gammaInt α y ht, mul_comm]

lemma cpow_succ_sub_one {t : ℝ} (ht : 0 < t) (α : ℂ) :
    (t : ℂ) ^ (α + 1 - 1) = (t : ℂ) ^ (α - 1) * t := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  rw [show α + 1 - 1 = α - 1 + 1 by ring, cpow_add _ _ ht', cpow_one]

lemma cpow_eq_sub_one_mul {t : ℝ} (ht : 0 < t) (α : ℂ) :
    (t : ℂ) ^ α = (t : ℂ) ^ (α - 1) * t := by
  rw [← cpow_succ_sub_one ht, add_sub_cancel_right]

/-- Differentiation in `y` under the integral. -/
lemma hasDerivAt_integral_gammaInt {α : ℂ} (hα : 0 < α.re) (y₀ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∫ t in Ioi 0, gammaInt α y t)
      (∫ t in Ioi 0, -I * gammaInt (α + 1) y₀ t) y₀ := by
  have hα1 : 0 < (α + 1).re := by
    simp only [add_re, one_re]
    linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun y t ↦ gammaInt α y t) (F' := fun y t ↦ -I * gammaInt (α + 1) y t)
    (bound := fun t ↦ t ^ α.re * Real.exp (-t)) (s := univ) univ_mem
    (Eventually.of_forall fun y ↦ (integrableOn_gammaInt hα y).aestronglyMeasurable)
    (integrableOn_gammaInt hα y₀)
    ((integrableOn_gammaInt hα1 y₀).const_mul (-I)).aestronglyMeasurable ?_ ?_ ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y _
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_gammaInt _ _ ht]
    simp
  · have h := Real.GammaIntegral_convergent (s := α.re + 1) (by linarith)
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [mul_comm]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y _
    have h1 : HasDerivAt (fun y : ℝ ↦ -((1 + I * (y : ℂ)) * t)) (-(I * t)) y := by
      have h0 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
      have h00 : HasDerivAt (fun y : ℝ ↦ -((1 + I * (y : ℂ)) * t)) (-(I * 1 * (t : ℂ))) y :=
        (((h0.const_mul I).const_add 1).mul_const (t : ℂ)).neg
      convert h00 using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ ↦ gammaInt α y t)
        ((t : ℂ) ^ (α - 1) * (cexp (-((1 + I * (y : ℂ)) * t)) * -(I * t))) y :=
      (h1.cexp).const_mul ((t : ℂ) ^ (α - 1))
    refine h2.congr_deriv ?_
    change _ = -I * ((t : ℂ) ^ (α + 1 - 1) * cexp (-((1 + I * (y : ℂ)) * t)))
    rw [cpow_succ_sub_one ht]
    ring

/-- Integration by parts: `(1 + i y) ∫ t^α e^{-(1+iy)t} = α ∫ t^(α-1) e^{-(1+iy)t}`. -/
lemma rate_mul_integral_gammaInt_succ {α : ℂ} (hα : 0 < α.re) (y : ℝ) :
    (1 + I * y) * ∫ t in Ioi 0, gammaInt (α + 1) y t = α * ∫ t in Ioi 0, gammaInt α y t := by
  have hα1 : 0 < (α + 1).re := by
    simp only [add_re, one_re]
    linarith
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ α * cexp (-((1 + I * y) * t))
  let f' : ℝ → ℂ := fun t ↦ α * gammaInt α y t - (1 + I * y) * gammaInt (α + 1) y t
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    have : Continuous f := (Complex.continuous_ofReal_cpow_const hα).mul (by fun_prop)
    exact this.continuousWithinAt
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ α) (α * (t : ℂ) ^ (α - 1)) t := by
      have := ((hasDerivAt_id (t : ℂ)).cpow_const (c := α)
        (Complex.ofReal_mem_slitPlane.2 ht0)).comp_ofReal
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ ↦ cexp (-((1 + I * y) * (t : ℂ))))
        (cexp (-((1 + I * y) * (t : ℂ))) * -(1 + I * y)) t := by
      have h0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      have h3 : HasDerivAt (fun t : ℝ ↦ -((1 + I * y) * (t : ℂ))) (-((1 + I * y) * 1)) t :=
        (h0.const_mul (1 + I * (y : ℂ))).neg
      convert h3.cexp using 1
      ring
    have h5 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ α * cexp (-((1 + I * y) * (t : ℂ))))
        (α * (t : ℂ) ^ (α - 1) * cexp (-((1 + I * y) * (t : ℂ))) +
          (t : ℂ) ^ α * (cexp (-((1 + I * y) * (t : ℂ))) * -(1 + I * y))) t := h1.mul h2
    refine h5.congr_deriv ?_
    simp only [f', gammaInt, cpow_succ_sub_one ht0, cpow_eq_sub_one_mul ht0 α]
    ring
  have hint : IntegrableOn f' (Ioi 0) :=
    ((integrableOn_gammaInt hα y).const_mul α).sub
      ((integrableOn_gammaInt hα1 y).const_mul (1 + I * y))
  have htend : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α.re 1 one_pos
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [f, norm_mul, norm_cexp_neg_rate, Complex.norm_cpow_eq_rpow_re_of_pos ht, neg_mul,
      one_mul]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hf0 : f 0 = 0 := by
    change ((0 : ℝ) : ℂ) ^ α * _ = 0
    rw [Complex.ofReal_zero, Complex.zero_cpow hα0, zero_mul]
  rw [hf0, sub_zero] at h
  have h4 : ∫ t in Ioi 0, f' t = α * (∫ t in Ioi 0, gammaInt α y t) -
      (1 + I * y) * (∫ t in Ioi 0, gammaInt (α + 1) y t) := by
    simp only [f']
    rw [integral_sub ((integrableOn_gammaInt hα y).const_mul α)
      ((integrableOn_gammaInt hα1 y).const_mul (1 + I * y)), integral_const_mul,
      integral_const_mul]
  rw [h4] at h
  exact (sub_eq_zero.1 h).symm

/-- **The Gamma integral with the complex rate `1 + i y`**:
`∫₀^∞ t^(α-1) e^{-(1+iy)t} dt = Γ(α) (1+iy)^(-α)` for `Re α > 0` and real `y`. -/
theorem integral_gammaInt {α : ℂ} (hα : 0 < α.re) (y : ℝ) :
    ∫ t in Ioi 0, gammaInt α y t = Gamma α * (1 + I * y) ^ (-α) := by
  have hz : ∀ y : ℝ, (1 + I * (y : ℂ)) ≠ 0 := fun y h ↦ by
    have := congrArg Complex.re h
    simp at this
  have hslit : ∀ y : ℝ, (1 + I * (y : ℂ)) ∈ slitPlane := fun y ↦ Or.inl (by simp)
  let M : ℝ → ℂ := fun y ↦ (∫ t in Ioi 0, gammaInt α y t) * (1 + I * (y : ℂ)) ^ α
  have hM : ∀ y : ℝ, HasDerivAt M 0 y := by
    intro y
    have h1 := hasDerivAt_integral_gammaInt hα y
    rw [integral_const_mul] at h1
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 + I * (y : ℂ)) ^ α)
        (α * (1 + I * (y : ℂ)) ^ (α - 1) * I) y := by
      have h0 : HasDerivAt (fun z : ℂ ↦ 1 + I * z) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).const_mul I).const_add 1
      have := (h0.cpow_const (c := α) (hslit y)).comp_ofReal
      simpa using this
    have h3 := h1.mul h2
    have e : (1 + I * (y : ℂ)) ^ α = (1 + I * (y : ℂ)) ^ (α - 1) * (1 + I * (y : ℂ)) := by
      conv_lhs => rw [show α = α - 1 + 1 by ring]
      rw [cpow_add _ _ (hz y), cpow_one]
    have hibp := rate_mul_integral_gammaInt_succ hα y
    convert h3 using 1
    rw [e]
    linear_combination (I * (1 + I * (y : ℂ)) ^ (α - 1)) * hibp
  have hconst : M y = M 0 :=
    is_const_of_deriv_eq_zero (fun y ↦ (hM y).differentiableAt) (fun y ↦ (hM y).deriv) y 0
  have hM0 : M 0 = Gamma α := by
    simp only [M, Complex.ofReal_zero, mul_zero, add_zero, one_cpow, mul_one]
    rw [Complex.Gamma_eq_integral hα, Complex.GammaIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [gammaInt, mul_comm]
  have hne : (1 + I * (y : ℂ)) ^ α ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h ↦ hz y h.1
  rw [cpow_neg, ← div_eq_mul_inv, eq_div_iff hne, ← hM0, ← hconst]

end GammaComplexRate

/-- The function `t ↦ t ^ (α - 1) * exp (-t)` on the positive reals, extended by zero. -/
noncomputable def gammaKernel (α : ℂ) (t : ℝ) : ℂ :=
  if 0 < t then (t : ℂ) ^ (α - 1) * cexp (-(t : ℂ)) else 0

lemma gammaKernel_eq_indicator (α : ℂ) :
    gammaKernel α = (Ioi (0 : ℝ)).indicator fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * cexp (-(t : ℂ)) := by
  funext t
  simp [gammaKernel, indicator, mem_Ioi]

lemma integrable_gammaKernel {α : ℂ} (hα : 0 < α.re) : Integrable (gammaKernel α) := by
  rw [gammaKernel_eq_indicator, integrable_indicator_iff measurableSet_Ioi]
  refine (Complex.GammaIntegral_convergent hα).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp [mul_comm]

lemma arg_one_add_I_mul_ne_pi (x : ℝ) : arg (1 + I * x) ≠ π := by
  intro h
  rw [Complex.arg_eq_pi_iff] at h
  simp at h
  linarith [h.1]

lemma one_add_I_mul_ne_zero (x : ℝ) : (1 + I * x : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- The Fourier transform of the kernel of the Gamma function. -/
lemma fourier_gammaKernel {α : ℂ} (hα : 0 < α.re) (ξ : ℝ) :
    𝓕 (gammaKernel α) ξ = Gamma α * (1 + I * ((2 * π * ξ : ℝ) : ℂ)) ^ (-α) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 : (fun v : ℝ ↦ cexp (((-2 * π * v * ξ : ℝ) : ℂ) * I) • gammaKernel α v) =
      (Ioi (0 : ℝ)).indicator fun t : ℝ ↦
        (t : ℂ) ^ (α - 1) * cexp (-((1 + I * ((2 * π * ξ : ℝ) : ℂ)) * t)) := by
    funext v
    by_cases hv : 0 < v
    · simp only [gammaKernel, hv, ↓reduceIte, indicator, mem_Ioi, smul_eq_mul]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [gammaKernel, hv, indicator]
  rw [h1, integral_indicator measurableSet_Ioi]
  exact integral_gammaInt hα (2 * π * ξ)

/-! ### Fourier inversion for the Gamma kernel -/

lemma norm_one_add_I_mul (b : ℝ) : ‖(1 + I * b : ℂ)‖ = Real.sqrt (1 + b ^ 2) := by
  have h : (1 + I * b : ℂ) = ((1 : ℝ) : ℂ) + (b : ℂ) * I := by
    push_cast
    ring
  rw [h, Complex.norm_add_mul_I, one_pow]

lemma norm_one_add_I_mul_cpow_le (α : ℂ) (b : ℝ) :
    ‖(1 + I * b : ℂ) ^ (-α)‖ ≤ Real.exp (π * |α.im|) * (1 + b ^ 2) ^ (-α.re / 2) := by
  have hpos : (0 : ℝ) < 1 + b ^ 2 := by positivity
  rw [Complex.norm_cpow_of_ne_zero (one_add_I_mul_ne_zero b), norm_one_add_I_mul, neg_re, neg_im,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  have h1 : (1 + b ^ 2 : ℝ) ^ (1 / 2 * -α.re) = (1 + b ^ 2) ^ (-α.re / 2) := by
    congr 1
    ring
  rw [h1]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hpos.le _)
  have h2 : -(arg (1 + I * (b : ℂ)) * -α.im) ≤ |arg (1 + I * (b : ℂ))| * |α.im| := by
    rw [mul_neg, neg_neg, ← abs_mul]
    exact le_abs_self _
  exact h2.trans (mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _))

lemma continuous_one_add_I_mul_cpow (α : ℂ) : Continuous fun b : ℝ ↦ (1 + I * (b : ℂ)) ^ (-α) :=
  Continuous.cpow (by fun_prop) continuous_const fun b ↦ Or.inl (by simp)

lemma integrable_one_add_I_mul_cpow {α : ℂ} (hα : 1 < α.re) :
    Integrable fun b : ℝ ↦ (1 + I * (b : ℂ)) ^ (-α) := by
  have h := (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := α.re)
    (by simpa using hα)).const_mul (Real.exp (π * |α.im|))
  refine h.mono' (continuous_one_add_I_mul_cpow α).aestronglyMeasurable
    (Eventually.of_forall fun b ↦ ?_)
  simpa using norm_one_add_I_mul_cpow_le α b

lemma continuous_gammaKernel {α : ℂ} (hα : 1 < α.re) : Continuous (gammaKernel α) := by
  have hre : 0 < (α - 1).re := by
    simp only [sub_re, one_re]
    linarith
  have hne : α - 1 ≠ 0 := fun h ↦ by simp [h] at hre
  have h : gammaKernel α = fun t : ℝ ↦
      ((max t 0 : ℝ) : ℂ) ^ (α - 1) * cexp (-((max t 0 : ℝ) : ℂ)) := by
    funext t
    by_cases ht : 0 < t
    · simp [gammaKernel, ht, max_eq_left ht.le]
    · simp [gammaKernel, ht, max_eq_right (not_lt.1 ht), Complex.zero_cpow hne]
  rw [h]
  exact ((Complex.continuous_ofReal_cpow_const hre).comp (continuous_id.max continuous_const)).mul
    (by fun_prop)

/-- **Fourier inversion for the Gamma kernel**: for `Re α > 1` and real `c`,
`∫ (1 + i b)^(-α) e^{i b c} db = (2π / Γ(α)) · c^(α-1) e^{-c}` for `c > 0`, and `0` for `c ≤ 0`. -/
theorem integral_one_add_I_mul_cpow_mul_cexp {α : ℂ} (hα : 1 < α.re) (c : ℝ) :
    ∫ b : ℝ, (1 + I * (b : ℂ)) ^ (-α) * cexp (I * b * c) = 2 * π / Gamma α * gammaKernel α c := by
  have hα0 : 0 < α.re := by linarith
  have hΓ : Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα0
  have hF : 𝓕 (gammaKernel α) = fun ξ : ℝ ↦ Gamma α * (1 + I * ((2 * π * ξ : ℝ) : ℂ)) ^ (-α) :=
    funext (fourier_gammaKernel hα0)
  have hFint : Integrable (𝓕 (gammaKernel α)) := by
    rw [hF]
    exact ((integrable_one_add_I_mul_cpow hα).comp_mul_left' (by positivity : (2 * π : ℝ) ≠ 0)).const_mul _
  have inv := (integrable_gammaKernel hα0).fourierInv_fourier_eq hFint
    (continuous_gammaKernel hα).continuousAt (v := c)
  rw [Real.fourierInv_eq', hF] at inv
  simp only at inv
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun b : ℝ ↦ (1 + I * (b : ℂ)) ^ (-α) * cexp (I * b * c)) (2 * π)
  have hint : (fun ξ : ℝ ↦ cexp (((2 * π * inner ℝ ξ c : ℝ) : ℂ) * I) •
      (Gamma α * (1 + I * ((2 * π * ξ : ℝ) : ℂ)) ^ (-α))) =
      fun ξ : ℝ ↦ Gamma α * ((1 + I * ((2 * π * ξ : ℝ) : ℂ)) ^ (-α) *
        cexp (I * ((2 * π * ξ : ℝ) : ℂ) * c)) := by
    funext ξ
    have : (((2 * π * inner ℝ ξ c : ℝ) : ℂ) * I) = I * ((2 * π * ξ : ℝ) : ℂ) * c := by
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    rw [this, smul_eq_mul]
    ring
  rw [hint, integral_const_mul, hsub] at inv
  have hpi : |(2 * π)⁻¹| = (2 * π)⁻¹ := abs_of_pos (by positivity)
  rw [hpi, Complex.real_smul] at inv
  generalize (∫ b : ℝ, (1 + I * (b : ℂ)) ^ (-α) * cexp (I * b * c)) = J at inv ⊢
  have h2π : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [← inv]
  push_cast
  field_simp

/-! ### The Whittaker integral -/

/-- The Eisenstein section of weight one on the big cell at a real place, up to the constant of
the Weyl element: `b ↦ (1 + i b)^(-(s/2+1)) (1 - i b)^(-s/2) = (1 + b²)^(-s/2) (1 + i b)⁻¹`. -/
noncomputable def realEisSec (s : ℂ) (b : ℝ) : ℂ :=
  (1 + I * (b : ℂ)) ^ (-(s / 2 + 1)) * (1 - I * (b : ℂ)) ^ (-(s / 2))

lemma continuousOn_ofReal_cpow (β : ℂ) : ContinuousOn (fun r : ℝ ↦ (r : ℂ) ^ β) (Ioi 0) :=
  fun _ ht ↦ ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 ht)).comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

/-- **The Whittaker integral as a Gamma-type integral.** For `Re s > 0` and real `a`,
`∫ realEisSec s b · e^{2πiab} db = 2π / (Γ(s/2+1) Γ(s/2)) · ∫₀^∞ k(2πa + r) r^(s/2-1) e^{-r} dr`,
where `k(c) = c^(s/2) e^{-c}` for `c > 0` and `0` otherwise. -/
theorem integral_realEisSec_mul_cexp {s : ℂ} (hs : 0 < s.re) (a : ℝ) :
    ∫ b : ℝ, realEisSec s b * cexp (2 * π * I * a * b) =
      2 * π / (Gamma (s / 2 + 1) * Gamma (s / 2)) *
        ∫ r in Ioi (0 : ℝ), gammaKernel (s / 2 + 1) (2 * π * a + r) *
          ((r : ℂ) ^ (s / 2 - 1) * cexp (-(r : ℂ))) := by
  set α : ℂ := s / 2 + 1 with hα_def
  set β : ℂ := s / 2 with hβ_def
  have hβ : 0 < β.re := by
    simp only [hβ_def, div_ofNat_re]
    linarith
  have hα : 1 < α.re := by
    simp only [hα_def, add_re, one_re]
    linarith
  have hΓα : Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hΓβ : Gamma β ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hβ
  let F : ℝ → ℝ → ℂ := fun b r ↦
    (1 + I * (b : ℂ)) ^ (-α) * cexp (2 * π * I * a * b) * gammaInt β (-b) r
  -- the factor `(1 - i b)^(-β)` as a Gamma integral
  have h1 : ∀ b : ℝ, realEisSec s b * cexp (2 * π * I * a * b) =
      (Gamma β)⁻¹ * ∫ r in Ioi (0 : ℝ), F b r := by
    intro b
    have h := integral_gammaInt hβ (-b)
    have e : (1 + I * ((-b : ℝ) : ℂ)) = 1 - I * (b : ℂ) := by
      push_cast
      ring
    rw [e] at h
    simp only [F]
    rw [integral_const_mul, h]
    change (1 + I * (b : ℂ)) ^ (-α) * (1 - I * (b : ℂ)) ^ (-β) * cexp (2 * π * I * a * b) = _
    field_simp
  simp_rw [h1]
  rw [integral_const_mul]
  -- Fubini
  have hF : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hG : Integrable (fun p : ℝ × ℝ ↦ ‖(1 + I * (p.1 : ℂ)) ^ (-α)‖ *
        (Real.exp (-p.2) * p.2 ^ (β.re - 1))) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      Integrable.mul_prod (integrable_one_add_I_mul_cpow hα).norm (Real.GammaIntegral_convergent hβ)
    have hprod : (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) =
        ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioi (0 : ℝ)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    refine hG.mono' ?_ ?_
    · rw [hprod]
      refine ContinuousOn.aestronglyMeasurable ?_ (MeasurableSet.univ.prod measurableSet_Ioi)
      refine ContinuousOn.mul (ContinuousOn.mul ?_ (by fun_prop)) (ContinuousOn.mul ?_ (by fun_prop))
      · exact ((continuous_one_add_I_mul_cpow α).comp continuous_fst).continuousOn
      · exact (continuousOn_ofReal_cpow (β - 1)).comp continuous_snd.continuousOn
          fun p hp ↦ hp.2
    · rw [hprod]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
      have hp2 : 0 < p.2 := hp.2
      simp only [Function.uncurry, F, norm_mul, norm_gammaInt β (-p.1) hp2]
      have he : ‖cexp (2 * π * I * a * p.1)‖ = 1 := by
        rw [Complex.norm_exp]
        simp
      rw [he, mul_one, mul_comm (p.2 ^ (β.re - 1))]
  rw [integral_integral_swap hF]
  -- the inner integral, by Fourier inversion
  have h2 : ∀ r ∈ Ioi (0 : ℝ), ∫ b : ℝ, F b r =
      2 * π / Gamma α * (gammaKernel α (2 * π * a + r) *
        ((r : ℂ) ^ (β - 1) * cexp (-(r : ℂ)))) := by
    intro r _
    have h := integral_one_add_I_mul_cpow_mul_cexp hα (2 * π * a + r)
    have e : ∀ b : ℝ, F b r = (1 + I * (b : ℂ)) ^ (-α) * cexp (I * b * ((2 * π * a + r : ℝ) : ℂ)) *
        ((r : ℂ) ^ (β - 1) * cexp (-(r : ℂ))) := by
      intro b
      have hexp : cexp (2 * π * I * a * b) * cexp (-((1 + I * ((-b : ℝ) : ℂ)) * r)) =
          cexp (I * b * ((2 * π * a + r : ℝ) : ℂ)) * cexp (-(r : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp only [F, gammaInt]
      linear_combination ((1 + I * (b : ℂ)) ^ (-α) * (r : ℂ) ^ (β - 1)) * hexp
    simp_rw [e]
    rw [integral_mul_const, h]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul]
  field_simp

/-- The section is `δ(w n(b))^s` times the value of the transformed Gaussian:
`realEisSec s b = (1 + b²)^(-s/2) / (1 + i b)`. -/
lemma realEisSec_eq (s : ℂ) (b : ℝ) :
    realEisSec s b = ((1 + b ^ 2 : ℝ) : ℂ) ^ (-(s / 2)) / (1 + I * (b : ℂ)) := by
  have hz := one_add_I_mul_ne_zero b
  have hw : (1 - I * (b : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hpos : (0 : ℝ) < 1 + b ^ 2 := by positivity
  have hpos' : ((1 + b ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  have hconj : (1 - I * (b : ℂ)) = (starRingEnd ℂ) (1 + I * (b : ℂ)) := by
    simp [sub_eq_add_neg]
  have hlog : log (1 + I * (b : ℂ)) + log (1 - I * (b : ℂ)) = ((Real.log (1 + b ^ 2) : ℝ) : ℂ) := by
    rw [hconj, Complex.log_conj _ (arg_one_add_I_mul_ne_pi b), Complex.add_conj, Complex.log_re,
      norm_one_add_I_mul, Real.log_sqrt hpos.le]
    push_cast
    ring
  have hR : ((1 + b ^ 2 : ℝ) : ℂ) ^ (-(s / 2)) / (1 + I * (b : ℂ)) =
      cexp (log ((1 + b ^ 2 : ℝ) : ℂ) * (-(s / 2)) + -log (1 + I * (b : ℂ))) := by
    rw [Complex.exp_add, Complex.exp_neg, Complex.exp_log hz, ← cpow_def_of_ne_zero hpos',
      div_eq_mul_inv]
  rw [hR, realEisSec, cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hw, ← Complex.exp_add,
    ← Complex.ofReal_log hpos.le, ← hlog]
  congr 1
  ring

lemma gammaKernel_of_pos (α : ℂ) {t : ℝ} (ht : 0 < t) :
    gammaKernel α t = (t : ℂ) ^ (α - 1) * cexp (-(t : ℂ)) := by
  simp [gammaKernel, ht]

lemma gammaKernel_of_nonpos (α : ℂ) {t : ℝ} (ht : t ≤ 0) : gammaKernel α t = 0 := by
  simp [gammaKernel, not_lt.2 ht]

/-- **The intertwining integral at a real place** (`a = 0`): for `Re s > 0`,
`∫ (1 + b²)^(-s/2) (1 + i b)⁻¹ db = √π Γ((s+1)/2) / Γ(s/2 + 1)`. -/
theorem integral_realEisSec {s : ℂ} (hs : 0 < s.re) :
    ∫ b : ℝ, realEisSec s b = (Real.sqrt π : ℂ) * Gamma (s / 2 + 1 / 2) / Gamma (s / 2 + 1) := by
  have h := integral_realEisSec_mul_cexp hs 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_add] at h
  have hs2 : 0 < (s / 2).re := by
    simp only [div_ofNat_re]
    linarith
  have hΓ1 : Gamma (s / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [add_re, one_re]
    linarith)
  have hΓ2 : Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs2
  have hinner : ∫ r in Ioi (0 : ℝ), gammaKernel (s / 2 + 1) r *
      ((r : ℂ) ^ (s / 2 - 1) * cexp (-(r : ℂ))) = (1 / ((2 : ℝ) : ℂ)) ^ s * Gamma s := by
    rw [← Complex.integral_cpow_mul_exp_neg_mul_Ioi hs (two_pos : (0 : ℝ) < 2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : (0 : ℝ) < r := hr
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
    rw [gammaKernel_of_pos _ hr0]
    have e1 : (r : ℂ) ^ (s / 2 + 1 - 1) * (r : ℂ) ^ (s / 2 - 1) = (r : ℂ) ^ (s - 1) := by
      rw [← cpow_add _ _ hr']
      congr 1
      ring
    have e2 : cexp (-(r : ℂ)) * cexp (-(r : ℂ)) = cexp (-(((2 : ℝ) : ℂ) * r)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← e1, ← e2]
    ring
  rw [h, hinner]
  have hdup := Complex.Gamma_mul_Gamma_add_half (s / 2)
  rw [show 2 * (s / 2) = s by ring] at hdup
  have h2 : (1 / ((2 : ℝ) : ℂ)) ^ s = ((2 : ℂ) ^ s)⁻¹ := by
    rw [one_div, inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg (by norm_num)]
      exact Real.pi_pos.ne), Complex.ofReal_ofNat]
  have h3 : (2 : ℂ) ^ (1 - s) = 2 / (2 : ℂ) ^ s := by
    rw [cpow_sub _ _ two_ne_zero, cpow_one]
  have hx : (2 : ℂ) ^ s ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h ↦ two_ne_zero h.1
  have hsq : ((Real.sqrt π : ℝ) : ℂ) * ((Real.sqrt π : ℝ) : ℂ) = π := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [h3] at hdup
  rw [h2]
  have key : ∀ A B C G X q P : ℂ, A ≠ 0 → B ≠ 0 → X ≠ 0 → q * q = P →
      B * C = G * (2 / X) * q → 2 * P / (A * B) * (X⁻¹ * G) = q * C / A := by
    intro A B C G X q P hA hB hX hq hd
    have hd' : B * C * X = 2 * G * q := by
      rw [hd]
      field_simp
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hA hB) hA, ← hq]
    have : X⁻¹ * X = 1 := inv_mul_cancel₀ hX
    linear_combination (q * C * A * B) * this - (q * A * X⁻¹) * hd'
  exact key _ _ _ _ _ _ _ hΓ1 hΓ2 hx hsq hdup

/-! ### The shifted Gamma integral `∫_0^∞ t^β (t + c)^γ e^{-2t} dt` -/

/-- `x ^ σ ≤ x ^ p + x ^ q` for `p ≤ σ ≤ q` and `x > 0`. -/
lemma rpow_le_rpow_add_rpow {x σ p q : ℝ} (hx : 0 < x) (hp : p ≤ σ) (hq : σ ≤ q) :
    x ^ σ ≤ x ^ p + x ^ q := by
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_rpow_of_exponent_ge hx h hp).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hx.le q))
  · exact (Real.rpow_le_rpow_of_exponent_le h hq).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hx.le p))

/-- On `r > 0`, `(r + c) ^ ρ` is at most a constant times `e ^ r`. -/
lemma exists_add_rpow_le_exp {c : ℝ} (hc : 0 < c) (ρ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → (r + c) ^ ρ ≤ K * Real.exp r := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · refine ⟨c ^ ρ, Real.rpow_nonneg hc.le ρ, fun r hr ↦ ?_⟩
    have h1 : (r + c) ^ ρ ≤ c ^ ρ := Real.rpow_le_rpow_of_nonpos hc (by linarith) hρ
    have h2 : 1 ≤ Real.exp r := Real.one_le_exp hr.le
    nlinarith [Real.rpow_nonneg hc.le ρ]
  · refine ⟨ρ ^ ρ * Real.exp c, by positivity, fun r hr ↦ ?_⟩
    have hx : 0 < r + c := by linarith
    have h1 : (r + c) / ρ ≤ Real.exp ((r + c) / ρ) := by
      linarith [Real.add_one_le_exp ((r + c) / ρ)]
    have h2 : ((r + c) / ρ) ^ ρ ≤ (Real.exp ((r + c) / ρ)) ^ ρ :=
      Real.rpow_le_rpow (by positivity) h1 hρ.le
    rw [← Real.exp_mul, div_mul_cancel₀ _ hρ.ne', Real.div_rpow hx.le hρ.le,
      div_le_iff₀ (Real.rpow_pos_of_pos hρ ρ), Real.exp_add] at h2
    exact h2.trans_eq (by ring)

/-- The shifted Gamma integral `∫_0^∞ t^β (t + c)^γ e^{-2t} dt`. -/
noncomputable def shiftedGamma (c : ℝ) (β γ : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ β * ((t + c : ℝ) : ℂ) ^ γ * cexp (-(2 * (t : ℂ)))

lemma norm_shiftedGamma_integrand {c : ℝ} (hc : 0 < c) (β γ : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ β * ((t + c : ℝ) : ℂ) ^ γ * cexp (-(2 * (t : ℂ)))‖ =
      t ^ β.re * (t + c) ^ γ.re * Real.exp (-(2 * t)) := by
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_exp]
  simp

lemma continuousOn_shiftedGamma_integrand {c : ℝ} (hc : 0 < c) (β γ : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ β * ((t + c : ℝ) : ℂ) ^ γ * cexp (-(2 * (t : ℂ))))
      (Ioi 0) := by
  refine ((continuousOn_ofReal_cpow β).mul ?_).mul (by fun_prop)
  intro t ht
  have ht0 : (0 : ℝ) < t := ht
  have h1 : ContinuousAt (fun t : ℝ ↦ ((t + c : ℝ) : ℂ)) t := by fun_prop
  exact (h1.cpow continuousAt_const
    (Complex.ofReal_mem_slitPlane.2 (by linarith))).continuousWithinAt

lemma integrableOn_shiftedGamma_integrand {c : ℝ} (hc : 0 < c) {β : ℂ} (hβ : -1 < β.re)
    (γ : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ β * ((t + c : ℝ) : ℂ) ^ γ * cexp (-(2 * (t : ℂ))))
      (Ioi 0) := by
  obtain ⟨K, -, hKle⟩ := exists_add_rpow_le_exp hc γ.re
  have h := (Real.GammaIntegral_convergent (s := β.re + 1) (by linarith)).const_mul K
  refine Integrable.mono' h
    ((continuousOn_shiftedGamma_integrand hc β γ).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  change _ ≤ K * (Real.exp (-t) * t ^ (β.re + 1 - 1))
  rw [norm_shiftedGamma_integrand hc β γ ht0, add_sub_cancel_right]
  have h2 : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 : 0 ≤ t ^ β.re := Real.rpow_nonneg ht0.le _
  calc t ^ β.re * (t + c) ^ γ.re * Real.exp (-(2 * t))
      ≤ t ^ β.re * (K * Real.exp t) * Real.exp (-(2 * t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKle t ht0) h4)
          (Real.exp_pos _).le
    _ = K * (Real.exp (-t) * t ^ β.re) := by
        rw [h2]
        linear_combination (K * t ^ β.re * Real.exp (-t)) * h3

/-- For `a < 0` the kernel cuts the Gamma-type integral down to a half-line, which a shift
turns into a shifted Gamma integral. -/
lemma integral_gammaKernel_shift_neg {a : ℝ} (ha : a < 0) (s : ℂ) :
    ∫ r in Ioi (0 : ℝ), gammaKernel (s / 2 + 1) (2 * π * a + r) *
        ((r : ℂ) ^ (s / 2 - 1) * cexp (-(r : ℂ))) =
      cexp (2 * π * a) * shiftedGamma (-(2 * π * a)) (s / 2) (s / 2 - 1) := by
  have hc : 0 < -(2 * π * a) := by
    have := mul_pos Real.pi_pos (neg_pos.2 ha)
    linarith
  let F : ℝ → ℂ := fun r ↦ gammaKernel (s / 2 + 1) (2 * π * a + r) *
    ((r : ℂ) ^ (s / 2 - 1) * cexp (-(r : ℂ)))
  have h1 : ∫ r in Ioi (0 : ℝ), F r = ∫ r, F r :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ by
      have hr' : r ≤ 0 := by simpa using hr
      simp only [F]
      rw [gammaKernel_of_nonpos _ (by linarith), zero_mul]
  have h2 : ∫ r, F r = ∫ t, F (t + -(2 * π * a)) := (integral_add_right_eq_self F _).symm
  have h3 : ∫ t, F (t + -(2 * π * a)) = ∫ t in Ioi (0 : ℝ), F (t + -(2 * π * a)) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      have ht' : t ≤ 0 := by simpa using ht
      simp only [F]
      rw [gammaKernel_of_nonpos _ (by linarith), zero_mul]).symm
  change ∫ r in Ioi (0 : ℝ), F r = _
  rw [h1, h2, h3, shiftedGamma, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (0 : ℝ) < t := ht
  simp only [F]
  rw [show 2 * π * a + (t + -(2 * π * a)) = t by ring, gammaKernel_of_pos _ ht0,
    show s / 2 + 1 - 1 = s / 2 by ring]
  have e : cexp (-(t : ℂ)) * cexp (-((t + -(2 * π * a) : ℝ) : ℂ)) =
      cexp (2 * π * a) * cexp (-(2 * (t : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination ((t : ℂ) ^ (s / 2) * ((t + -(2 * π * a) : ℝ) : ℂ) ^ (s / 2 - 1)) * e

/-- **The Whittaker integral for `a < 0`**, `Re s > 0`. -/
theorem integral_realEisSec_mul_cexp_of_neg {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : a < 0) :
    ∫ b : ℝ, realEisSec s b * cexp (2 * π * I * a * b) =
      2 * π * cexp (2 * π * a) / (Gamma (s / 2 + 1) * Gamma (s / 2)) *
        shiftedGamma (-(2 * π * a)) (s / 2) (s / 2 - 1) := by
  rw [integral_realEisSec_mul_cexp hs a, integral_gammaKernel_shift_neg ha s]
  ring

/-- Continuity at `s = 0` of `s ↦ ∫_0^∞ t^(s/2) (t + c)^(s/2 + μ) e^{-2t} dt`, `Re μ ≤ 0`
(dominated convergence). -/
lemma continuousAt_shiftedGamma {c : ℝ} (hc : 0 < c) {μ : ℂ} (hμ : μ.re ≤ 0) :
    ContinuousAt (fun s : ℂ ↦ shiftedGamma c (s / 2) (s / 2 + μ)) 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = c ^ (μ.re - 1 / 2) + c ^ (μ.re + 1 / 2) + 1 + c := ⟨_, rfl⟩
  have hp1 := Real.rpow_nonneg hc.le (μ.re - 1 / 2)
  have hp2 := Real.rpow_nonneg hc.le (μ.re + 1 / 2)
  have hM0 : 0 ≤ M := by
    rw [hM]
    linarith
  let bound : ℝ → ℝ := fun t ↦
    (t ^ (-(1 / 2) : ℝ) + t ^ (1 / 2 : ℝ)) * ((M + 1) * Real.exp (-t))
  simp only [shiftedGamma]
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun s ↦
      (continuousOn_shiftedGamma_integrand hc _ _).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s hs
    have hs1 : ‖s‖ < 1 := by simpa using hs
    have hre : |s.re| < 1 := (Complex.abs_re_le_norm s).trans_lt hs1
    have hre2 : (s / 2).re = s.re / 2 := by simp
    have hσ1 : -(1 / 2 : ℝ) ≤ (s / 2).re := by
      rw [hre2]
      linarith [(abs_lt.1 hre).1]
    have hσ2 : (s / 2).re ≤ 1 / 2 := by
      rw [hre2]
      linarith [(abs_lt.1 hre).2]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [norm_shiftedGamma_integrand hc _ _ ht0]
    have hA : t ^ (s / 2).re ≤ t ^ (-(1 / 2) : ℝ) + t ^ (1 / 2 : ℝ) :=
      rpow_le_rpow_add_rpow ht0 hσ1 hσ2
    have hτ : (s / 2 + μ).re = (s / 2).re + μ.re := Complex.add_re _ _
    have hB : (t + c) ^ (s / 2 + μ).re ≤ M + t := by
      rcases le_or_gt (s / 2 + μ).re 0 with h0 | h0
      · have h1 : (t + c) ^ (s / 2 + μ).re ≤ c ^ (s / 2 + μ).re :=
          Real.rpow_le_rpow_of_nonpos hc (by linarith) h0
        have h2 : c ^ (s / 2 + μ).re ≤ c ^ (μ.re - 1 / 2) + c ^ (μ.re + 1 / 2) :=
          rpow_le_rpow_add_rpow hc (by rw [hτ]; linarith) (by rw [hτ]; linarith)
        rw [hM]
        linarith
      · have h1 : (t + c) ^ (s / 2 + μ).re ≤ (t + c) ^ (0 : ℝ) + (t + c) ^ (1 : ℝ) :=
          rpow_le_rpow_add_rpow (by linarith) h0.le (by rw [hτ]; linarith)
        rw [Real.rpow_zero, Real.rpow_one] at h1
        rw [hM]
        linarith
    have h2 : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]
      ring_nf
    have h3 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add]
      simp
    have hC : (M + t) * Real.exp (-(2 * t)) ≤ (M + 1) * Real.exp (-t) := by
      have hpos := Real.exp_pos (-t)
      have h4 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have h5 : t * Real.exp (-t) ≤ 1 := by
        rw [← h3]
        exact mul_le_mul_of_nonneg_right h4 hpos.le
      have h6 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h7 : (M + t) * Real.exp (-t) ≤ M + 1 := by nlinarith
      calc (M + t) * Real.exp (-(2 * t)) = (M + t) * Real.exp (-t) * Real.exp (-t) := by
            rw [h2]
            ring
        _ ≤ (M + 1) * Real.exp (-t) := mul_le_mul_of_nonneg_right h7 hpos.le
    have hnn2 : 0 ≤ (t + c) ^ (s / 2 + μ).re := Real.rpow_nonneg (by linarith) _
    have hnn3 : 0 ≤ t ^ (-(1 / 2) : ℝ) + t ^ (1 / 2 : ℝ) :=
      add_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg ht0.le _)
    calc t ^ (s / 2).re * (t + c) ^ (s / 2 + μ).re * Real.exp (-(2 * t))
        ≤ (t ^ (-(1 / 2) : ℝ) + t ^ (1 / 2 : ℝ)) * (M + t) * Real.exp (-(2 * t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA hB hnn2 hnn3) (Real.exp_pos _).le
      _ = (t ^ (-(1 / 2) : ℝ) + t ^ (1 / 2 : ℝ)) * ((M + t) * Real.exp (-(2 * t))) := by ring
      _ ≤ bound t := mul_le_mul_of_nonneg_left hC hnn3
  · have h : IntegrableOn (fun t : ℝ ↦ (M + 1) * (Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1) +
        Real.exp (-t) * t ^ ((3 / 2 : ℝ) - 1))) (Ioi 0) :=
      ((Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)).add
        (Real.GammaIntegral_convergent (s := 3 / 2) (by norm_num))).const_mul (M + 1)
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    change (M + 1) * (Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1) + Real.exp (-t) * t ^ ((3 / 2 : ℝ) - 1))
      = (t ^ (-(1 / 2) : ℝ) + t ^ (1 / 2 : ℝ)) * ((M + 1) * Real.exp (-t))
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have h1 : ContinuousAt (fun s : ℂ ↦ (t : ℂ) ^ (s / 2)) 0 :=
      ContinuousAt.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.2 ht0.ne'))
    have h2 : ContinuousAt (fun s : ℂ ↦ ((t + c : ℝ) : ℂ) ^ (s / 2 + μ)) 0 :=
      ContinuousAt.const_cpow (by fun_prop)
        (Or.inl (Complex.ofReal_ne_zero.2 (by linarith : t + c ≠ 0)))
    exact (h1.mul h2).mul continuousAt_const

/-- Integration by parts for the shifted Gamma integral. -/
lemma shiftedGamma_ibp {c : ℝ} (hc : 0 < c) {β : ℂ} (hβ : 0 < β.re) (γ : ℂ) :
    β * shiftedGamma c (β - 1) γ = 2 * shiftedGamma c β γ - γ * shiftedGamma c β (γ - 1) := by
  have hβ1 : -1 < (β - 1).re := by
    simp only [sub_re, one_re]
    linarith
  have hβ0 : -1 < β.re := by linarith
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ β * ((t + c : ℝ) : ℂ) ^ γ * cexp (-(2 * (t : ℂ)))
  let f' : ℝ → ℂ := fun t ↦
    β * ((t : ℂ) ^ (β - 1) * ((t + c : ℝ) : ℂ) ^ γ * cexp (-(2 * (t : ℂ)))) +
    γ * ((t : ℂ) ^ β * ((t + c : ℝ) : ℂ) ^ (γ - 1) * cexp (-(2 * (t : ℂ)))) -
    2 * ((t : ℂ) ^ β * ((t + c : ℝ) : ℂ) ^ γ * cexp (-(2 * (t : ℂ))))
  have hI1 := integrableOn_shiftedGamma_integrand hc hβ1 γ
  have hI2 := integrableOn_shiftedGamma_integrand hc hβ0 (γ - 1)
  have hI3 := integrableOn_shiftedGamma_integrand hc hβ0 γ
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    have h1 : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ β) 0 :=
      (Complex.continuous_ofReal_cpow_const hβ).continuousAt
    have h2 : ContinuousAt (fun t : ℝ ↦ ((t + c : ℝ) : ℂ) ^ γ) 0 := by
      have h0 : ContinuousAt (fun t : ℝ ↦ ((t + c : ℝ) : ℂ)) 0 := by fun_prop
      exact h0.cpow continuousAt_const (Complex.ofReal_mem_slitPlane.2 (by linarith))
    have h3 : ContinuousAt (fun t : ℝ ↦ cexp (-(2 * (t : ℂ)))) 0 := by fun_prop
    exact ((h1.mul h2).mul h3).continuousWithinAt
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ β) (β * (t : ℂ) ^ (β - 1)) t := by
      have := ((hasDerivAt_id (t : ℂ)).cpow_const (c := β)
        (Complex.ofReal_mem_slitPlane.2 ht0)).comp_ofReal
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ ↦ ((t + c : ℝ) : ℂ) ^ γ)
        (γ * ((t + c : ℝ) : ℂ) ^ (γ - 1)) t := by
      have e : (fun t : ℝ ↦ ((t + c : ℝ) : ℂ) ^ γ) = fun t : ℝ ↦ ((t : ℂ) + (c : ℂ)) ^ γ := by
        funext t
        rw [Complex.ofReal_add]
      have hmem : (t : ℂ) + (c : ℂ) ∈ Complex.slitPlane := by
        rw [← Complex.ofReal_add]
        exact Complex.ofReal_mem_slitPlane.2 (by linarith)
      have := (((hasDerivAt_id (t : ℂ)).add_const (c : ℂ)).cpow_const (c := γ)
        hmem).comp_ofReal
      rw [e, Complex.ofReal_add]
      simpa using this
    have h3 : HasDerivAt (fun t : ℝ ↦ cexp (-(2 * (t : ℂ))))
        (cexp (-(2 * (t : ℂ))) * -(2 * 1)) t := by
      have h0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      have h00 : HasDerivAt (fun t : ℝ ↦ -(2 * (t : ℂ))) (-(2 * 1)) t :=
        (h0.const_mul (2 : ℂ)).neg
      exact h00.cexp
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    simp only [f', Pi.mul_apply]
    ring
  have hint : IntegrableOn f' (Ioi 0) :=
    ((hI1.const_mul β).add (hI2.const_mul γ)).sub (hI3.const_mul 2)
  have htend : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv hint hI3
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hf0 : f 0 = 0 := by
    simp only [f]
    rw [Complex.ofReal_zero, zero_cpow (fun h ↦ by simp [h] at hβ), zero_mul, zero_mul]
  rw [hf0, sub_zero] at h
  have h' : ∫ t in Ioi (0 : ℝ), f' t = β * shiftedGamma c (β - 1) γ +
      γ * shiftedGamma c β (γ - 1) - 2 * shiftedGamma c β γ := by
    have hA : IntegrableOn (fun t : ℝ ↦
        β * ((t : ℂ) ^ (β - 1) * ((t + c : ℝ) : ℂ) ^ γ * cexp (-(2 * (t : ℂ))))) (Ioi 0) :=
      hI1.const_mul β
    have hB : IntegrableOn (fun t : ℝ ↦
        γ * ((t : ℂ) ^ β * ((t + c : ℝ) : ℂ) ^ (γ - 1) * cexp (-(2 * (t : ℂ))))) (Ioi 0) :=
      hI2.const_mul γ
    have hAB : IntegrableOn (fun t : ℝ ↦
        β * ((t : ℂ) ^ (β - 1) * ((t + c : ℝ) : ℂ) ^ γ * cexp (-(2 * (t : ℂ)))) +
        γ * ((t : ℂ) ^ β * ((t + c : ℝ) : ℂ) ^ (γ - 1) * cexp (-(2 * (t : ℂ))))) (Ioi 0) :=
      hA.add hB
    have hC : IntegrableOn (fun t : ℝ ↦
        2 * ((t : ℂ) ^ β * ((t + c : ℝ) : ℂ) ^ γ * cexp (-(2 * (t : ℂ))))) (Ioi 0) :=
      hI3.const_mul 2
    simp only [f', shiftedGamma]
    rw [integral_sub hAB hC, integral_add hA hB, integral_const_mul, integral_const_mul,
      integral_const_mul]
  rw [h'] at h
  linear_combination h

/-- For `a > 0` the kernel is everywhere switched on. -/
lemma integral_gammaKernel_shift_pos {a : ℝ} (ha : 0 < a) (s : ℂ) :
    ∫ r in Ioi (0 : ℝ), gammaKernel (s / 2 + 1) (2 * π * a + r) *
        ((r : ℂ) ^ (s / 2 - 1) * cexp (-(r : ℂ))) =
      cexp (-(2 * π * a)) * shiftedGamma (2 * π * a) (s / 2 - 1) (s / 2) := by
  have hc : 0 < 2 * π * a := by positivity
  rw [shiftedGamma, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (0 : ℝ) < t := ht
  rw [gammaKernel_of_pos _ (by linarith : 0 < 2 * π * a + t),
    show s / 2 + 1 - 1 = s / 2 by ring, add_comm (2 * π * a) t]
  have e : cexp (-((t + 2 * π * a : ℝ) : ℂ)) * cexp (-(t : ℂ)) =
      cexp (-(2 * π * a)) * cexp (-(2 * (t : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination ((t : ℂ) ^ (s / 2 - 1) * ((t + 2 * π * a : ℝ) : ℂ) ^ (s / 2)) * e

/-- **The Whittaker function at a real place**, as a function of `s` near `0`: the analytic
continuation of `s ↦ ∫ (1 + i b)^(-(s/2+1)) (1 - i b)^(-s/2) e^{2π i a b} db` (`a ≠ 0`). -/
noncomputable def realWhittaker (a : ℝ) (s : ℂ) : ℂ :=
  if 0 < a then
    2 * π * cexp (-(2 * π * a)) * (Gamma (s / 2 + 1))⁻¹ ^ 2 *
      (2 * shiftedGamma (2 * π * a) (s / 2) (s / 2) -
        s / 2 * shiftedGamma (2 * π * a) (s / 2) (s / 2 - 1))
  else
    2 * π * cexp (2 * π * a) * (Gamma (s / 2 + 1))⁻¹ ^ 2 *
      (s / 2 * shiftedGamma (-(2 * π * a)) (s / 2) (s / 2 - 1))

lemma realWhittaker_of_pos {a : ℝ} (ha : 0 < a) (s : ℂ) :
    realWhittaker a s = 2 * π * cexp (-(2 * π * a)) * (Gamma (s / 2 + 1))⁻¹ ^ 2 *
      (2 * shiftedGamma (2 * π * a) (s / 2) (s / 2) -
        s / 2 * shiftedGamma (2 * π * a) (s / 2) (s / 2 - 1)) := by
  unfold realWhittaker
  simp only [ha, ↓reduceIte]

lemma realWhittaker_of_neg {a : ℝ} (ha : a < 0) (s : ℂ) :
    realWhittaker a s = 2 * π * cexp (2 * π * a) * (Gamma (s / 2 + 1))⁻¹ ^ 2 *
      (s / 2 * shiftedGamma (-(2 * π * a)) (s / 2) (s / 2 - 1)) := by
  unfold realWhittaker
  simp only [not_lt.2 ha.le, ↓reduceIte]

/-- **Yuan–Zhang §7.1, real place.** For `Re s > 0` and `a ≠ 0` the Whittaker integral is
`realWhittaker a s`. -/
theorem integral_realEisSec_mul_cexp_eq_realWhittaker {s : ℂ} (hs : 0 < s.re) {a : ℝ}
    (ha : a ≠ 0) :
    ∫ b : ℝ, realEisSec s b * cexp (2 * π * I * a * b) = realWhittaker a s := by
  have hΓ := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s / 2)
  have hs2 : 0 < (s / 2).re := by
    simp only [Complex.div_re, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
    exact hs
  rcases lt_or_gt_of_ne ha with h | h
  · rw [realWhittaker_of_neg h, integral_realEisSec_mul_cexp_of_neg hs h,
      div_eq_mul_inv, mul_inv, hΓ]
    ring
  · have hc : 0 < 2 * π * a := by positivity
    have hibp := shiftedGamma_ibp hc hs2 (s / 2)
    rw [realWhittaker_of_pos h, integral_realEisSec_mul_cexp hs a,
      integral_gammaKernel_shift_pos h s, div_eq_mul_inv, mul_inv, hΓ, ← hibp]
    ring

/-! ### The value and the derivative at `s = 0` -/

lemma shiftedGamma_zero_zero (c : ℝ) : shiftedGamma c 0 0 = 1 / 2 := by
  have h := integral_exp_mul_complex_Ioi (a := -2) (by simp) 0
  rw [shiftedGamma]
  simp only [cpow_zero, one_mul]
  rw [show (fun t : ℝ ↦ cexp (-(2 * (t : ℂ)))) = fun t : ℝ ↦ cexp (-2 * (t : ℂ)) from
    funext fun t ↦ by rw [neg_mul], h]
  simp

/-- In real terms, `shiftedGamma c 0 (-1) = ∫_0^∞ e^{-2t} / (t + c) dt`. -/
lemma shiftedGamma_zero_neg_one (c : ℝ) :
    shiftedGamma c 0 (-1) = ((∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t)) / (t + c) : ℝ) : ℂ) := by
  rw [shiftedGamma, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [cpow_zero, one_mul, cpow_neg_one]
  push_cast
  ring

/-- If `G` is continuous at `0` then `s ↦ s * G s` has derivative `G 0` at `0`. -/
lemma hasDerivAt_id_mul_of_continuousAt {G : ℂ → ℂ} (hG : ContinuousAt G 0) :
    HasDerivAt (fun s ↦ s * G s) (G 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hG.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field, zero_mul, sub_zero, sub_zero,
    mul_div_cancel_left₀ _ (Set.mem_compl_singleton_iff.1 hs)]

lemma continuous_inv_Gamma_half_add_one : Continuous fun s : ℂ ↦ (Gamma (s / 2 + 1))⁻¹ :=
  Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)

/-- **Yuan–Zhang §7.1, real place, `a > 0`**: the value at `s = 0` is `2π e^{-2πa}`. -/
theorem realWhittaker_zero_of_pos {a : ℝ} (ha : 0 < a) :
    realWhittaker a 0 = 2 * π * cexp (-(2 * π * a)) := by
  rw [realWhittaker_of_pos ha]
  simp only [zero_div, zero_add, Complex.Gamma_one, zero_mul, sub_zero, shiftedGamma_zero_zero,
    inv_one, one_pow, mul_one]
  ring

/-- **Yuan–Zhang §7.1, real place, `a < 0`**: the value at `s = 0` is `0`. -/
theorem realWhittaker_zero_of_neg {a : ℝ} (ha : a < 0) : realWhittaker a 0 = 0 := by
  rw [realWhittaker_of_neg ha]
  simp

/-- **Yuan–Zhang §7.1, real place, `a < 0`**: the derivative at `s = 0` is
`π e^{2πa} ∫_0^∞ e^{-2t} / (t + 2π|a|) dt`. -/
theorem hasDerivAt_realWhittaker_of_neg {a : ℝ} (ha : a < 0) :
    HasDerivAt (realWhittaker a)
      (π * cexp (2 * π * a) *
        ((∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t)) / (t + -(2 * π * a)) : ℝ) : ℂ)) 0 := by
  have hc : 0 < -(2 * π * a) := by
    have := mul_pos Real.pi_pos (neg_pos.2 ha)
    linarith
  have hJ : ContinuousAt (fun s : ℂ ↦ shiftedGamma (-(2 * π * a)) (s / 2) (s / 2 - 1)) 0 := by
    simpa only [sub_eq_add_neg] using continuousAt_shiftedGamma hc (μ := -1) (by simp)
  have hG : ContinuousAt (fun s : ℂ ↦ π * cexp (2 * π * a) * (Gamma (s / 2 + 1))⁻¹ ^ 2 *
      shiftedGamma (-(2 * π * a)) (s / 2) (s / 2 - 1)) 0 :=
    (continuousAt_const.mul (continuous_inv_Gamma_half_add_one.continuousAt.pow 2)).mul hJ
  have h := hasDerivAt_id_mul_of_continuousAt hG
  have hfun : realWhittaker a = fun s ↦ s * (π * cexp (2 * π * a) * (Gamma (s / 2 + 1))⁻¹ ^ 2 *
      shiftedGamma (-(2 * π * a)) (s / 2) (s / 2 - 1)) := by
    funext s
    rw [realWhittaker_of_neg ha]
    ring
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [zero_div, zero_add, Complex.Gamma_one, inv_one, one_pow, mul_one, zero_sub,
    shiftedGamma_zero_neg_one]

/-- `realWhittaker a` is continuous at `s = 0`, so its value there is the limit of the Whittaker
integrals as `s → 0`. -/
theorem continuousAt_realWhittaker {a : ℝ} (ha : a ≠ 0) : ContinuousAt (realWhittaker a) 0 := by
  rcases lt_or_gt_of_ne ha with h | h
  · exact (hasDerivAt_realWhittaker_of_neg h).continuousAt
  · have hc : 0 < 2 * π * a := by positivity
    have hJ0 : ContinuousAt (fun s : ℂ ↦ shiftedGamma (2 * π * a) (s / 2) (s / 2)) 0 := by
      simpa only [add_zero] using continuousAt_shiftedGamma hc (μ := 0) (by simp)
    have hJ1 : ContinuousAt (fun s : ℂ ↦ shiftedGamma (2 * π * a) (s / 2) (s / 2 - 1)) 0 := by
      simpa only [sub_eq_add_neg] using continuousAt_shiftedGamma hc (μ := -1) (by simp)
    have hd : ContinuousAt (fun s : ℂ ↦ s / 2) 0 := by fun_prop
    rw [show realWhittaker a = _ from funext (realWhittaker_of_pos h)]
    exact (continuousAt_const.mul (continuous_inv_Gamma_half_add_one.continuousAt.pow 2)).mul
      ((continuousAt_const.mul hJ0).sub (hd.mul hJ1))

/-- The reflected integral (the section of a negative definite binary form is the reflection
`b ↦ -b` of `realEisSec`): its Whittaker integral at `a` is the one of `realEisSec` at `-a`. -/
theorem integral_realEisSec_neg_mul_cexp {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : a ≠ 0) :
    ∫ b : ℝ, realEisSec s (-b) * cexp (2 * π * I * a * b) = realWhittaker (-a) s := by
  rw [← integral_realEisSec_mul_cexp_eq_realWhittaker hs (neg_ne_zero.2 ha),
    ← integral_neg_eq_self (fun b : ℝ ↦ realEisSec s b * cexp (2 * π * I * (-a : ℝ) * b))]
  refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
  change realEisSec s (-b) * cexp (2 * π * I * a * b) =
    realEisSec s (-b) * cexp (2 * π * I * (-a : ℝ) * (-b : ℝ))
  congr 2
  push_cast
  ring

end ERH.Colmez
