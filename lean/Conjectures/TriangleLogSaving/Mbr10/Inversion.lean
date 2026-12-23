import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real MeasureTheory Set
open scoped FourierTransform
noncomputable section
namespace MBR

def cis (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp [cis,add_mul,Complex.exp_add]

theorem cis_sub (x y : ℝ) : cis (x-y) = cis x * (starRingEnd ℂ) (cis y) := by
  rw [sub_eq_add_neg,cis_add]
  simp only [cis,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    Complex.ofReal_neg,neg_mul,mul_neg]

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_neg_mul (x : ℝ) : cis x * cis (-x) = 1 := by
  rw [←cis_add,add_neg_cancel,cis_zero]

theorem inversion {f H : ℝ → ℂ} (hf : Integrable f) (hc : Continuous f)
    (hh : ∀ a, H a = ∫ t, f t * cis (a*t))
    (hb : ∀ a, ‖H a‖ ≤ 12/(1+a^2)) (x : ℝ) :
    (∫ a, cis (-(a*x)) * H a) = ((2*π:ℝ):ℂ) * f x := by
  have he (a : ℝ) : 𝓕 f a = H ((-2*π)*a) := by
    rw [Real.fourier_real_eq_integral_exp_smul,hh]
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_eq_mul,mul_comm (Complex.exp _)]
    unfold cis
    rw [show -2 * π * t * a = -2 * π * a * t by ring]
  have hp : 0 < (2:ℝ)*π := by positivity
  have hf' : Integrable (𝓕 f) := by
    have hd := (integrable_comp_mul_left_iff (fun a : ℝ => (1+a^2)⁻¹)
      (R := -2*π) (by positivity)).mpr integrable_inv_one_add_sq
    refine (hd.const_mul 12).mono' (show Continuous (𝓕 f) from VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf).aestronglyMeasurable ?_
    filter_upwards with a
    rw [he, ← div_eq_mul_inv]
    exact hb _
  have hi := hf.fourierInv_fourier_eq hf' (hc.continuousAt (x := x))
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at hi
  let G (a : ℝ) := cis (-(a*x)) * H a
  have hs (a : ℝ) :
      Complex.exp (((-2*π*a*(-x):ℝ):ℂ)*Complex.I) • 𝓕 f a = G ((-2*π)*a) := by
    rw [smul_eq_mul,he]
    dsimp only [G,cis]
    rw [mul_neg]
  simp_rw [hs] at hi
  rw [Measure.integral_comp_mul_left,abs_inv,abs_of_neg (by linarith : (-2:ℝ)*π < 0),
    neg_mul,neg_neg,Complex.real_smul,Complex.ofReal_inv] at hi
  rw [←hi,mul_inv_cancel_left₀ (by exact_mod_cast hp.ne' : ((2*π:ℝ):ℂ) ≠ 0)]

open Filter Topology

def lorentz (y s : ℝ) := 2/(1+(y-s)^2)

theorem lorentz_int (y : ℝ) : Integrable (lorentz y) := by
  have he : lorentz y = fun s => 2 * (1 + (s-y)^2)⁻¹ := by
    ext t
    unfold lorentz
    rw [div_eq_mul_inv,show (y-t)^2=(t-y)^2 by ring]
  rw [he]
  exact (integrable_inv_one_add_sq.comp_sub_right y).const_mul _

theorem lorentz_mass (y : ℝ) : (∫ s, lorentz y s) = 2*π := by
  have hd (s : ℝ) : HasDerivAt Real.arctan ((1+s^2)⁻¹) s :=
    by simpa only [one_div] using Real.hasDerivAt_arctan s
  have ht : Tendsto Real.arctan atTop (𝓝 (π/2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hb : Tendsto Real.arctan atBot (𝓝 (-(π/2))) := by
    simpa only [neg_div] using Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  unfold lorentz
  simp_rw [div_eq_mul_inv]
  rw [integral_const_mul, integral_sub_left_eq_self (fun a : ℝ => (1+a^2)⁻¹) volume y,
    integral_of_hasDerivAt_of_tendsto hd integrable_inv_one_add_sq hb ht]
  ring

theorem inverse_cont {f H : ℝ → ℂ} (hf : Integrable f)
    (hh : ∀ a, H a = ∫ t, f t * cis (a*t)) : Continuous H := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have h : H = fun a => 𝓕 f (a / (-2*π)) := by
    funext a
    rw [Real.fourier_real_eq_integral_exp_smul,hh]
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_eq_mul,mul_comm (Complex.exp _)]
    unfold cis
    rw [show -2 * π * t * (a/(-2*π)) = a*t by field_simp]
  rw [h]
  exact hc.comp (continuous_id.div_const _)

theorem lorentz_nn (y s : ℝ) : 0 ≤ lorentz y s := by unfold lorentz; positivity

/-- Control the complement when extending a weighted convolution to the real axis. -/
theorem mass_tail {a b y c : ℝ} {f : ℝ → ℂ} (hab : a ≤ b)
    (hc : 0 ≤ c) (hf : Continuous f)
    (hb : ∀ s, ‖f s‖ ≤ 6 * lorentz y s) :
    ‖(c : ℂ) * ((∫ s in a..b, f s) - ∫ s, f s)‖ ≤
       6 * |c * ((∫ s in a..b, lorentz y s) - 2*π)| := by
  have hi := lorentz_int y
  have hi' := hi.const_mul 6
  have hf' : Integrable f := hi'.mono' hf.aestronglyMeasurable (Eventually.of_forall hb)
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    ←lorentz_mass y,←integral_add_compl measurableSet_Ioc hf',
    ←integral_add_compl measurableSet_Ioc hi,
    sub_add_cancel_left,sub_add_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_neg,abs_mul,abs_neg,abs_of_nonneg hc]
  have h := norm_integral_le_of_norm_le hi'.integrableOn (Eventually.of_forall hb)
      (μ := volume.restrict (Ioc a b)ᶜ)
  rw [integral_const_mul] at h
  exact (mul_le_mul_of_nonneg_left h hc).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _)
      (by norm_num : (0:ℝ) ≤ 6)) hc).trans_eq (by ring))

end MBR
end
