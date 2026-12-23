import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveDigamma
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveMellin
import Conjectures.CenterManuscripts.FujiiOriginalFailure.KernelDerivative
import Mathlib.MeasureTheory.Integral.Prod

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory Set
namespace Fujii.SharpnessFortyFive
private abbrev μ₁ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)


def lineValue (f : ℝ → ℂ) : ℂ := (((1/(2*Real.pi):ℝ):ℂ)) * ∫ t, f t

lemma lineValue_vertical (f : ℂ → ℂ) (σ : ℝ) : lineValue (fun t ↦ f (vertical σ t)) = VerticalIntegral' f σ := by
  rw [verticalIntegral_normalized,Complex.real_smul]; rfl

lemma lineValue_const_mul (c : ℂ) (f : ℝ → ℂ) : lineValue (fun t ↦ c*f t) = c * lineValue f := by
  rw [lineValue,integral_const_mul,lineValue]; ring

lemma lineValue_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    lineValue (fun t ↦ f t - g t) = lineValue f - lineValue g := by
  rw [lineValue,integral_sub hf hg,lineValue,lineValue,mul_sub]

lemma lineValue_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    lineValue (fun t ↦ f t + g t) = lineValue f + lineValue g := by
  rw [lineValue,integral_add hf hg,lineValue,lineValue,mul_add]


def arch (s : ℂ) := (digamma ((s+1)/2) + digamma (((1-s)+1)/2))/2 + (Real.eulerMascheroniConstant:ℂ)

def kernelSum (s : ℂ) (x : ℝ) := digammaKernel s x + digammaKernel (1-s) x

lemma kernelSum_integral {s : ℂ} (hs : s.re = 1/4) : (∫ x in Ioo (0:ℝ) 1, kernelSum s x) = arch s := by
  have hi {z : ℂ} (hz : 0 ≤ z.re) : Integrable (digammaKernel z) μ₁ := by
    have hm : Measurable (digammaKernel z) := by unfold digammaKernel weight; fun_prop
    apply (integrableOn_const (C:=4*(1+‖z‖)) (measure_Ioo_lt_top : volume (Ioo (0:ℝ) 1) < ⊤).ne).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
    exact digammaKernel_bound hz hx
  have h₁ : 0 ≤ s.re := by rw [hs]; norm_num
  have h₂ : 0 ≤ (1-s).re := by norm_num [hs]
  unfold kernelSum arch
  rw [integral_add (hi h₁) (hi h₂)]
  have h (z : ℂ) (hz : 0 ≤ z.re) := integral_digammaKernel hz
  simp only [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at h
  rw [h _ h₁,h _ h₂]; ring

private lemma continuous_test (y : ℝ) : Continuous (fun t ↦ test y (vertical (1/4) t)) := by
  have hc : Continuous (fun t ↦ mellinSymbol 45 1 (vertical (1/4) t)) :=
    (analyticOnNhd_mellinSymbol (by norm_num : (0:ℝ)<45) 1).continuousOn.comp_continuous
      (by unfold vertical; fun_prop) (fun t ↦ by norm_num [rightHalfPlane])
  apply hc.mul; unfold vertical; fun_prop

private lemma weighted_test (y : ℝ) : Integrable (fun t ↦ (1+‖vertical (1/4) t‖)*‖test y (vertical (1/4) t)‖) := by
  have h := (mellinSymbol_firstMoment_integrable (a:=45) (r:=1) (d:=1/4) (by norm_num) one_pos (by norm_num)).mul_const (Real.exp ((1/4)*y))
  have hi := (test_integrable y (σ:=1/4) (by norm_num)).norm.add h
  apply hi.congr; filter_upwards with t
  simp only [Pi.add_apply,test,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,vertical_re]; ring

private def integrand (y t x : ℝ) := kernelSum (vertical (1/4) t) x * test y (vertical (1/4) t)

private lemma pair_integrable (y : ℝ) : Integrable (Function.uncurry (integrand y)) (volume.prod μ₁) := by
  have hT : Measurable (fun p : ℝ×ℝ ↦ test y (vertical (1/4) p.1)) := (continuous_test y).measurable.comp measurable_fst
  have hm : Measurable (Function.uncurry (integrand y)) := by
    apply Measurable.mul _ hT; unfold kernelSum digammaKernel weight vertical; fun_prop
  have hconst : Integrable (fun _ : ℝ ↦ (1:ℝ)) μ₁ := integrableOn_const (measure_Ioo_lt_top : volume (Ioo (0:ℝ) 1) < ⊤).ne
  apply (((weighted_test y).const_mul 12).mul_prod hconst).mono' hm.aestronglyMeasurable
  have hae : ∀ᵐ p : ℝ×ℝ ∂volume.prod μ₁, p.2 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioo)
  filter_upwards [hae] with p hx
  let s := vertical (1/4) p.1
  have h₁ := digammaKernel_bound (s:=s) (by norm_num [s]) hx
  have h₂ := digammaKernel_bound (s:=1-s) (by norm_num [s]) hx
  have h₃ : ‖1-s‖ ≤ 1+‖s‖ := by simpa using norm_sub_le (1:ℂ) s
  have hb : ‖kernelSum s p.2‖ ≤ 12*(1+‖s‖) := (norm_add_le ..).trans (by linarith only [h₁,h₂,h₃,norm_nonneg s])
  change ‖kernelSum s p.2 * test y s‖ ≤ 12*((1+‖s‖)*‖test y s‖)*1
  rw [norm_mul,mul_one,← mul_assoc]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

private lemma height_section (y t : ℝ) : (∫ x in Ioo (0:ℝ) 1, integrand y t x) = arch (vertical (1/4) t)*test y (vertical (1/4) t) := by
  unfold integrand; rw [integral_mul_const,kernelSum_integral (by simp)]

lemma arch_integrable (y : ℝ) : Integrable (fun t ↦ arch (vertical (1/4) t)*test y (vertical (1/4) t)) := by
  exact (pair_integrable y).integral_prod_left.congr (.of_forall (height_section y))


theorem gamma_swap (y : ℝ) : lineValue (fun t ↦ arch (vertical (1/4) t)*test y (vertical (1/4) t)) =
    ∫ x in Ioo (0:ℝ) 1, lineValue (fun t ↦ kernelSum (vertical (1/4) t) x * test y (vertical (1/4) t)) := by
  have swap := integral_integral_swap (pair_integrable y)
  simp only [height_section] at swap
  unfold lineValue; rw [swap,← integral_const_mul]; rfl

end Fujii.SharpnessFortyFive
