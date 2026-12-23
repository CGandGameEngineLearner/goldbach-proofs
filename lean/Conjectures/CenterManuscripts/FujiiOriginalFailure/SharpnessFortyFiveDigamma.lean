import Conjectures.CenterManuscripts.FujiiOriginalFailure.DigammaDifference
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology Interval
namespace Fujii.SharpnessFortyFive

def weight (s : ℂ) (x : ℝ) := Complex.exp ((Real.log x : ℂ)*s)
def digammaKernel (s : ℂ) (x : ℝ) := ((x:ℂ) - weight s x)/(1-(x:ℂ)^2)

lemma weight_cpow (s : ℂ) {x : ℝ} (hx : 0<x) : weight s x = (x:ℂ)^s := by
  rw [weight,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),Complex.ofReal_log hx.le]

private lemma exp_delta {z : ℂ} (hz : z.re ≤ 0) : ‖Complex.exp z - 1‖ ≤ 2*‖z‖ := by
  by_cases h : ‖z‖ ≤ 1
  · exact Complex.norm_exp_sub_one_le h
  · have hb : ‖Complex.exp z‖ ≤ 1 := by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hz
    have h' := norm_sub_le (Complex.exp z) 1
    simp only [norm_one] at h'; linarith

lemma digammaKernel_bound {s : ℂ} (hs : 0 ≤ s.re) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    ‖digammaKernel s x‖ ≤ 4*(1+‖s‖) := by
  have hl := Real.log_nonpos hx.1.le hx.2.le
  have he : ((Real.log x:ℂ)*s).re ≤ 0 := by simpa using mul_nonpos_of_nonpos_of_nonneg hl hs
  have hd : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0<1+x by linarith [hx.1])]
  have hc : (1-(x:ℂ)^2) = ((1-x^2:ℝ):ℂ) := by push_cast; rfl
  rw [digammaKernel,norm_div,hc,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,div_le_iff₀ hd]
  by_cases h : x ≤ 1/2
  · have hb : ‖weight s x‖ ≤ 1 := by rw [weight,Complex.norm_exp]; exact Real.exp_le_one_iff.mpr he
    have h' := norm_sub_le (x:ℂ) (weight s x)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1] at h'
    have hd' : 1/2 ≤ 1-x^2 := by nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr h)]
    nlinarith only [h',h,hb,hd',norm_nonneg s,mul_nonneg (norm_nonneg s) hd.le]
  · have hl' := Real.log_le_sub_one_of_pos (inv_pos.mpr hx.1)
    rw [Real.log_inv] at hl'
    have hi : x⁻¹-1 ≤ 2*(1-x) := by
      rw [← one_div,div_sub_one hx.1.ne',div_le_iff₀ hx.1]; nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (show 0 ≤ 2*x-1 by linarith)]
    have hb := exp_delta he
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hl] at hb
    change ‖weight s x-1‖ ≤ _ at hb
    have h' := norm_sub_le (x:ℂ) (1:ℂ)
    have hn : ‖(x:ℂ)-1‖ = 1-x := by rw [show (x:ℂ)-1=((x-1:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Real.norm_eq_abs, abs_of_nonpos (by linarith [hx.2])]; ring
    have htri := norm_sub_le_norm_sub_add_norm_sub (x:ℂ) (1:ℂ) (weight s x)
    rw [hn,norm_sub_rev 1 (weight s x)] at htri
    have hd' : 1-x ≤ 1-x^2 := by nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)]
    nlinarith only [htri,hb,hd',hx.2, mul_le_mul_of_nonneg_right (hl'.trans hi) (norm_nonneg s),mul_le_mul_of_nonneg_right hd' (norm_nonneg s)]

private def term (s : ℂ) (k : ℕ) (x : ℝ) := ((x:ℂ)-weight s x)*((x:ℂ)^2)^k

private lemma norm_terms {s : ℂ} {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasSum (fun k ↦ ‖term s k x‖) ‖digammaKernel s x‖ := by
  have h : x^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0<1+x by linarith [hx.1])]
  have hh := (hasSum_geometric_of_lt_one (sq_nonneg x) h).mul_left ‖(x:ℂ)-weight s x‖
  have hc : (1-(x:ℂ)^2) = ((1-x^2:ℝ):ℂ) := by push_cast; rfl
  simpa only [term,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1,digammaKernel,norm_div,hc,
    norm_inv,abs_of_pos (sub_pos.mpr h),div_eq_mul_inv] using hh

private lemma terms_sum {s : ℂ} {x : ℝ} (hx : x ∈ Ioo 0 1) : HasSum (fun k ↦ term s k x) (digammaKernel s x) := by
  have h : ‖(x:ℂ)^2‖ < 1 := by
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0<1+x by linarith [hx.1])]
  simpa only [term,digammaKernel,div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one h).mul_left ((x:ℂ)-weight s x)

private lemma integral_power {z : ℂ} (hz : 0 ≤ z.re) : (∫ x in (0:ℝ)..1, (x:ℂ)^z) = (z+1)⁻¹ := by
  have hn : z+1 ≠ 0 := fun h ↦ by have he := congrArg Complex.re h; simp at he; linarith
  rw [integral_cpow (.inl (by linarith : -1<z.re)),Complex.ofReal_one,Complex.ofReal_zero,Complex.one_cpow,Complex.zero_cpow hn]; ring

private lemma term_integral {s : ℂ} (hs : 0 ≤ s.re) (k : ℕ) : (∫ x in (0:ℝ)..1, term s k x) =
    ((1+(k:ℂ))⁻¹ - ((s+1)/2+k)⁻¹)/2 := by
  have h1 : 0 ≤ (1+2*(k:ℂ)).re := by simp; positivity
  have h2 : 0 ≤ (s+2*(k:ℂ)).re := by simp [Complex.add_re]; positivity
  have eq : (∫ x in (0:ℝ)..1, term s k x) = ∫ x in (0:ℝ)..1, ((x:ℂ)^(1+2*(k:ℂ)) - (x:ℂ)^(s+2*(k:ℂ))) := by
    apply intervalIntegral.integral_congr_ae; filter_upwards with x hx
    have hx' : 0 < x := (show x ∈ Ioc (0:ℝ) 1 by simpa using hx).1
    have hn := Complex.ofReal_ne_zero.mpr hx'.ne'
    rw [term,weight_cpow s hx',Complex.cpow_add _ _ hn,Complex.cpow_add _ _ hn,Complex.cpow_one,
      show (2:ℂ)*(k:ℂ) = ((2*k:ℕ):ℂ) by push_cast; rfl,Complex.cpow_natCast,pow_mul]; ring
  rw [eq,intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_cpow (.inl h1)) (intervalIntegral.intervalIntegrable_cpow (.inl h2)),integral_power h1,integral_power h2]
  rw [show 1+2*(k:ℂ)+1=2*(1+k) by ring,show s+2*(k:ℂ)+1=2*((s+1)/2+k) by ring,mul_inv_rev,mul_inv_rev]; ring


theorem integral_digammaKernel {s : ℂ} (hs : 0 ≤ s.re) :
    (∫ x in (0:ℝ)..1, digammaKernel s x) = (Complex.digamma ((s+1)/2)+(Real.eulerMascheroniConstant:ℂ))/2 := by
  have hae : ∀ᵐ x : ℝ ∂volume, x ∈ Ι (0:ℝ) 1 → x ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [volume.ae_ne (1:ℝ)] with x hn hx
    have h : x ∈ Ioc (0:ℝ) 1 := by simpa using hx
    exact ⟨h.1,lt_of_le_of_ne h.2 hn⟩
  have hi : IntervalIntegrable (fun x : ℝ ↦ ∑' k : ℕ, ‖term s k x‖) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hm : Measurable (fun x : ℝ ↦ ∑' k : ℕ, ‖term s k x‖) := by apply Measurable.tsum; intro k; unfold term weight; fun_prop
    apply (integrableOn_const (C:=4*(1+‖s‖)) (measure_Ioo_lt_top : volume (Ioo (0:ℝ) 1) < ⊤).ne).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [(norm_terms (s:=s) hx).tsum_eq,Real.norm_of_nonneg (norm_nonneg _)]
    exact digammaKernel_bound hs hx
  have hi' := intervalIntegral.hasSum_integral_of_dominated_convergence (F:=term s) (f:=digammaKernel s) (fun k x ↦ ‖term s k x‖)
    (fun k ↦ (show Measurable (term s k) by unfold term weight; fun_prop).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun _ _ ↦ le_rfl) (by filter_upwards [hae] with x h hx; exact (norm_terms (s:=s) (h hx)).summable) hi
    (by filter_upwards [hae] with x h hx; exact terms_sum (h hx))
  have hd := (hasSum_digamma_sub (s:=1) (w:=(s+1)/2) (by norm_num) (by simp; linarith)).div_const (2:ℂ)
  simp only [term_integral hs] at hi'
  simpa only [Complex.digamma_one,sub_neg_eq_add] using hi'.unique hd

end Fujii.SharpnessFortyFive
