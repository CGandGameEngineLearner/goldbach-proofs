import Conjectures.TriangleLogSaving.Mbr10.Inversion
import Conjectures.TriangleLogSaving.Mbr19.Logs

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real MeasureTheory Set MBarLog AM110Seed
open scoped FourierTransform
noncomputable section
namespace MBR

def hcap (b a : ℝ) : ℂ := shape b (cz a)
def wingC (b t : ℝ) : ℂ := wing b t

theorem wingC_cont (b : ℝ) : Continuous (wingC b) :=
  Complex.continuous_ofReal.comp (wing_cont b)

theorem wingC_int (b : ℝ) : Integrable (wingC b) := by
  apply (wingC_cont b).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0:ℝ)) (b := 2*b))
  intro a ha
  by_contra hn
  apply ha
  rw [wingC,wing_out (by simp only [mem_Icc,not_and] at hn; rcases le_total a 0 with h|h
                         · exact Or.inl h
                         · exact Or.inr (le_of_not_ge (hn h))),Complex.ofReal_zero]

theorem hcap_repr {b : ℝ} (hb : 0 ≤ b) (a : ℝ) :
    hcap b a = ∫ t, wingC b t * cis (a*t) := by
  rw [hcap,shape,intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*b)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioc 0 (2*b))
    (f:=fun t => wingC b t * cis (a*t)) (μ:=volume) (by
      intro t ht
      have h : t ≤ 0 ∨ 2*b ≤ t := by
        simp only [mem_Ioc,not_and] at ht
        exact or_iff_not_imp_left.mpr fun hn => le_of_not_ge (ht (lt_of_not_ge hn))
      simp only [wingC,wing_out h,Complex.ofReal_zero,zero_mul])]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  dsimp only [wingC,jet,cz,cis]
  rw [Complex.ofReal_mul]
  ring_nf

theorem hcap_cont {b : ℝ} (hb : 0 ≤ b) : Continuous (hcap b) :=
  inverse_cont (wingC_int b) (hcap_repr hb)

theorem hcap_bound {b : ℝ} (hb : 0 ≤ b) (a : ℝ) :
    ‖hcap b a‖ ≤ 12/(1+a^2) := by
  have h := shape_num hb (cz a)
  have hd : ‖1-cz a^2‖ = 1 + a^2 := by
    rw [show 1-cz a^2 = ((1+a^2:ℝ):ℂ) by
      simp [cz,mul_pow,Complex.I_sq], Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hr : (cz a).re = 0 := by simp [cz]
  rw [hd,hr] at h
  apply (le_div_iff₀ (by positivity : 0 < 1+a^2)).mpr
  rw [mul_comm]
  apply h.trans
  simp only [bound,max_self,zero_mul,Real.exp_zero]
  rw [Real.exp_neg,←div_eq_inv_mul]
  have he : 1+1+2*b*1 ≤ 10 * Real.exp b := by linarith [Real.add_one_le_exp b]
  linarith [(div_le_iff₀ (Real.exp_pos b)).mpr he]

theorem hcap_mass {b : ℝ} (hb : 0 ≤ b) :
    (∫ a, cis (-(a*b)) * hcap b a) = ((2*π:ℝ):ℂ) * ((1-Real.exp (-b):ℝ):ℂ) := by
  rw [inversion (wingC_int b) (wingC_cont b) (hcap_repr hb) (hcap_bound hb), wingC,
    wing_in hb (by linarith : b ≤ 2*b),sub_self,abs_zero,neg_zero,Real.exp_zero]

def phased (b y s : ℝ) := wave b s * hcap b (y-s)

theorem phased_cont {b : ℝ} (hb : 0 ≤ b) (y : ℝ) : Continuous (phased b y) := by
  unfold phased wave
  have h : Continuous (fun s => hcap b (y-s)) :=
    (hcap_cont hb).comp (continuous_const.sub continuous_id)
  exact Continuous.mul (by fun_prop) h

theorem phased_bound {b : ℝ} (hb : 0 ≤ b) (y s : ℝ) :
    ‖phased b y s‖ ≤ 6 * lorentz y s := by
  rw [phased,norm_mul,wave_norm,one_mul,lorentz,←mul_div_assoc]
  exact (hcap_bound hb _).trans_eq (by norm_num)

theorem phased_mass {b : ℝ} (hb : 0 ≤ b) (y : ℝ) :
    (∫ s, phased b y s) = ((2*π:ℝ):ℂ) * ((1-Real.exp (-b):ℝ):ℂ) * wave b y := by
  have eq (s : ℝ) : phased b y s =
      (cis (-((y-s)*b)) * hcap b (y-s)) * wave b y := by
    change cis (b*s) * _ = _ * cis (b*y)
    rw [show b*s = -((y-s)*b)+b*y by ring,cis_add]
    ring
  simp_rw [eq]
  rw [integral_mul_const, integral_sub_left_eq_self (fun t => cis (-(t*b)) * hcap b t)
    volume y,hcap_mass hb]

theorem plot_crit (b y s : ℝ) :
    plot b (-s) (critPt y) = hcap b (y-s) := by
  have h : critPt y-1/2+cz (-s) = cz (y-s) := by
    unfold critPt cz
    push_cast
    ring
  rw [plot,h,hcap]

end MBR
end
