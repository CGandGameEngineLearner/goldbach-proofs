import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z19Support

section PartDensity
noncomputable section
namespace Shape
open Quarter Complex MeasureTheory Set Filter
open scoped Classical Topology ComplexConjugate FourierTransform

def tau := 2*Real.pi
def density (f : Wave) (x : ℝ) := tau⁻¹ * (act f (atom (-x))).re

lemma tau_pos : 0 < tau := by unfold tau;positivity
lemma tau_inv_small : tau⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by unfold tau;linarith [Real.pi_gt_three])

variable {l h : ℝ} {f : Wave}
lemma fourier_act (f : Wave) (s : ℝ) : 𝓕 f s = act f (atom (-(tau*s))) := by
  rw [Real.fourier_real_eq_integral_exp_smul,act]
  congr 1;ext x : 1
  dsimp only [smul_eq_mul,atom,osc,tau]
  rw [mul_comm]
  congr 2
  push_cast;ring

lemma density_eq (f : Wave) (x : ℝ) : density f x = tau⁻¹ * (𝓕 f (x/tau)).re := by
  rw [fourier_act,mul_div_cancel₀ _ tau_pos.ne'];rfl

lemma density_cont (hi : Integrable f) : Continuous (density f) := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  simp_rw [funext (density_eq f)]
  fun_prop

lemma Supp.density_out (hf : Supp l h f) (hi : Integrable f) {x : ℝ} (hx : x ∉ Icc l h) :
    density f x = 0 := by rw [density,hf.detect hi hx,zero_re,mul_zero]

lemma Supp.density_int (hf : Supp l h f) (hi : Integrable f) : Integrable (density f) :=
  (density_cont hi).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (K:=Icc l h) isCompact_Icc
      fun _ h => Classical.byContradiction fun h' => h (hf.density_out hi h'))

lemma Supp.density_formula (hf : Supp l h f) (x : ℝ) :
    (density f x:ℂ) = (↑(tau⁻¹):ℂ)*act f (atom (-x)) := by
  rw [density,ofReal_mul,hf.real_act]

lemma Supp.density_fourier (hf : Supp l h f) (s : ℝ) :
    𝓕 f s = (tau:ℂ) * (density f (tau*s):ℂ) := by
  rw [hf.density_formula,fourier_act,←mul_assoc,←ofReal_mul,mul_inv_cancel₀ tau_pos.ne',ofReal_one,one_mul]

lemma Supp.transform_int (hf : Supp l h f) (hi : Integrable f) : Integrable (𝓕 f) := by
  have hu := (integrable_comp_smul_iff volume (density f) (R:=tau) tau_pos.ne').mpr (hf.density_int hi)
  rw [funext hf.density_fourier]
  exact hu.ofReal.const_mul _

lemma Supp.inverse (hf : Supp l h f) (hi : Integrable f) :
    average volume (density f) id = f := by
  ext t : 1
  have he := congrFun (hf.cont.fourierInv_fourier_eq hi (hf.transform_int hi)) t
  rw [Real.fourierInv_eq_fourier_neg,fourier_act] at he
  let g := fun x : ℝ => (density f x:ℂ)*atom x t
  have hc : act (𝓕 f) (atom (-(tau * -t))) = ∫ x : ℝ, (tau:ℂ) * g (tau*x) := by
    unfold act
    congr 1
    ext x : 1
    rw [hf.density_fourier,mul_assoc]
    dsimp only [g]
    rw [show atom (-(tau * -t)) x = atom (tau*x) t by
      unfold atom osc;congr 3;ring]
  rw [hc,integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr tau_pos),
    Complex.real_smul,←mul_assoc,←ofReal_mul,mul_inv_cancel₀ tau_pos.ne',ofReal_one,one_mul] at he
  exact he
end Shape
end
end PartDensity

section PartTax
noncomputable section
namespace Shape
open Quarter MeasureTheory Set
open scoped Classical

def growth (t : ℝ) := 1+Real.log (1+|t|)
lemma growth_one (t : ℝ) : 1 ≤ growth t :=
  le_add_of_nonneg_right (Real.log_nonneg (by simp))
lemma growth_pos (t : ℝ) : 0 < growth t := zero_lt_one.trans_le (growth_one t)
lemma growth_cont : Continuous growth := by
  unfold growth;fun_prop (disch:=intros;positivity)
lemma growth_log (t : ℝ) : Real.log (2+|t|) ≤ growth t := by
  have hu := Real.log_le_log (show (0:ℝ) < 2+|t| by positivity)
    (show 2+|t| ≤ 2*(1+|t|) by linarith [abs_nonneg t])
  rw [Real.log_mul (by norm_num) (by positivity)] at hu
  unfold growth;linarith [Real.log_two_lt_d9]
lemma growth_sub (s t : ℝ) : growth (s-t) ≤ growth s * growth t := by
  have hx := Real.log_le_log (show (0:ℝ) < 1+|s-t| by positivity)
    (show 1+|s-t| ≤ (1+|s|)*(1+|t|) by
      nlinarith [abs_sub s t,mul_nonneg (abs_nonneg s) (abs_nonneg t)])
  rw [Real.log_mul (by positivity) (by positivity)] at hx
  unfold growth
  linarith [mul_nonneg (Real.log_nonneg (by simp : 1 ≤ 1+|s|))
    (Real.log_nonneg (by simp : 1 ≤ 1+|t|))]
lemma growth_le (t : ℝ) : growth t ≤ 2*(1+|t|)^((1:ℝ)/2) := by
  rw [←Real.sqrt_eq_rpow]
  unfold growth
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos (by positivity : 0 < 1+|t|))
  rw [Real.log_sqrt (by positivity)] at h
  linarith

def tax := 1+∫ t : ℝ, growth t/(1+|t|)^2

lemma tax_one : 1 ≤ tax := le_add_of_nonneg_right
  (integral_nonneg fun t => div_nonneg (growth_pos t).le (by positivity))
lemma tax_pos : 0 < tax := zero_lt_one.trans_le tax_one

lemma tax_int : Integrable (fun t : ℝ => growth t/(1+|t|)^2) := by
  have hi : Integrable (fun t : ℝ => (1 + ‖t‖)^(-((3:ℝ)/2))) :=
    integrable_one_add_norm (by norm_num)
  apply (hi.const_mul 2).mono'
  · exact (by have := growth_cont;fun_prop (disch:=intros;positivity) :
      Continuous (fun t : ℝ => growth t/(1+|t|)^2)).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg (div_nonneg (growth_pos t).le (by positivity)),Real.norm_eq_abs]
  refine (div_le_div_of_nonneg_right (growth_le t) (by positivity)).trans_eq ?_
  rw [mul_div_assoc,←Real.rpow_natCast (1+|t|) 2,←Real.rpow_sub (by positivity)]
  norm_num

structure Smooth (l h B : ℝ) (f : Wave) : Prop where
  supp : Supp l h f
  nn : 0 ≤ B
  decay : ∀ t, ‖f t‖ ≤ B/(1+|t|)^2

namespace Smooth
variable {l h B C : ℝ} {f g : Wave}
lemma cont (hf : Smooth l h B f) : Continuous f := hf.supp.cont
lemma int_le (hf : Smooth l h B f) (t : ℝ) :
    ‖f t‖ * growth t ≤ B * (growth t/(1+|t|)^2) :=
  (mul_le_mul_of_nonneg_right (hf.decay t) (growth_pos _).le).trans_eq (by ring)
lemma weighted (hf : Smooth l h B f) : Integrable (fun t => ‖f t‖*growth t) := by
  refine (tax_int.const_mul B).mono' (hf.cont.norm.mul growth_cont).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (growth_pos _).le)]
  exact hf.int_le _
lemma cost (hf : Smooth l h B f) : (∫ t, ‖f t‖ * growth t) ≤ B*tax := by
  refine (integral_mono hf.weighted (tax_int.const_mul B) hf.int_le).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hf.nn
lemma int (hf : Smooth l h B f) : Integrable f :=
  hf.weighted.mono' hf.cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => le_mul_of_one_le_right (norm_nonneg _) (growth_one _))
lemma l1 (hf : Smooth l h B f) : (∫ t, ‖f t‖) ≤ B*tax :=
  (integral_mono hf.int.norm hf.weighted fun _ =>
    le_mul_of_one_le_right (norm_nonneg _) (growth_one _)).trans hf.cost
lemma density_bound (hf : Smooth l h B f) (x : ℝ) : |density f x| ≤ B*tax := by
  rw [density,abs_mul,abs_of_pos (inv_pos.mpr tau_pos)]
  apply (mul_le_of_le_one_left (abs_nonneg _) tau_inv_small).trans
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_integral_le_integral_norm ..).trans
  simpa only [norm_mul,atom_norm,mul_one] using hf.l1
lemma inverse (hf : Smooth l h B f) : average volume (density f) id = f := hf.supp.inverse hf.int
lemma sub (hf : Smooth l h B f) (hg : Smooth l h C g) : Smooth l h (B+C) (f-g) where
  supp := hf.supp.sub hg.supp
  nn := add_nonneg hf.nn hg.nn
  decay := by
    intro t; rw [add_div]
    exact (norm_sub_le ..).trans (add_le_add (hf.decay t) (hg.decay t))
end Smooth
end Shape
end
end PartTax
