module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Complex MeasureTheory
open scoped ENNReal

namespace EHP

theorem complex_norm_add_square (z c:ℂ) :
    ‖z+c‖^2=‖z‖^2+‖c‖^2+2*(z*star c).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,
    mul_re,Complex.star_def,conj_re,conj_im]
  ring

theorem mean_zero_energy_add_constant {X:Type*} [MeasurableSpace X]
    (μ:Measure X) [IsFiniteMeasure μ] (f:X→ℂ)
    (hf:Integrable f μ) (hfsq:Integrable (fun x=>‖f x‖^2) μ)
    (hmean:(∫ x,f x ∂μ)=0) (c:ℂ) :
    (∫ x,‖f x+c‖^2 ∂μ)=(∫ x,‖f x‖^2 ∂μ)+‖c‖^2*μ.real Set.univ := by
  have hcross : (∫ x,2*(f x*star c).re ∂μ)=0 := by
    rw [integral_const_mul]
    have he : (∫ x,(f x*star c).re ∂μ)=(∫ x,f x*star c ∂μ).re :=
      Complex.reCLM.integral_comp_comm (hf.mul_const (star c))
    rw [he,integral_mul_const,hmean,zero_mul,zero_re,mul_zero]
  simp_rw [complex_norm_add_square]
  have hsum : Integrable (fun x=>‖f x‖^2+‖c‖^2) μ :=
    hfsq.add (integrable_const _)
  have hci : Integrable (fun x=>2*(f x*star c).re) μ :=
    (Complex.reCLM.integrable_comp (hf.mul_const (star c))).const_mul 2
  rw [integral_add hsum hci,integral_add hfsq (integrable_const (‖c‖^2)),
    hcross,integral_const,add_zero]
  simp only [smul_eq_mul,mul_comm]

/-- Optimizing a constant shift turns zero mean into an extra energy
term. Only a positive upper bound for the excess total mass is needed. -/
theorem constant_shift_energy_bound (A E W m:ℝ) (k:ℂ)
    (hA:0<A) (hE:0<E) (hm:m≤A*(1+E))
    (hbound:∀ c:ℂ, A*‖k+c‖^2≤W+‖c‖^2*m) :
    A*(1+1/E)*‖k‖^2≤W := by
  have h := hbound (k/(E:ℂ))
  have hupper : ‖k/(E:ℂ)‖^2*m≤‖k/(E:ℂ)‖^2*(A*(1+E)) :=
    mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  have hkn : ‖k/(E:ℂ)‖^2=‖k‖^2/E^2 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hE,div_pow]
  have hadd : ‖k+k/(E:ℂ)‖^2=(1+1/E)^2*‖k‖^2 := by
    have he : k+k/(E:ℂ)=((1+1/E:ℝ):ℂ)*k := by push_cast; ring
    rw [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hkn,hadd] at h
  rw [hkn] at hupper
  have hh : A*(1+1/E)^2*‖k‖^2≤W+(‖k‖^2/E^2)*(A*(1+E)) := by nlinarith
  have hid : A*(1+1/E)^2*‖k‖^2-(‖k‖^2/E^2)*(A*(1+E))=
      A*(1+1/E)*‖k‖^2 := by field_simp; ring
  linarith

end EHP
