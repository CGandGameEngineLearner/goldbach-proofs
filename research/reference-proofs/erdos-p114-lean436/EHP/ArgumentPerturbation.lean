module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section

open Complex Real Set

namespace EHP

theorem arg_div_upper_half_plane (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) :
    (z/w).arg = z.arg-w.arg := by
  have hz0 : z ≠ 0 := ne_of_apply_ne Complex.im (by simpa using hz.ne')
  have hw0 : w ≠ 0 := ne_of_apply_ne Complex.im (by simpa using hw.ne')
  have ha := Complex.arg_div_coe_angle hz0 hw0
  rw [← Real.Angle.coe_sub] at ha
  apply (Complex.arg_coe_angle_eq_iff_eq_toReal.mp ha).trans
  apply Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr
  have hzlo := Complex.arg_nonneg_iff.mpr hz.le
  have hwlo := Complex.arg_nonneg_iff.mpr hw.le
  have hzhi := Complex.arg_le_pi z
  have hwhi := Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')
  constructor <;> linarith

theorem sin_arg_le_distance_one (z : ℂ) :
    |Real.sin z.arg| ≤ ‖z-1‖ := by
  by_cases hz : z=0
  · simp [hz]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : z.im^2 ≤ ‖z-1‖^2*‖z‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.one_re,
      Complex.sub_im,Complex.one_im,sub_zero]
    nlinarith only [sq_nonneg (z.re^2+z.im^2-z.re)]
  have hb : |z.im| ≤ ‖z-1‖*‖z‖ := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) hn.le)).mp
    simpa only [sq_abs,mul_pow] using hsq
  rw [Complex.sin_arg,abs_div,abs_of_pos hn]
  exact (div_le_iff₀ hn).mpr hb

theorem abs_arg_le_distance_one (z : ℂ) (hz : ‖z-1‖<1) :
    |z.arg| ≤ (Real.pi/2)*‖z-1‖ := by
  have hre : 0 < z.re := by
    have hh := (abs_le.mp (Complex.abs_re_le_norm (z-1))).1
    simp only [sub_re,one_re] at hh
    linarith
  have harg : |z.arg| ≤ Real.pi/2 := by
    apply abs_le.mpr
    exact ⟨(Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre)).le,
      Complex.arg_le_pi_div_two_iff.mpr (Or.inl hre.le)⟩
  have hj := Real.mul_abs_le_abs_sin harg
  have hs := sin_arg_le_distance_one z
  have hh : 2*|z.arg| ≤ Real.pi*‖z-1‖ := by
    have hh := hj.trans hs
    rw [div_mul_eq_mul_div] at hh
    simpa only [mul_comm] using (div_le_iff₀ Real.pi_pos).mp hh
  linarith

theorem upper_half_plane_argument_perturbation (z w : ℂ)
    (hz : 0<z.im) (hw : 0<w.im) (hclose : ‖z-w‖<‖w‖) :
    |z.arg-w.arg| ≤ (Real.pi/2)*(‖z-w‖/‖w‖) := by
  have hw0 : w ≠ 0 := ne_of_apply_ne Complex.im (by simpa using hw.ne')
  have hnorm : ‖z/w-1‖=‖z-w‖/‖w‖ := by
    rw [div_sub_one hw0,norm_div]
  rw [← arg_div_upper_half_plane z w hz hw]
  have hh := abs_arg_le_distance_one (z/w) (by
    rw [hnorm]
    exact (div_lt_one (norm_pos_iff.mpr hw0)).mpr hclose)
  rwa [hnorm] at hh

end EHP
