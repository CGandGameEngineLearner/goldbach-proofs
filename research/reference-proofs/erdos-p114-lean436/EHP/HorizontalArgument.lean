module

public import EHP.ArgumentPerturbation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

noncomputable section

open Complex Real Set

namespace EHP

theorem arg_eq_arctan_of_re_pos (z : ℂ) (hz : 0<z.re) :
    z.arg=Real.arctan (z.im/z.re) := by
  have hz0:z≠0:=ne_of_apply_ne Complex.re (by simpa using hz.ne')
  apply (Real.arctan_eq_of_tan_eq ?_ ?_).symm
  · rw [Real.tan_eq_sin_div_cos,Complex.sin_arg,Complex.cos_arg hz0]
    field_simp
  · exact ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)⟩

theorem horizontal_argument_upper (x y : ℝ) (hy:0<y) :
    ((x:ℂ)+(y:ℂ)*I).arg=Real.pi/2-Real.arctan (x/y) := by
  let z:ℂ:=(y:ℂ)-(x:ℂ)*I
  have hre:0<z.re:=by simpa [z] using hy
  have hz0:z≠0:=ne_of_apply_ne Complex.re (by simpa using hre.ne')
  have ha:z.arg= -Real.arctan (x/y):=by
    rw [arg_eq_arctan_of_re_pos z hre]
    simp [z,neg_div,Real.arctan_neg]
  have he:z*I=(x:ℂ)+(y:ℂ)*I:=by dsimp[z];ring_nf; simp [I_sq]
  have hb:=Real.arctan_mem_Ioo (x/y)
  have hm:z.arg+I.arg∈Ioc (-Real.pi) Real.pi:=by
    rw [ha,Complex.arg_I]
    constructor <;> linarith [Real.pi_pos,hb.1,hb.2]
  rw [← he,Complex.arg_mul hz0 I_ne_zero hm,ha,Complex.arg_I]
  ring

def horizontalRootArgument (ζ:ℂ) (h x:ℝ) : ℝ :=
  ((x:ℂ)+(h:ℂ)*I-ζ).arg

theorem horizontalRootArgument_upper (ζ:ℂ) (h x:ℝ) (hζ:ζ.im<h) :
    horizontalRootArgument ζ h x=
      Real.pi/2-Real.arctan ((x-ζ.re)/(h-ζ.im)) := by
  have he:(x:ℂ)+(h:ℂ)*I-ζ=((x-ζ.re:ℝ):ℂ)+((h-ζ.im:ℝ):ℂ)*I:=by
    apply Complex.ext <;> simp
  unfold horizontalRootArgument
  rw [he,horizontal_argument_upper _ _ (sub_pos.mpr hζ)]

theorem horizontalRootArgument_continuous (ζ:ℂ) (h:ℝ) (hζ:ζ.im≠h) :
    Continuous (horizontalRootArgument ζ h) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hh : (x:ℂ)+(h:ℂ)*I-ζ ∈ Complex.slitPlane := by
    apply Or.inr
    simp only [sub_im,add_im,ofReal_im,mul_im,ofReal_re,I_im,mul_one,
      I_re,mul_zero,add_zero,zero_add]
    exact sub_ne_zero.mpr hζ.symm
  change ContinuousAt (fun t:ℝ => Complex.arg ((t:ℂ)+(h:ℂ)*I-ζ)) x
  exact (Complex.continuousAt_arg hh).comp (f:=fun t:ℝ => (t:ℂ)+(h:ℂ)*I-ζ)
    (show ContinuousAt (fun t:ℝ => (t:ℂ)+(h:ℂ)*I-ζ) x by fun_prop)

theorem horizontalRootArgument_decrease_nonneg (ζ:ℂ) (h s:ℝ)
    (hζ:ζ.im<h) (hs:0≤s) :
    0≤horizontalRootArgument ζ h (-s)-horizontalRootArgument ζ h s := by
  rw [horizontalRootArgument_upper ζ h (-s) hζ,horizontalRootArgument_upper ζ h s hζ]
  have hh:=Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right
    (show -s-ζ.re≤s-ζ.re by linarith) (sub_pos.mpr hζ).le)
  linarith

theorem horizontalRootArgument_model_decrease (h s:ℝ) (hh:0<h) :
    horizontalRootArgument 0 h (-s)-horizontalRootArgument 0 h s=
      2*Real.arctan (s/h) := by
  rw [horizontalRootArgument_upper 0 h (-s) (by simpa using hh),
    horizontalRootArgument_upper 0 h s (by simpa using hh)]
  simp only [zero_re,zero_im,sub_zero,neg_div,Real.arctan_neg]
  ring

end EHP
