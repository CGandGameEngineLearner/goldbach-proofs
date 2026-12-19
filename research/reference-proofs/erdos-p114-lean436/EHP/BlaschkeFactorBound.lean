module

public import EHP.BetaRootLowerBound
public import Mathlib.Analysis.Complex.CanonicalDecomposition

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace EHP

theorem blaschke_denominator_ne_zero (b s:ℝ) (hs:0≤s) (hb:s<b)
    (a z:ℂ) (ha:‖a‖≤s) (hz:‖z‖≤s) :
    (b:ℂ)^2-conj a*z≠0 := by
  have hb0:0<b:=lt_of_le_of_lt hs hb
  apply sub_ne_zero.mpr
  intro he
  have hn:=congrArg norm he
  simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb0,
    norm_mul,norm_conj] at hn
  have hh:‖a‖*‖z‖≤s*s:=mul_le_mul ha hz (norm_nonneg _) hs
  nlinarith only [hh,hn,hs,hb]

theorem blaschke_factor_moduli_bound (b:ℝ) (hb:0<b) (a z:ℂ)
    (ha:‖a‖<b) (hz:‖z‖<b) :
    b*‖z-a‖/(‖(b:ℂ)^2-conj a*z‖)≤
      b*(‖z‖+‖a‖)/(b^2+‖z‖*‖a‖) := by
  let u:=‖z‖
  let v:=‖a‖
  let t:ℝ:=(conj a*z).re
  have hu:0≤u:=norm_nonneg _
  have hv:0≤v:=norm_nonneg _
  have hnorm:‖conj a*z‖=u*v:=by simp only [norm_mul,norm_conj,u,v]; ring
  have ht:0≤u*v+t:=by
    have hh: -‖conj a*z‖≤(conj a*z).re := (abs_le.mp (Complex.abs_re_le_norm _)).1
    rw [hnorm] at hh
    linarith only [hh]
  have hza:‖z-a‖^2=u^2+v^2-2*t:=by
    rw [← normSq_eq_norm_sq,Complex.normSq_sub]
    simp only [normSq_eq_norm_sq,u,v,t,mul_comm z (conj a)]
  have hden:‖(b:ℂ)^2-conj a*z‖^2=b^4+u^2*v^2-2*b^2*t:=by
    rw [← ofReal_pow,← normSq_eq_norm_sq,Complex.normSq_sub]
    simp only [normSq_eq_norm_sq,
      norm_mul,norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg b),
      mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,conj_re,u,v,t]
    ring
  have hbp:0<b^2+u*v:=by positivity
  have hdn:0<‖(b:ℂ)^2-conj a*z‖:=by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro he
    have hh:=congrArg norm he
    simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,hnorm] at hh
    have hmul:u*v<b*b:=
      (mul_le_mul_of_nonneg_right hz.le hv).trans_lt (mul_lt_mul_of_pos_left ha hb)
    nlinarith only [hh,hmul]
  have hbu:0≤b^2-u^2:=by dsimp [u]; nlinarith only [hz,norm_nonneg z]
  have hbv:0≤b^2-v^2:=by dsimp [v]; nlinarith only [ha,norm_nonneg a]
  have hfactor:0≤2*(u*v+t)*(b^2-u^2)*(b^2-v^2):=by
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) ht) hbu
    · exact hbv
  have hsq:(b*‖z-a‖*(b^2+u*v))^2≤(b*(u+v)*‖(b:ℂ)^2-conj a*z‖)^2:=by
    have he:(u+v)^2*(b^4+u^2*v^2-2*b^2*t)-
        (u^2+v^2-2*t)*(b^2+u*v)^2=2*(u*v+t)*(b^2-u^2)*(b^2-v^2):=by ring
    have hn:0≤b^2*(2*(u*v+t)*(b^2-u^2)*(b^2-v^2)):=mul_nonneg (sq_nonneg b) hfactor
    simp only [mul_pow]
    rw [hza,hden]
    have he2:=congrArg (fun x:ℝ => b^2*x) he
    nlinarith only [he2,hn]
  have hlin: b*‖z-a‖*(b^2+u*v)≤b*(u+v)*‖(b:ℂ)^2-conj a*z‖:=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  exact (div_le_div_iff₀ hdn hbp).mpr hlin

theorem blaschke_factor_small_disk_bound (b s:ℝ) (hs:0≤s) (hb:s<b)
    (a z:ℂ) (ha:‖a‖≤s) (hz:‖z‖≤s) :
    b*‖z-a‖/‖(b:ℂ)^2-conj a*z‖≤2*s*b/(s^2+b^2) := by
  have hb0:0<b:=lt_of_le_of_lt hs hb
  apply (blaschke_factor_moduli_bound b hb0 a z (ha.trans_lt hb) (hz.trans_lt hb)).trans
  have hd:0<b^2+‖z‖*‖a‖:=by positivity
  have he:0<s^2+b^2:=by positivity
  apply (div_le_div_iff₀ hd he).mpr
  have hsa:s*‖a‖≤s^2:=by nlinarith only [mul_le_mul_of_nonneg_left ha hs]
  have hsz:s*‖z‖≤s^2:=by nlinarith only [mul_le_mul_of_nonneg_left hz hs]
  have h1:0≤(s-‖z‖)*(b^2-s*‖a‖):=mul_nonneg (sub_nonneg.mpr hz) (by nlinarith only [hsa,hs,hb])
  have h2:0≤(s-‖a‖)*(b^2-s*‖z‖):=mul_nonneg (sub_nonneg.mpr ha) (by nlinarith only [hsz,hs,hb])
  nlinarith only [mul_nonneg hb0.le h1,mul_nonneg hb0.le h2]

end EHP
