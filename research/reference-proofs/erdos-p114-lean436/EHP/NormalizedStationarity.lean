module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Complex Metric Set Filter
open scoped Topology

namespace EHP

/-- A radial normalization with zero first derivative does not change
the stationarity of the real part of a holomorphic function. -/
theorem derivative_zero_of_normalized_re_max (f : ℂ → ℂ) (d : ℂ)
    (x R : ℝ) (hR : 0<R) (hd : HasDerivAt f d 0)
    (hmax : ∀ β:ℂ, ‖β‖<R →
      (1-‖β‖^2)^x*(f β).re≤(f 0).re) : d=0 := by
  have hscale : HasDerivAt (fun t:ℝ=>(1-t^2)^x) 0 0 := by
    have hh := ((hasDerivAt_pow 2 (0:ℝ)).const_sub 1).rpow_const
      (p:=x) (Or.inl (by norm_num))
    simpa using hh
  have hdir (a:ℂ) (ha:‖a‖=1) : (d*a).re=0 := by
    have hd' : HasDerivAt (fun z:ℂ=>f (a*z)) (d*a) 0 := by
      have hdf : HasDerivAt f d (a*(0:ℂ)) := by simpa using hd
      simpa using! hdf.comp 0 ((hasDerivAt_id (0:ℂ)).const_mul a)
    have hdreal : HasDerivAt (fun t:ℝ=>(f (a*(t:ℂ))).re) (d*a).re 0 := by
      exact hd'.real_of_complex
    have H : HasDerivAt (fun t:ℝ=>(1-t^2)^x*(f (a*(t:ℂ))).re) (d*a).re 0 := by
      simpa using! hscale.mul hdreal
    have hm : IsLocalMax (fun t:ℝ=>(1-t^2)^x*(f (a*(t:ℂ))).re) 0 := by
      filter_upwards [ball_mem_nhds (0:ℝ) hR] with t ht
      have hn : ‖a*(t:ℂ)‖=|t| := by
        rw [norm_mul,ha,one_mul,Complex.norm_real,Real.norm_eq_abs]
      have hlt : ‖a*(t:ℂ)‖<R := by
        rw [hn]
        simpa only [mem_ball,Real.dist_eq,sub_zero] using ht
      have hh := hmax (a*(t:ℂ)) hlt
      simpa only [hn,sq_abs,ofReal_zero,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),
        sub_zero,Real.one_rpow,one_mul] using hh
    exact hm.hasDerivAt_eq_zero H
  apply Complex.ext
  · simpa using hdir 1 norm_one
  · have hh := hdir I norm_I
    simpa using hh

end EHP
