module

public import EHP.SampledSine
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped Real BigOperators

namespace EHP

theorem sampled_fourier_denominator_ne (k : ℕ) (hk : 0 < k) (q : ℤ) :
    (1 : ℝ)-4*(k : ℝ)^2*(q : ℝ)^2 ≠ 0 := by
  by_cases hq : q = 0
  · simp [hq]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : (1 : ℝ) ≤ (q : ℝ)^2 := by
    have hq' : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases hq' with hq' | hq'
    · have : (q : ℝ) ≤ -1 := by exact_mod_cast hq'
      nlinarith
    · have : (1 : ℝ) ≤ q := by exact_mod_cast hq'
      nlinarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ)^2 := by nlinarith
  have hprod : (1 : ℝ) ≤ (k : ℝ)^2*(q : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk2) (sq_nonneg (q : ℝ))]
  nlinarith

def sampledSineCircle (k : ℕ) (hk : 0 < k) : C(AddCircle Real.pi, ℂ) where
  toFun := ((sampledSine_periodic k hk).comp Complex.ofReal).lift
  continuous_toFun := continuous_coinduced_dom.mpr
    (Complex.continuous_ofReal.comp (continuous_sampledSine k))

@[simp] theorem sampledSineCircle_coe (k : ℕ) (hk : 0 < k) (v : ℝ) :
    sampledSineCircle k hk (v : AddCircle Real.pi) = (sampledSine k v : ℂ) := by
  rfl

theorem sampled_fourier_integral (k : ℕ) (hk : 0 < k) (q : ℤ) :
    (∫ v in (0 : ℝ)..Real.pi,
      Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*(sampledSine k v : ℂ)) =
      2/(1-4*(k : ℂ)^2*(q : ℂ)^2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hdenC : (1 : ℂ)-4*(k : ℂ)^2*(q : ℂ)^2 ≠ 0 := by
    exact_mod_cast sampled_fourier_denominator_ne k hk q
  have hsR : Real.sin (Real.pi/(2*(k : ℝ))) ≠ 0 := by
    intro hz
    have hpos := sampledSine_denominator_pos k hk
    rw [hz,mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hsC : Complex.sin ((Real.pi : ℂ)/(2*(k : ℂ))) ≠ 0 := by
    have hcast : (Real.sin (Real.pi/(2*(k : ℝ))) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsR
    simpa only [Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast] using hcast
  let D : ℂ := (k : ℂ)*Complex.sin ((Real.pi : ℂ)/(2*(k : ℂ)))
  have hD : D ≠ 0 := mul_ne_zero hkC hsC
  let A (z : ℂ) := (z-(Real.pi : ℂ)/2)/(k : ℂ)
  let H (z : ℂ) := ((k : ℂ)*Complex.sin (A z)-
      2*Complex.I*(k : ℂ)^2*(q : ℂ)*Complex.cos (A z))*
    Complex.exp (-2*Complex.I*(q : ℂ)*z)/(D*(1-4*(k : ℂ)^2*(q : ℂ)^2))
  let g (v : ℝ) := Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*Complex.cos (A v)/D
  have hd (z : ℂ) : HasDerivAt H
      (Complex.exp (-2*Complex.I*(q : ℂ)*z)*Complex.cos (A z)/D) z := by
    have hA : HasDerivAt A (1/(k : ℂ)) z :=
      ((hasDerivAt_id z).sub_const ((Real.pi : ℂ)/2)).div_const (k : ℂ)
    have hs := (Complex.hasDerivAt_sin (A z)).comp z hA
    have hc := (Complex.hasDerivAt_cos (A z)).comp z hA
    have he := (Complex.hasDerivAt_exp (-2*Complex.I*(q : ℂ)*z)).comp z
      ((hasDerivAt_id z).const_mul (-2*Complex.I*(q : ℂ)))
    have h := (((hs.const_mul (k : ℂ)).sub
      (hc.const_mul (2*Complex.I*(k : ℂ)^2*(q : ℂ)))).mul he).div_const
      (D*(1-4*(k : ℂ)^2*(q : ℂ)^2))
    convert h using 1
    · rfl
    · dsimp only [Function.comp_apply, Pi.sub_apply]
      apply (div_eq_div_iff hD (mul_ne_zero hD hdenC)).mpr
      field_simp [hkC]
      ring_nf
      simp [Complex.I_sq]
      ring
  have hi : IntervalIntegrable g volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    dsimp [g,A]
    fun_prop
  have hreplace : (∫ v in (0 : ℝ)..Real.pi,
      Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*(sampledSine k v : ℂ)) =
      ∫ v in (0 : ℝ)..Real.pi, g v := by
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [sampledSine_formula k hk v (by simpa only [uIcc_of_le Real.pi_pos.le] using hv)]
    dsimp [g,A,D]
    push_cast
    ring
  rw [hreplace, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => (hd (v : ℂ)).comp_ofReal) hi]
  have he : Complex.exp (-2*Complex.I*(q : ℂ)*(Real.pi : ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (-q) using 1
    push_cast
    congr 1
    ring
  dsimp [H,A]
  rw [he]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  rw [show ((Real.pi : ℂ)-(Real.pi : ℂ)/2)/(k : ℂ) =
      (Real.pi : ℂ)/(2*(k : ℂ)) by ring,
    show ((0 : ℂ)-(Real.pi : ℂ)/2)/(k : ℂ) =
      -((Real.pi : ℂ)/(2*(k : ℂ))) by ring,
    Complex.sin_neg, Complex.cos_neg]
  dsimp [D]
  rw [← sub_div]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hkC hsC) hdenC) hdenC).mpr
  ring

end EHP
