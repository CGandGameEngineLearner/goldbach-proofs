import Conjectures.CenterManuscripts.FujiiOriginalFailure.Basic

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory Set
namespace Fujii

private theorem baseMellin {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ => (Real.exp (-t) : ℂ)) s = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs]
  simp [mellin, Complex.GammaIntegral, smul_eq_mul, Complex.ofReal_exp, mul_comm]

theorem expKernel_mellin {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t => (expKernel a t : ℂ)) s = Complex.Gamma (s / a) / a := by
  have hp : 0 < (s / (a : ℂ)).re := by simpa using div_pos hs ha
  change mellin (fun t => (fun u : ℝ => (Real.exp (-u) : ℂ)) (t ^ a)) s = _
  rw [mellin_comp_rpow (fun u : ℝ => (Real.exp (-u) : ℂ)) s a, baseMellin hp, abs_of_pos ha]
  simp [Complex.real_smul, div_eq_inv_mul]

theorem expKernel_mellinConvergent {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t => (expKernel a t : ℂ)) s := by
  change MellinConvergent (fun t => (fun u : ℝ => (Real.exp (-u) : ℂ)) (t ^ a)) s
  apply (MellinConvergent.comp_rpow (f := fun u : ℝ => (Real.exp (-u) : ℂ)) (s := s) ha.ne').mpr
  have hp : 0 < (s / (a : ℂ)).re := by simpa using div_pos hs ha
  simpa [MellinConvergent, smul_eq_mul, Complex.ofReal_exp, mul_comm] using
    Complex.GammaIntegral_convergent hp

end Fujii
