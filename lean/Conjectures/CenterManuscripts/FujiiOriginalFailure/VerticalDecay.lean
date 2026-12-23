import Conjectures.CenterManuscripts.FujiiOriginalFailure.GammaBranch
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory Set
namespace Fujii

theorem norm_Gamma_le_real {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-t)).le,
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp

def vertical (σ t : ℝ) : ℂ := σ + t * I
@[simp] theorem vertical_re (σ t : ℝ) : (vertical σ t).re = σ := by simp [vertical]
@[simp] theorem vertical_im (σ t : ℝ) : (vertical σ t).im = t := by simp [vertical]

theorem gamma_vertical_decay {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (n : ℕ) (t : ℝ) :
    (1+|t|)^n * ‖Complex.Gamma (vertical σ t / a)‖ ≤
      (a/σ + a)^n * Real.Gamma (σ/a + n) := by
  let z : ℂ := vertical σ t / a
  have hre (j : ℕ) : (z+j).re = σ/a+j := by simp [z]
  have him (j : ℕ) : (z+j).im = t/a := by simp [z]
  have hp (j : ℕ) : 0 < (z+j).re := by rw [hre]; positivity
  have hfactor (j : ℕ) : 1+|t| ≤ (a/σ+a)*‖z+j‖ := by
    have hs : σ/a ≤ ‖z+j‖ := by
      have h := Complex.re_le_norm (z+j); rw [hre] at h; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hi := Complex.abs_im_le_norm (z+j)
    rw [him, abs_div, abs_of_pos ha] at hi
    have h1 : 1 ≤ a/σ * ‖z+j‖ := by
      calc 1 = a/σ*(σ/a) := by field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left hs (div_pos ha hσ).le
    have h2 := (div_le_iff₀ ha).mp hi
    rw [add_mul]; linarith
  have hrec (j : ℕ) : (1+|t|)^j * ‖Complex.Gamma z‖ ≤ (a/σ+a)^j * ‖Complex.Gamma (z+j)‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (fun h => by simpa [h] using hp j), norm_mul,
        pow_succ, pow_succ]
      calc _ = ((1+|t|)^j * ‖Complex.Gamma z‖) * (1+|t|) := by ring
           _ ≤ _ := mul_le_mul ih (hfactor j) (by positivity) (by positivity)
           _ = _ := by ring
  refine (hrec n).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [hre] using norm_Gamma_le_real (hp n)


theorem norm_mellinSymbol {a : ℝ} (ha : 0 < a) (r : ℝ) {s : ℂ} (hs : 0 < s.re) :
    ‖mellinSymbol a r s‖ = (‖Complex.Gamma (s/a)‖ / a) ^ r := by
  have hz : s/(a:ℂ) ∈ rightHalfPlane := by change 0 < (s/(a:ℂ)).re; simpa using div_pos hs ha
  have hx : 0 < ‖Complex.Gamma (s/a)‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz)
  have hlog : (logGamma (s/a)).re = Real.log ‖Complex.Gamma (s/a)‖ := by
    rw [← exp_logGamma hz, Complex.norm_exp, Real.log_exp]
  rw [mellinSymbol, Complex.norm_exp, Real.rpow_def_of_pos (div_pos hx ha), Real.log_div hx.ne' ha.ne']
  simp [hlog, mul_comm]

def verticalConstant (a σ r : ℝ) (n : ℕ) : ℝ := ((a/σ+a)^n * Real.Gamma (σ/a+n) / a)^r

theorem mellinSymbol_decay {a σ r : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hr : 0 < r) (n : ℕ) (t : ℝ) :
    ‖mellinSymbol a r (vertical σ t)‖ ≤ verticalConstant a σ r n * (1+|t|)^(-((n:ℝ)*r)) := by
  have hx : 0 < 1+|t| := by positivity
  have hb := gamma_vertical_decay ha hσ n t
  have hnorm : 0 ≤ ‖Complex.Gamma (vertical σ t / a)‖ := norm_nonneg _
  have hp : (1+|t|)^n * (‖Complex.Gamma (vertical σ t / a)‖/a) ≤
      (a/σ+a)^n * Real.Gamma (σ/a+n)/a := by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hb ha.le
  have h := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hx.le _) (div_nonneg hnorm ha.le)) hp hr.le
  rw [Real.mul_rpow (pow_nonneg hx.le _) (div_nonneg hnorm ha.le), ← Real.rpow_natCast (1+|t|), ← Real.rpow_mul hx.le] at h
  rw [norm_mellinSymbol ha r (by simpa), Real.rpow_neg hx.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mpr
  simpa only [mul_comm, verticalConstant] using h

theorem mellinSymbol_verticalIntegrable {a r σ : ℝ} (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ) :
    Complex.VerticalIntegrable (mellinSymbol a r) σ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2/r)
  have hexp : 2 < (n:ℝ)*r := (div_lt_iff₀ hr).mp hn
  have hcont : Continuous (fun t => mellinSymbol a r (vertical σ t)) :=
    (analyticOnNhd_mellinSymbol ha r).continuousOn.comp_continuous (by unfold vertical; fun_prop) (fun t => by simpa [rightHalfPlane])
  have hint : Integrable (fun t : ℝ => (1+‖t‖)^(-(n*r:ℝ))) := integrable_one_add_norm (by simpa using (show 1 < (n:ℝ)*r by linarith))
  exact (hint.const_mul (verticalConstant a σ r n)).mono' hcont.aestronglyMeasurable (.of_forall fun t => mellinSymbol_decay ha hσ hr n t)

end Fujii
