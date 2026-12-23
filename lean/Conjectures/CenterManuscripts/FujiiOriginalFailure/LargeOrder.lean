import Conjectures.CenterManuscripts.FujiiOriginalFailure.PhaseRecurrence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Set Filter
open scoped Topology
namespace Fujii


theorem norm_Gamma_lt_real {z : ℂ} (hz : 0 < z.re) (hi : z.im ≠ 0) :
    ‖Complex.Gamma z‖ < Real.Gamma z.re := by
  have hgne := Complex.Gamma_ne_zero_of_re_pos hz
  have hzn : z ≠ 0 := fun h ↦ hi (by simp [h])
  have hnorm : z.re < ‖z‖ := by
    have he := Complex.sq_norm_sub_sq_re z
    by_contra! h
    nlinarith only [he, sq_pos_of_ne_zero hi, mul_self_le_mul_self (norm_nonneg z) h]
  have hb := norm_Gamma_le_real (z := z + 1) (by simp; linarith)
  rw [Complex.Gamma_add_one z hzn, norm_mul, Complex.add_re, Complex.one_re,
    Real.Gamma_add_one hz.ne'] at hb
  exact lt_of_mul_lt_mul_left ((mul_lt_mul_of_pos_right hnorm (norm_pos_iff.mpr hgne)).trans_le hb) hz.le


def gammaRatio (a σ t : ℝ) : ℝ := ‖Complex.Gamma (vertical σ t / a)‖ / Real.Gamma (σ/a)

lemma gammaRatio_pos {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (t : ℝ) : 0 < gammaRatio a σ t := by
  have h : 0 < (vertical σ t / a).re := by simpa using div_pos hσ ha
  exact div_pos (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos h)) (Real.Gamma_pos_of_pos (div_pos hσ ha))

lemma gammaRatio_lt_one {a σ t : ℝ} (ha : 0 < a) (hσ : 0 < σ) (ht : t ≠ 0) : gammaRatio a σ t < 1 := by
  apply (div_lt_one (Real.Gamma_pos_of_pos (div_pos hσ ha))).mpr
  simpa using norm_Gamma_lt_real (z := vertical σ t / a) (by simpa using div_pos hσ ha)
    (by simpa using div_ne_zero ht ha.ne')

lemma symbol_axis_re {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (r : ℝ) :
    (mellinSymbol a r σ).re = (Real.Gamma (σ/a) / a) ^ r := by
  rw [mellinSymbol_real ha hσ r, Complex.ofReal_re]

lemma symbol_axis_re_pos {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (r : ℝ) :
    0 < (mellinSymbol a r σ).re := by
  rw [symbol_axis_re ha hσ]
  exact Real.rpow_pos_of_pos (div_pos (Real.Gamma_pos_of_pos (div_pos hσ ha)) ha) r

lemma norm_symbol_div_center {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (r t : ℝ) :
    ‖mellinSymbol a r (vertical σ t)‖ / (mellinSymbol a r σ).re = (gammaRatio a σ t)^r := by
  rw [norm_mellinSymbol ha r (by simpa), symbol_axis_re ha hσ r, gammaRatio,
    ← Real.div_rpow (div_nonneg (norm_nonneg _) ha.le) (div_nonneg (Real.Gamma_pos_of_pos (div_pos hσ ha)).le ha.le),
    div_div_div_cancel_right₀ ha.ne']


def nonconstantAmplitude (a r σ : ℝ) : ℝ :=
  ∑' ρ : StripZero, if ρ.val.im = 0 then 0 else (zeroMultiplicity ρ : ℝ) * (gammaRatio a σ ρ.val.im)^r

private lemma normalizedNorm_summable (hRH : RH4) {a σ r : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (hr : 0 < r) :
    Summable fun ρ : StripZero ↦ (zeroMultiplicity ρ : ℝ) * (gammaRatio a σ ρ.val.im)^r := by
  have hb := (betaZero_symbol_norm_summable hRH ha hr hσ).mul_right (mellinSymbol a r σ).re⁻¹
  apply hb.congr
  intro ρ
  rw [← norm_symbol_div_center ha hσ r, div_eq_mul_inv, mul_assoc]

private lemma nonconstantNorm_summable (hRH : RH4) {a σ r : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (hr : 0 < r) :
    Summable fun ρ : StripZero ↦ if ρ.val.im = 0 then 0 else (zeroMultiplicity ρ : ℝ) * (gammaRatio a σ ρ.val.im)^r := by
  apply (normalizedNorm_summable hRH ha hσ hr).of_nonneg_of_le
  · intro ρ; split_ifs <;> positivity [gammaRatio_pos ha hσ ρ.val.im]
  · intro ρ; split_ifs <;> first | exact le_rfl | exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (gammaRatio_pos ha hσ _).le _)


theorem nonconstantAmplitude_tendsto_zero (hRH : RH4) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    Tendsto (fun r ↦ nonconstantAmplitude a r σ) atTop (𝓝 0) := by
  let f (r : ℝ) (ρ : StripZero) : ℝ := if ρ.val.im = 0 then 0 else
    (zeroMultiplicity ρ : ℝ) * (gammaRatio a σ ρ.val.im)^r
  have hsum := nonconstantNorm_summable hRH ha hσ (r:=1) one_pos
  have hlim (ρ : StripZero) : Tendsto (fun r ↦ f r ρ) atTop (𝓝 0) := by
    by_cases hz : ρ.val.im = 0
    · simp [f,hz]
    · have h := tendsto_rpow_atTop_of_base_lt_one (gammaRatio a σ ρ.val.im)
          ((by norm_num : (-1 : ℝ) < 0).trans (gammaRatio_pos ha hσ _)) (gammaRatio_lt_one ha hσ hz)
      simpa [f,hz] using h.const_mul (zeroMultiplicity ρ : ℝ)
  have hbound : ∀ᶠ r : ℝ in atTop, ∀ ρ, ‖f r ρ‖ ≤ f 1 ρ := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr ρ
    dsimp [f]
    split_ifs with hz
    · simp
    · rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (gammaRatio_pos ha hσ _).le _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (gammaRatio_pos ha hσ _) (gammaRatio_lt_one ha hσ hz).le hr) (Nat.cast_nonneg _)
  simpa [nonconstantAmplitude, f] using tendsto_tsum_of_dominated_convergence (f:=f) (g:=fun _ ↦ (0:ℝ)) hsum hlim hbound


theorem neg_zeroWave_re_le_amplitude (hRH : RH4) {a σ r : ℝ} (ha : 0 < a)
    (hσ : 0 < σ) (hr : 0 < r) (y : ℝ) :
    -(zeroWave a r σ y).re ≤ (mellinSymbol a r σ).re * nonconstantAmplitude a r σ := by
  let m := (mellinSymbol a r σ).re
  have hm : 0 < m := symbol_axis_re_pos ha hσ r
  let term (ρ : StripZero) := (zeroMultiplicity ρ : ℂ) * mellinSymbol a r (vertical σ ρ.val.im) *
    Complex.exp (I * (ρ.val.im : ℂ) * (y : ℂ))
  let amp (ρ : StripZero) : ℝ := if ρ.val.im = 0 then 0 else
    (zeroMultiplicity ρ : ℝ) * (gammaRatio a σ ρ.val.im)^r
  have hn (ρ : StripZero) : ‖term ρ‖ = (zeroMultiplicity ρ : ℝ) * ‖mellinSymbol a r (vertical σ ρ.val.im)‖ := by
    simp only [term,norm_mul,Complex.norm_natCast,norm_zeroPhase,mul_one]
  have hterm : Summable term := ((betaZero_symbol_norm_summable hRH ha hr hσ).congr fun ρ ↦ (hn ρ).symm).of_norm
  have hbound (ρ : StripZero) : -(term ρ).re ≤ m * amp ρ := by
    by_cases hz : ρ.val.im = 0
    · have he : term ρ = (zeroMultiplicity ρ : ℂ) * mellinSymbol a r σ := by simp [term,hz,vertical]
      simp only [amp,hz,ite_true,mul_zero,he,neg_nonpos]
      simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] using mul_nonneg (Nat.cast_nonneg (α:=ℝ) (zeroMultiplicity ρ)) hm.le
    · have hratio := (div_eq_iff hm.ne').mp (norm_symbol_div_center ha hσ r ρ.val.im)
      calc
        -(term ρ).re ≤ ‖term ρ‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
        _ = m * amp ρ := by rw [hn, hratio]; simp only [amp,hz,ite_false,m]; ring
  change -(∑' ρ, term ρ).re ≤ m * ∑' ρ, amp ρ
  rw [Complex.re_tsum hterm, ← tsum_neg, ← tsum_mul_left]
  exact (Complex.reCLM.hasSum hterm.hasSum).summable.neg.tsum_le_tsum hbound ((nonconstantNorm_summable hRH ha hσ hr).mul_left m)



theorem spectralRaceValue_largeOrder (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r : ℝ in atTop, ∀ y : ℝ, spectralRaceValue a r y ≤ -(mellinSymbol a r (1/2)).re / 4 := by
  have hc : 0 < (1/2 : ℝ) := by norm_num
  have cast_c : ((1/2 : ℝ) : ℂ) = 1/2 := by norm_num
  filter_upwards [(nonconstantAmplitude_tendsto_zero hRH ha hc).eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4), eventually_gt_atTop (0:ℝ)] with r hmass hr y
  have hm := symbol_axis_re_pos ha hc r
  have hb := neg_zeroWave_re_le_amplitude hRH ha hc hr y
  rw [cast_c] at hb hm
  have hgap := mul_le_mul_of_nonneg_left hmass.le hm.le
  simp only [spectralRaceValue,Complex.sub_re,Complex.div_ofNat_re,Complex.neg_re]
  linarith only [hb,hgap]

end Fujii
