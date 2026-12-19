import Conjectures.Goldbach.F8Direct.GmZcGroup09

namespace F8Direct.HighGammaPhase
open Complex Real MeasureTheory Set
open Conjectures.Goldbach.GmDirichletZeroCountAux
open DirichletGammaPhaseOdd
open scoped Interval
noncomputable section

theorem odd_gamma_phase_error_high {T : ℝ} (hT : 4 ≤ T) :
    |(2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi +
      (1 / Real.pi) *
        ∫ σ in (1 / 2 : ℝ)..(3 / 2), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im) -
      (T / Real.pi) * Real.log (T / (2 * Real.exp 1))| ≤ 61/100 := by
  have hT0 : 0 < T := by linarith
  have hp : 0 < Real.pi := Real.pi_pos
  have hp314 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hgp := TernaryGoldbach.RSBounds.BacklundGammaPhase.gamma_phase_remainder_bound hT0
  have hmain_eq : 2 * (T / 2 * Real.log (T / 2) - T / 2 - Real.pi / 8) / Real.pi =
      (T / Real.pi) * Real.log (T / (2 * Real.exp 1)) - 1 / 4 := by
    have hlog : Real.log (T / (2 * Real.exp 1)) = Real.log (T / 2) - 1 := by
      rw [show T / (2 * Real.exp 1) = (T / 2) / Real.exp 1 by ring,
        Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    rw [hlog]
    field_simp [hp.ne']
    ring
  have hmain_rem : |2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi -
      ((T / Real.pi) * Real.log (T / (2 * Real.exp 1)) - 1 / 4)| ≤ 1 / (2 * Real.pi * T) := by
    have he : 2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi -
        ((T / Real.pi) * Real.log (T / (2 * Real.exp 1)) - 1 / 4) =
        (2 / Real.pi) *
          (TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T -
            T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8) := by
      rw [← hmain_eq]
      ring
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
    refine (mul_le_mul_of_nonneg_left hgp (by positivity)).trans_eq ?_
    ring
  let I_odd : ℝ :=
    (1 / Real.pi) * ∫ σ in (1 / 2 : ℝ)..(3 / 2), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im
  have hcont : ContinuousOn (fun σ : ℝ => (Complex.digamma (((σ : ℂ) + T * I) / 2)).im)
      (Set.Icc (1 / 2) (3 / 2)) := by
    have hline : Continuous (fun σ : ℝ => ((σ : ℂ) + T * I) / 2) :=
      (Complex.continuous_ofReal.add continuous_const).div_const 2
    have hmem : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        ((σ : ℂ) + T * I) / 2 ∈ GammaSolution.rightHalfPlane := by
      intro σ hσ
      rw [GammaSolution.mem_rightHalfPlane_iff, Complex.div_ofNat_re, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      linarith [hσ.1]
    exact Complex.continuous_im.comp_continuousOn
      (GammaSolution.analyticOnNhd_digamma.continuousOn.comp hline.continuousOn hmem)
  have hint_nonneg : 0 ≤ I_odd := by
    dsimp [I_odd]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun σ hσ => ?_)
    exact im_digamma_nonneg (by simp [Complex.div_ofNat_re]; linarith [hσ.1])
      (by simp [Complex.div_ofNat_im]; linarith)
  have hint_upper : I_odd ≤ 1/2 + 1/Real.pi := by
    dsimp [I_odd]
    have hi : ∫ σ in (1 / 2 : ℝ)..(3 / 2), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im ≤
        ∫ _σ in (1 / 2 : ℝ)..(3 / 2), (Real.pi / 2 + 1 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hcont.intervalIntegrable_of_Icc (by norm_num))
        (continuousOn_const.intervalIntegrable_of_Icc (by norm_num))
        fun σ hσ => digamma_im_upper_high hσ.1 hσ.2 hT
    rw [intervalIntegral.integral_const, smul_eq_mul, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, one_mul] at hi
    calc (1 / Real.pi) * ∫ σ in (1 / 2 : ℝ)..(3 / 2), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im
        ≤ (1 / Real.pi) * (Real.pi / 2 + 1) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 1 / 2 + 1 / Real.pi := by field_simp [hp.ne']
  have hsplit : (2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi + I_odd) -
      (T / Real.pi) * Real.log (T / (2 * Real.exp 1)) =
      (2 * TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T / Real.pi -
        ((T / Real.pi) * Real.log (T / (2 * Real.exp 1)) - 1 / 4)) + (I_odd - 1 / 4) := by ring
  rw [show (1 / Real.pi) * ∫ σ in (1 / 2 : ℝ)..(3 / 2), (Complex.digamma (((σ : ℂ) + T * I) / 2)).im = I_odd from rfl,
    hsplit]
  refine (abs_add_le _ _).trans ?_
  have hrem : 1 / (2 * Real.pi * T) ≤ 1 / (8 * 3.14) := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  have hpi_ub : 1 / Real.pi ≤ 1 / (3.14 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hp314.le
  have hIabs : |I_odd - 1 / 4| ≤ 1 / 4 + 1 / (3.14 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  linarith [hmain_rem, hrem, hIabs]


end
end F8Direct.HighGammaPhase
