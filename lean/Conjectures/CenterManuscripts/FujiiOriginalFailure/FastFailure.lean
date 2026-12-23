import Conjectures.CenterManuscripts.FujiiOriginalFailure.Converse
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFive
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SpectralConsequences
import Conjectures.CenterManuscripts.FujiiOriginalFailure.MellinKernel

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

open Filter
open scoped Topology

namespace FujiiPort
open Fujii

private theorem frac_eq_exp {X : ℝ} (hX : 0 < X) :
    fractionalRace 45 1 X = expRace 45 X := by
  unfold fractionalRace expRace race
  apply tsum_congr
  intro n
  cases n with
  | zero => simp [primeCoeff]
  | succ n =>
    dsimp only
    have hx : 0 < ((n+1 : ℕ) : ℝ) / X := div_pos (by positivity) hX
    rw [inverseKernel, mellinInv_symbol_one (by norm_num) one_pos hx, Complex.ofReal_re]

private theorem positive_wave (hRH : RH4) :
    0 < spectralRaceValue 45 1 (Real.log SharpnessFortyFive.X) := by
  have ha : (0 : ℝ) < 45 := by norm_num
  have hb : EffectiveAssembly.squareMean 45 = (mellinSymbol 45 1 (1 / 2)).re / 2 := by
    have haxis := symbol_axis_re ha (by norm_num : (0 : ℝ) < 1 / 2) 1
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Real.rpow_one] at haxis
    rw [EffectiveAssembly.squareMean_eq_gamma_div ha, haxis]
    simp only [div_div, mul_comm (45 : ℝ) 2]
  have h := SharpnessFortyFive.positive_spectral_witness hRH
  rw [hb, SharpnessFortyFive.oscillation_eq_neg_wave hRH] at h
  simp only [spectralRaceValue, Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re]
  linarith only [h]

theorem expRace45_atBot_fails : ¬ Tendsto (expRace 45) atTop atBot := by
  intro h
  have ha : (0 : ℝ) < 45 := by norm_num
  have hu := tendsto_atBot.1 h 0
  have hRH := Fujii.IntroProgress.RH4_of_expRace_eventually_le ha hu
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hu
  obtain ⟨X, hX, hh⟩ :=
    fractionalRace_unbounded_above hRH ha one_pos (positive_wave hRH) (max 0 X₀) 0
  rw [frac_eq_exp ((le_max_left _ _).trans_lt hX)] at hh
  exact (not_lt_of_ge (hX₀ _ ((le_max_right _ _).trans hX.le))) hh

end FujiiPort
