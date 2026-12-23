import Conjectures.CenterManuscripts.FujiiOriginalFailure.ExplicitFormulaBridge
import Conjectures.CenterManuscripts.FujiiOriginalFailure.VerticalDecay

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section

namespace Fujii

private abbrev betaCoeff (n : ℕ) : ℂ :=
  chi4 (n : ZMod 4) * (ArithmeticFunction.vonMangoldt n : ℂ)


def betaFarRightConstant : ℝ :=
  1 + ∑' n : ℕ, ‖LSeries.term betaCoeff (vertical (3 / 2) 0) n‖

theorem betaFarRightConstant_pos : 0 < betaFarRightConstant := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun _ => norm_nonneg _)

private theorem farRight_term_le {σ : ℝ} (hσ : 3 / 2 ≤ σ) (t : ℝ) (n : ℕ) :
    ‖LSeries.term betaCoeff (vertical σ t) n‖ ≤
      ‖LSeries.term betaCoeff (vertical (3 / 2) 0) n‖ * (2 : ℝ) ^ (-(σ - 3 / 2)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [betaCoeff, ArithmeticFunction.vonMangoldt_apply_one]
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hpos : 0 < (n : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hn
  have hneg : -(σ - 3 / 2) ≤ 0 := neg_nonpos.mpr (sub_nonneg.mpr hσ)
  simp only [LSeries.norm_term_eq, ite_eq_right hn0, vertical_re]
  calc
    ‖betaCoeff n‖ / (n : ℝ) ^ σ =
        (‖betaCoeff n‖ / (n : ℝ) ^ (3 / 2 : ℝ)) * (n : ℝ) ^ (-(σ - 3 / 2)) := by
      rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, div_div, ← Real.rpow_add hpos,
        show 3 / 2 + (σ - 3 / 2) = σ by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hn hneg)
      (div_nonneg (norm_nonneg _) (Real.rpow_nonneg hpos.le _))


theorem beta_logDeriv_farRight_decay {σ : ℝ} (hσ : 3 / 2 ≤ σ) (t : ℝ) :
    ‖logDeriv chi4.LFunction (vertical σ t)‖ ≤
      betaFarRightConstant * (2 : ℝ) ^ (-(σ - 3 / 2)) := by
  have hs : 1 < (vertical σ t).re := by rw [vertical_re]; linarith
  obtain ⟨hSeries, hValue⟩ := ExplicitFormulaBridge.chi4_vonMangoldt hs
  have hsum : Summable (LSeries.term betaCoeff (vertical σ t)) := hSeries
  have hbase : Summable (LSeries.term betaCoeff (vertical (3 / 2) 0)) :=
    (ExplicitFormulaBridge.chi4_vonMangoldt (s := vertical (3 / 2) 0) (by simp; norm_num)).1
  have hval : LSeries betaCoeff (vertical σ t) = -logDeriv chi4.LFunction (vertical σ t) := by
    simpa only [logDeriv_apply, neg_div] using hValue
  let q : ℝ := (2 : ℝ) ^ (-(σ - 3 / 2))
  calc
    ‖logDeriv chi4.LFunction (vertical σ t)‖ = ‖LSeries betaCoeff (vertical σ t)‖ := by
      rw [hval, norm_neg]
    _ ≤ ∑' n : ℕ, ‖LSeries.term betaCoeff (vertical σ t) n‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, ‖LSeries.term betaCoeff (vertical (3 / 2) 0) n‖ * q :=
      hsum.norm.tsum_le_tsum (farRight_term_le hσ t) (hbase.norm.mul_right q)
    _ = (∑' n : ℕ, ‖LSeries.term betaCoeff (vertical (3 / 2) 0) n‖) * q :=
      hbase.norm.tsum_mul_right q
    _ ≤ betaFarRightConstant * q :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg (by norm_num) _)


theorem beta_logDeriv_farRight_le {σ : ℝ} (hσ : 3 / 2 ≤ σ) (t : ℝ) :
    ‖logDeriv chi4.LFunction (vertical σ t)‖ ≤ betaFarRightConstant := by
  have hq : (2 : ℝ) ^ (-(σ - 3 / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (sub_nonneg.mpr hσ))
  exact (beta_logDeriv_farRight_decay hσ t).trans <| by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hq betaFarRightConstant_pos.le

end Fujii
