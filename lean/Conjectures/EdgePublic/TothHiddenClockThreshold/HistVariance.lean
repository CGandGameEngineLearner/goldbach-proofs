import Mathlib
import Conjectures.EdgePublic.TothHiddenClockThreshold.HistDoubleMoment
import Conjectures.EdgePublic.TothHiddenClockThreshold.HistCenter

/-
Adapted from WindowCouplingQ31.lean by overmanou, Goldbach Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d7fe2572877fd86179f6aa395225273a0256fbf7/lean/Conjectures/EdgePublic/TothEarlyWindowSharpCovariance
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Changes: Use the paired second moment at doubled clock speed and center
at either mean to obtain the absolute variance error.
-/
namespace History726

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowGoodEventQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SegmentSwapRanks
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingQ31
noncomputable section

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance

theorem var_approx {d : ℕ} (hd : 3 ≤ d) :
    ∃ b_0 : ℝ, β₀_Q5 d + 1 ≤ b_0 ∧ ∀ {M : ℝ}, b_0 < M →
      ∃ C_Q31 c_lam_lo : ℝ, ∃ N_Q31 : ℕ, 0 < C_Q31 ∧ 0 < c_lam_lo ∧ c_lam_lo ≤ 1 ∧
        ∀ (l : ℕ) (a t : ℝ), N_Q31 ≤ l → b_0 ≤ a → a ≤ t → t ≤ M →
          let k := k_param d l
          let lam := lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a
          let η := eta_L d l a
          let u := (d : ℝ) * (V d l : ℝ) * (t - a)
          16 ≤ k ∧ c_lam_lo ≤ lam ∧ lam ≤ 1 ∧ (1 / 4 : ℝ) ≤ η ∧ η ≤ 1 ∧
          1 / Real.sqrt (k : ℝ) ≤ C_Q31 * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) ∧
          Real.sqrt (k : ℝ) ≤ (Z_fn (V d l : ℝ)) ^ (chi_exp d) ∧
          ∀ g : (ℕ → ℝ) → ℝ, bl g →
            |var d l a t g - covK k (lam * (u + u)) η g| ≤
              C_Q31 * (1 + u) * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := by
  obtain ⟨b_0, hb_0, hall⟩ := exists_window_params_spec hd
  refine ⟨b_0, hb_0, ?_⟩
  intro M hM
  obtain ⟨C_p, c_lam_lo, N_p, hCp_pos, hclam_pos, hclam_le1, hspec⟩ := hall hM
  refine ⟨max C_p ((96 * C_p + 108) * C_p), c_lam_lo, N_p,
    lt_of_lt_of_le hCp_pos (le_max_left _ _), hclam_pos, hclam_le1, ?_⟩
  intro l a t hl ha_lo hat ht_hi k lam η u
  have spec := hspec l a hl ha_lo (hat.trans ht_hi)
  have ha0 : 0 ≤ a := by linarith [sixteen_le_β₀_Q5 d]
  have hV_pos : 0 < V d l := V_pos d l
  have hta : 0 ≤ t - a := by linarith
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hk1 : 1 ≤ k := by have := spec.hk_ge16; omega
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)
  have hZV_pos : 0 < Z_fn (V d l : ℝ) := Z_fn_pos (Nat.cast_nonneg _)
  refine ⟨spec.hk_ge16, spec.hlam_lo, spec.hlam_hi, spec.heta_lo, spec.heta_hi,
    spec.hinv_sqrt_k.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hZV_pos.le _)),
    spec.hsqrt_k_le, ?_⟩
  intro g hg

  have hc : |var d l a t g - covK k (lam * (u+u)) η g| ≤
      (96 * C_p + 108) * (1 + u) / Real.sqrt (k : ℝ) := by
    have hh := center_compare (l := l) hd ha0 hat hk1 (lam * (u+u)) η
      ((24 * C_p + 27) * (1 + u) / Real.sqrt (k : ℝ))
      (fun f hf => double_moment hd ha0 hat spec hCp_pos.le f hf) g hg
    exact hh.trans_eq (by ring)
  calc
    |var d l a t g - covK k (lam * (u+u)) η g|
      ≤ (96 * C_p + 108) * (1 + u) * (1 / Real.sqrt (k : ℝ)) := by
        simpa [div_eq_mul_inv] using hc
    _ ≤ (96 * C_p + 108) * (1 + u) * (C_p * (Z_fn (V d l : ℝ)) ^ (-chi_exp d)) :=
        mul_le_mul_of_nonneg_left spec.hinv_sqrt_k (by positivity)
    _ = ((96 * C_p + 108) * C_p) * (1 + u) * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := by ring
    _ ≤ max C_p ((96 * C_p + 108) * C_p) * (1 + u) * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hZV_pos.le _)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

end
end History726
