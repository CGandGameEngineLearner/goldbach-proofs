import Conjectures.Bsd.ShaFinitenessNumberField.Part016
import Conjectures.Bsd.ShaFinitenessNumberField.Part012
-- SPDX-License-Identifier: Apache-2.0

-- Timings
section
/- SPDX-License-Identifier: Apache-2.0
Scale comparison for both localization estimates on the formal factor. -/
noncomputable section
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2.Jets (formalTauV)
namespace OAI.NumberTheory.RFS.Arch
variable (u : ParamV) {s : ℝ} {n j k : ℕ}

set_option maxRecDepth 16000 in
lemma width_posV (hs : 0 < s) : 0 < widthV u s := by
  unfold widthV
  have h := u.L_pos
  positivity

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
lemma tau_lowerV (hs : 0 < s)
    (hl : n * (s * u.P ^ Param.C / (u.D : ℝ) ^ 2) ≤ (j : ℝ)) :
    (n : ℝ) * (10 * widthV u s) ≤ formalTauV u j := by
  have hp := u.P_pos
  have hD : (0 : ℝ) < u.D := by exact_mod_cast u.D_pos
  have hL := u.L_pos
  have h := mul_le_mul_of_nonneg_right hl (sq_nonneg (u.D:ℝ))
  rw [mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hD.ne')] at h
  change (n : ℝ) * (10 * (s * u.L^2000)) ≤ (j : ℝ) * (u.D : ℝ)^2 * u.L^3000 / u.P^Param.C
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (pow_nonneg hL.le 3000))
  calc
    _ = n * (s * u.P^Param.C) * (10 * u.L^2000) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (u.coefLN (by decide) (by norm_num)) (by positivity)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
lemma tau_probeV (hs : 0 < s)
    (hl : n * (s * u.P ^ Param.C / (u.D : ℝ) ^ 2) ≤ (j : ℝ))
    (ht : (k : ℝ) ≤ 2 * (n * (s * u.L^2))) :
    (k : ℝ) ≤ formalTauV u j := by
  refine ht.trans (le_trans ?_ (tau_lowerV u hs hl))
  have hL := u.L_pos
  have e : u.L^2 ≤ u.L^2000 := pow_le_pow_right₀ u.L0 (by decide)
  rw [widthV, mul_left_comm (2 : ℝ)]
  have h' : (2 : ℝ) ≤ 10 := by norm_num
  gcongr

end OAI.NumberTheory.RFS.Arch
end
end
