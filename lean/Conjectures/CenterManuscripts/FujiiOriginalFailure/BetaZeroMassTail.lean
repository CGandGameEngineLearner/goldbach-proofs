import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaZeroMassDerivative
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Fujii.BetaMassCalc

def logQuot (t : ℝ) := Real.log t / t

lemma logQuot_hasDeriv {t : ℝ} (ht : 0 < t) : HasDerivAt logQuot (kernel t) t := by
  convert (Real.hasDerivAt_log ht.ne').div (hasDerivAt_id t) ht.ne' using 1
  all_goals first | rfl | simp [kernel,id_eq,ht.ne']

private lemma logQuot_tendsto : Tendsto logQuot atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

private def w (t : ℝ) := -kernel t

private lemma w_eq (t : ℝ) : w t = (Real.log t - 1) / t^2 := by simp only [w,kernel]; ring

private lemma log_two_le {t : ℝ} (ht : 17 ≤ t) : 2 ≤ Real.log t := by
  have he : Real.exp 2 ≤ 17 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1,
      mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_d9.le]
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (he.trans ht)

private lemma w_nonneg {t : ℝ} (ht : 17 ≤ t) : 0 ≤ w t := by
  rw [w_eq]
  exact div_nonneg (by linarith only [log_two_le ht]) (sq_nonneg t)

private lemma w_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt w ((3-2*Real.log t)/t^3) t := by
  rw [funext w_eq]
  convert ((Real.hasDerivAt_log ht.ne').sub_const 1).div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 ht.ne') using 1
  all_goals first | rfl | (simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp; ring)

private lemma w_antitone : AntitoneOn w (Ici (17:ℝ)) := by
  have hd {t : ℝ} (ht : 17 ≤ t) := w_deriv (t:=t) (by linarith : 0 < t)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ (3-2*Real.log t)/t^3) (convex_Ici _)
  · exact fun t ht ↦ (hd ht).continuousAt.continuousWithinAt
  · exact fun t ht ↦ (hd (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have hlow : 17 ≤ t := interior_subset ht
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [log_two_le hlow])
      (pow_nonneg (by linarith only [hlow]) _)

private lemma kernel_int_tail : IntegrableOn kernel (Ioi (17:ℝ)) := by
  apply integrableOn_Ioi_deriv_of_nonpos' (g:=logQuot) (l:=0) _ _ logQuot_tendsto
  · exact fun t ht ↦ logQuot_hasDeriv (lt_of_lt_of_le (by norm_num : (0:ℝ)<17) ht)
  · exact fun t ht ↦ neg_nonneg.mp (w_nonneg ht.out.le)

private lemma w_integral : (∫ t in Ioi (17:ℝ), w t) = logQuot 17 := by
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (f := logQuot) (f' := kernel)
    (fun t (ht : t ∈ Ici (17:ℝ)) ↦ logQuot_hasDeriv (lt_of_lt_of_le (by norm_num : (0:ℝ)<17) ht))
    kernel_int_tail logQuot_tendsto
  change (∫ t in Ioi (17:ℝ), -kernel t) = logQuot 17
  rw [integral_neg,he,zero_sub,neg_neg]


lemma tile_bin {n : ℕ} (hn : n % 2 = 1) {t : ℝ} (ht : t ∈ Ioo (n:ℝ) (n+2)) :
    tile t = if n % 4 = 1 then 1 else 0 := by
  have ht0 : 0 ≤ t := (Nat.cast_nonneg n).trans ht.1.le
  have hlo : n ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht0).mpr ht.1.le
  have hhi : ⌊t⌋₊ < n+2 := (Nat.floor_lt ht0).mpr (by exact_mod_cast ht.2)
  simp only [tile]; split_ifs <;> first | rfl | omega

private lemma shift_tail (g : ℝ → ℝ) : (∫ t in Ioi (17:ℝ), g (t+2)) = ∫ t in Ioi 19, g t := by
  have he : (fun t : ℝ ↦ t+2) ⁻¹' Ioi 19 = Ioi 17 := by ext t; simp; constructor <;> intro h <;> linarith
  rw [← he]
  exact (measurePreserving_add_right volume (2:ℝ)).setIntegral_preimage_emb
    (Homeomorph.addRight (2:ℝ)).measurableEmbedding g (Ioi 19)

private def occupied (t : ℝ) := tile t * w t
private def gap (t : ℝ) := (1 - tile t) * w t

private lemma occupied_int : IntegrableOn occupied (Ioi (17:ℝ)) := by
  have h := (tile_kernel_integrable.mono_set (Ioi_subset_Ioi (by norm_num : (1:ℝ) ≤ 17))).neg
  change IntegrableOn (fun t ↦ tile t * -kernel t) (Ioi (17:ℝ))
  simpa only [mul_neg,Pi.neg_def] using h

private lemma gap_eq_sub : gap = fun t ↦ w t - occupied t := by
  funext t; simp only [gap,occupied]; ring

private lemma gap_int : IntegrableOn gap (Ioi (17:ℝ)) := by
  rw [gap_eq_sub]
  exact kernel_int_tail.neg.sub occupied_int

private lemma gap_after_first : (∫ t in Ioi (17:ℝ), gap t) = ∫ t in Ioi (19:ℝ), gap t := by
  apply sub_eq_zero.mp
  rw [intervalIntegral.integral_Ioi_sub_Ioi gap_int (by norm_num),
    intervalIntegral.integral_of_le (by norm_num : (17:ℝ) ≤ 19),integral_Ioc_eq_integral_Ioo]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  have he := tile_bin (n:=17) (by decide) (t:=t) (by norm_num at ht ⊢; exact ht)
  simp [gap,he]

private lemma gap_le_occupied : (∫ t in Ioi (17:ℝ), gap t) ≤ ∫ t in Ioi (17:ℝ), occupied t := by
  rw [gap_after_first,← shift_tail gap]
  apply integral_mono_of_nonneg _ occupied_int _
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (17:ℝ)))] with t ht
    change 17 < t at ht
    rw [gap,tile_shift (by linarith : 0 ≤ t),sub_sub_cancel]
    exact mul_nonneg (tile_mem _).1 (w_nonneg (by linarith))
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (17:ℝ)))] with t ht
    change 17 < t at ht
    rw [gap,occupied,tile_shift (by linarith : 0 ≤ t),sub_sub_cancel]
    exact mul_le_mul_of_nonneg_left (w_antitone ht.le (by change 17 ≤ t+2; linarith) (by linarith)) (tile_mem _).1


theorem derivative_tail_le : (∫ t in Ioi (17:ℝ), tile t * kernel t) ≤ -logQuot 17 / 2 := by
  have h := gap_le_occupied
  have hi : IntegrableOn w (Ioi (17:ℝ)) := kernel_int_tail.neg
  have he : (∫ t in Ioi (17:ℝ), occupied t) = -(∫ t in Ioi (17:ℝ), tile t * kernel t) := by
    change (∫ t in Ioi (17:ℝ), tile t * -kernel t) = _
    simp only [mul_neg,integral_neg]
  rw [gap_eq_sub,integral_sub hi occupied_int,w_integral,he] at h
  linarith only [h]

end Fujii.BetaMassCalc
