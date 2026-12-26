import Conjectures.Goldbach.SurplusAffineHingeSize.Partial

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

/- Unit interval Cauchy inequality from
   AlpogeAquilaIntegratedHingeHighRankTail.Parseval. -/
set_option maxHeartbeats 2500000 in
private lemma sq_integral_abs_le_integral_sq {u : ℝ → ℝ} (hu : Continuous u) :
    (∫ z in (0 : ℝ)..(1 : ℝ), |u z|) ^ 2 ≤ ∫ z in (0 : ℝ)..(1 : ℝ), (u z) ^ 2 := by
  let I1 : ℝ := ∫ z in (0 : ℝ)..(1 : ℝ), |u z|
  let I2 : ℝ := ∫ z in (0 : ℝ)..(1 : ℝ), (u z) ^ 2
  have hnn : 0 ≤ ∫ z in (0 : ℝ)..(1 : ℝ), (|u z| - I1) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun z _ => sq_nonneg _
  have hexpand : ∀ z : ℝ, (|u z| - I1) ^ 2 = (u z) ^ 2 - 2 * I1 * |u z| + I1 ^ 2 := by
    intro z
    have habs2 : |u z| ^ 2 = (u z) ^ 2 := sq_abs (u z)
    linarith [show (|u z| - I1) ^ 2 = |u z| ^ 2 - 2 * I1 * |u z| + I1 ^ 2 by ring]
  simp_rw [hexpand] at hnn
  have h1 : IntervalIntegrable (fun z => (u z) ^ 2) MeasureTheory.volume 0 1 :=
    (hu.pow 2).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun z => 2 * I1 * |u z|) MeasureTheory.volume 0 1 :=
    (continuous_const.mul hu.abs).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun _ => I1 ^ 2) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (h1.sub h2) h3,
    intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnn
  change 0 ≤ I2 - 2 * I1 * I1 + (1 - 0) * I1 ^ 2 at hnn
  linarith


set_option maxHeartbeats 2500000 in
lemma band_integral (N T : ℕ) (e : Finset ℕ) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |∫ t in (0:ℝ)..b, (band N T e t).re| ≤ 2 * size N T e := by
  have hc : Continuous (band N T e) := BandWave.band_cont _ _
  have hw := wave_L2 (Ico T (2*T)) (fun m => coeff m (lx N) e) 2
  norm_num only [sub_self,show (2:ℝ)+2=4 by norm_num] at hw
  have hnorm := hc.norm
  refine le_trans (intervalIntegral.abs_integral_le_integral_abs hb.1) ?_
  refine le_trans (intervalIntegral.integral_mono_on hb.1
    ((Complex.continuous_re.comp hc).abs.intervalIntegrable _ _) (hnorm.abs.intervalIntegrable _ _)
    (fun t _ => (Complex.abs_re_le_norm _).trans (le_abs_self _))) ?_
  refine le_trans (intervalIntegral.integral_mono_interval (le_refl (0:ℝ)) hb.1 hb.2
    (Eventually.of_forall fun t => abs_nonneg _) (hnorm.abs.intervalIntegrable 0 1)) ?_
  unfold size
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),show (2:ℝ)^2 = 4 by norm_num]
  refine (sq_integral_abs_le_integral_sq hnorm).trans (le_trans ?_ hw.le)
  exact intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num)
    (Eventually.of_forall fun t => sq_nonneg _) ((hnorm.pow 2).intervalIntegrable 0 4)

set_option maxHeartbeats 2500000 in
lemma part_integral (N J : ℕ) (e : Finset ℕ) (h : ℝ) {b : ℝ}
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |∫ t in (0:ℝ)..b, part N J e t| ≤ 2 * budget N J h e := by
  simp_rw [part_eq]
  rw [intervalIntegral.integral_finsetSum]
  · rw [budget,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    refine (band_integral N (2^j) e hb).trans ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (by norm_num)
  · intro j hj
    exact (Complex.continuous_re.comp (show Continuous (band N (2^j) e) from BandWave.band_cont _ _)).intervalIntegrable _ _
end SASH
