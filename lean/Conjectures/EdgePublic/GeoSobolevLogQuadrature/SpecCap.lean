import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecBump
import Conjectures.EdgePublic.GeoCapCountVariance

noncomputable section
namespace GSQ
open MeasureTheory Set GCV

lemma spec_cap_test {t : ℝ} (ht : 0 < t) : GCV.Test (cap t) := by
  apply GCV.Good.compact isCompact_Icc
  have hpos (u : ℝ) : 0 < max 1 (1 + u) * t ^ 2 :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (sq_pos_of_pos ht)
  unfold cap bump
  exact Real.smoothTransition.continuous.comp
    ((continuous_const.sub ((continuous_const.mul (continuous_const.sub continuous_id)).div
      ((continuous_const.max (continuous_const.add continuous_id)).mul continuous_const)
      (fun u => (hpos u).ne'))).div_const 3)

lemma spec_cap_one {t u : ℝ} (ht : 0 < t) (hu : 1 - t^2/4 ≤ u) :
    cap t u = 1 := by
  have hp : 0 < max 1 (1 + u) * t ^ 2 :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (sq_pos_of_pos ht)
  apply bump_eq_one
  apply (div_le_iff₀ hp).mpr
  linarith only [hu,mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (1+u)) (sq_nonneg t)]

lemma spec_cap_zero {t u : ℝ} (ht : 0 < t) (hu : u ≤ 1 - 2*t^2) :
    cap t u = 0 := by
  have hp : 0 < max 1 (1 + u) * t ^ 2 :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (sq_pos_of_pos ht)
  have hb : max 1 (1+u) ≤ 2 := max_le (by norm_num) (by linarith [sq_nonneg t])
  apply bump_eq_zero
  apply (le_div_iff₀ hp).mpr
  linarith only [hu,mul_le_mul_of_nonneg_right hb (sq_nonneg t)]

lemma spec_cap_pt (k : ℕ) {t u : ℝ} (ht : 0 < t) (ht' : t ≤ 1/8)
    (hk : (k:ℝ)*t ≤ 1/4) (hu : u ≤ 1) :
    (1/2:ℝ) * capK (1-t^2/4) u ≤ φ k u * cap t u := by
  by_cases he : u ≤ 1 - 2*t^2
  · have hv : ¬ 1 - t^2/4 ≤ u := by linarith [sq_pos_of_pos ht]
    rw [spec_cap_zero ht he, capK, ite_eq_right hv, mul_zero,mul_zero]
  have h0 : 0 ≤ u := by nlinarith
  have he' := (abs_le.mp (P_near k u h0 hu)).1
  have hh : (1/2:ℝ) ≤ φ k u := by
    have hb := mul_le_mul_of_nonneg_left (show 1-u ≤ 2*t^2 by linarith) (sq_nonneg (k:ℝ))
    have hsq := pow_le_pow_left₀ (show 0 ≤ (k:ℝ)*t by positivity) hk 2
    unfold φ
    nlinarith only [he',hb,hsq]
  unfold capK
  split
  · rename_i h
    rw [spec_cap_one ht h,mul_one,mul_one]
    exact hh
  · rw [mul_zero]
    exact mul_nonneg (by linarith) (bump_nonneg _)

lemma spec_cap_mean {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) :
    mean (capK u) = (1-u)/2 := by
  have he : capK u = (Ici u).indicator (fun _ => (1:ℝ)) := rfl
  have hs : Ici u ∩ Icc (-1:ℝ) 1 = Icc u 1 := by
    ext z
    simp only [mem_inter_iff,mem_Icc,mem_Ici]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by linarith [h.1],h.2⟩⟩
  rw [mean_integral,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc,he,integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,hs,setIntegral_const,
    Real.volume_real_Icc_of_le hv,smul_eq_mul,mul_one]

lemma spec_cap_cf (k : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/8)
    (hk : (k:ℝ)*t ≤ 1/4) :
    t^2/16 ≤ cf k (cap t) := by
  have hu : 0 ≤ 1 - t^2/4 := by nlinarith
  have hv : 1 - t^2/4 ≤ 1 := by linarith [sq_nonneg t]
  calc
    _ = mean (fun u => (1/2:ℝ) * capK (1-t^2/4) u) := by
      rw [mean_const_mul,spec_cap_mean hu hv]
      ring
    _ ≤ _ := by
      unfold cf mean
      apply integral_mono_ae ((Good.const (1/2:ℝ)).mul (test_cap _)).it
        ((test_φ k).mul (spec_cap_test ht)).it
      filter_upwards [seg_mem] with u h
      exact spec_cap_pt k ht ht' hk h.2

end GSQ
