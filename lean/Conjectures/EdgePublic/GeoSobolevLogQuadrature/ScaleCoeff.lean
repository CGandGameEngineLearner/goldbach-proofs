import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ScaleBase

noncomputable section
namespace GSQ.EllScale
open Set Metric

def amp (L t : ℝ) : ℝ := (1+t)/L^2

def gated (s a : ℝ) : ℝ := if a ≤ 1/2 then 0 else 2*s

abbrev Data := ℂ × ℂ × ℝ × (Fin 10 → ℝ)

def pack (L s W T t : ℝ) (p d : ℂ) : Data :=
  let a := t/W
  let A := amp L t
  (p/T, d, s, ![t/T, W/T, a, min t 4,
    s^2/A, (2*s*(W/T))/A, (-2*s*a)/A, gated s a/A,
    (2*a*Real.log a)/A, (2*a)/A])

def box : Set Data :=
  closedBall (0 : ℂ) 8 ×ˢ sphere (0 : ℂ) 1 ×ˢ
    closedBall (0 : ℝ) (1/4) ×ˢ closedBall (0 : Fin 10 → ℝ) 16

lemma box_compact : IsCompact box :=
  (isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))

variable {L s W T t : ℝ} {ξ p d : ℂ}

lemma amp_pos (hL : 0 < L) (ht : 0 < t) : 0 < amp L t := by
  unfold amp
  positivity

lemma amp_inv (_hL : 0 < L) (ht : 0 < t) : 1/L^2 ≤ amp L t :=
  div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

lemma one_over_sq (h : Ok L s W T ξ) (ht : 0 < t) : 1/W ≤ amp L t := by
  refine le_trans ?_ (amp_inv h.lp ht)
  apply one_div_le_one_div_of_le (pow_pos h.lp _)
  rw [h.win]
  exact pow_le_pow_right₀ h.one (by norm_num)

lemma ratio_mul (h : Ok L s W T ξ) (ht : 0 < t) : (t/W) * L ≤ amp L t := by
  have h1 : L*L^2 ≤ W := by
    rw [h.win, mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ h.one (by norm_num)
  calc
    (t/W)*L ≤ t/L^2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ h.wp (pow_pos h.lp _), mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 ht.le
    _ ≤ amp L t := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

lemma ratio_amp (h : Ok L s W T ξ) (ht : 0 < t) : t/W ≤ amp L t :=
  (le_mul_of_one_le_right (div_pos ht h.wp).le h.one).trans (ratio_mul h ht)

lemma ratio_log (h : Ok L s W T ξ) (ht : 0 < t) (htw : t ≤ 5*W) :
    |t/W * Real.log (t/W)| ≤ 5 * amp L t := by
  have ha := div_pos ht h.wp
  have hb := ratio_amp h ht
  have hc := ratio_mul h ht
  have h1 : t/W ≤ 5 := (div_le_iff₀ h.wp).mpr htw
  have h2 : Real.log W ≤ 4 * L := by
    rw [h.win, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos h.lp]
  have h3 : -1/W ≤ (t * Real.log t)/W := div_le_div_of_nonneg_right
    (by linarith [Real.self_sub_one_le_mul_log ht.le]) h.wp.le
  apply abs_le.mpr
  constructor
  · rw [Real.log_div ht.ne' h.wp.ne', mul_sub, div_mul_eq_mul_div]
    rw [neg_div] at h3
    have hd : t/W * Real.log W ≤ 4 * amp L t := by
      calc
        t/W * Real.log W ≤ t/W * (4*L) := mul_le_mul_of_nonneg_left h2 ha.le
        _ = 4 * (t/W * L) := by ring
        _ ≤ 4 * amp L t := mul_le_mul_of_nonneg_left hc (by norm_num)
    linarith only [hd, h3, one_over_sq h ht]
  · have hd : Real.log (t/W) ≤ 5 := by linarith [Real.log_le_sub_one_of_pos ha]
    linarith [mul_le_mul_of_nonneg_left hd ha.le]

lemma coeff_sq (h : Ok L s W T ξ) (ht : 0 < t) :
    |s^2| ≤ 16 * amp L t := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, h.step, div_pow, one_pow]
  linarith [amp_inv h.lp ht, amp_pos h.lp ht]

lemma coeff_move (h : Ok L s W T ξ) (ht : 0 < t) :
    |2*s*(W/T)| ≤ 16 * amp L t := by
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), h.step,
    abs_of_pos (div_pos h.wp h.tp)]
  have hu := mul_le_mul_of_nonneg_left h.ratio (one_div_pos.mpr h.lp).le
  rw [← sq, div_pow, one_pow] at hu
  linarith [amp_inv h.lp ht, amp_pos h.lp ht]

lemma coeff_cross (h : Ok L s W T ξ) (ht : 0 < t) :
    |-2*s*(t/W)| ≤ 16 * amp L t := by
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (div_pos ht h.wp)]
  linarith [mul_le_mul_of_nonneg_right h.sm (div_pos ht h.wp).le,
    ratio_amp h ht, amp_pos h.lp ht]

lemma coeff_gated (h : Ok L s W T ξ) (ht : 0 < t) :
    |gated s (t/W)| ≤ 16 * amp L t := by
  rw [gated]
  split
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) (amp_pos h.lp ht).le
  · rename_i hn
    have h1 := (lt_div_iff₀ h.wp).mp (lt_of_not_ge hn)
    have h2 : 1/L ≤ 2 * amp L t := by
      rw [amp, ← mul_div_assoc, div_le_div_iff₀ h.lp (pow_pos h.lp _)]
      nlinarith [mul_le_mul_of_nonneg_right (show L ≤ 2*t by linarith [h.ww]) h.lp.le, h.lp]
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), h.step]
    linarith [amp_pos h.lp ht]

lemma coeff_log (h : Ok L s W T ξ) (ht : 0 < t) (htw : t ≤ 5*W) :
    |2*(t/W)*Real.log (t/W)| ≤ 16 * amp L t := by
  rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [ratio_log h ht htw, amp_pos h.lp ht]

lemma coeff_tail (h : Ok L s W T ξ) (ht : 0 < t) :
    |2*(t/W)| ≤ 16 * amp L t := by
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_pos (div_pos ht h.wp)]
  linarith [ratio_amp h ht, amp_pos h.lp ht]

private lemma div_bound {x D : ℝ} (hD : 0 < D) (h : |x| ≤ 16*D) : ‖x/D‖ ≤ 16 := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hD]
  exact (div_le_iff₀ hD).mpr h

lemma pack_mem (h : Ok L s W T ξ) (ht : 0 < t) (htw : t ≤ 5*W)
    (hp : ‖p‖ ≤ 8*T) (hd : ‖d‖ = 1) : pack L s W T t p d ∈ box := by
  have hu : ‖p/T‖ ≤ 8 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.tp]
    exact (div_le_iff₀ h.tp).mpr hp
  have hs : ‖s‖ ≤ 1/4 := (Real.norm_eq_abs _).trans_le h.sm
  refine ⟨mem_closedBall_zero_iff.mpr hu, mem_sphere_zero_iff_norm.mpr hd,
    mem_closedBall_zero_iff.mpr hs, mem_closedBall_zero_iff.mpr ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 16)).mpr
  intro i
  have hA := amp_pos h.lp ht
  fin_cases i
  · change ‖t/T‖ ≤ 16
    rw [Real.norm_eq_abs, abs_of_pos (div_pos ht h.tp), div_le_iff₀ h.tp]
    linarith [h.wt,h.tp]
  · change ‖W/T‖ ≤ 16
    rw [Real.norm_eq_abs, abs_of_pos (div_pos h.wp h.tp), div_le_iff₀ h.tp]
    linarith [h.wt,h.tp]
  · change ‖t/W‖ ≤ 16
    rw [Real.norm_eq_abs, abs_of_pos (div_pos ht h.wp), div_le_iff₀ h.wp]
    linarith [h.wp]
  · change ‖min t 4‖ ≤ 16
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < min t 4)]
    linarith [min_le_right t 4]
  · exact div_bound hA (coeff_sq h ht)
  · exact div_bound hA (coeff_move h ht)
  · exact div_bound hA (coeff_cross h ht)
  · exact div_bound hA (coeff_gated h ht)
  · exact div_bound hA (coeff_log h ht htw)
  · exact div_bound hA (coeff_tail h ht)

end GSQ.EllScale
