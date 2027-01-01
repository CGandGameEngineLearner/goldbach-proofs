import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllFubini

noncomputable section
namespace GSQ
open MeasureTheory

lemma ellU_norm_le {η : ℂ} (he : ‖η‖ ≤ 1/4) (e : ℂ) :
    ‖ellU η e‖ ≤ 2 * ‖e‖ := by
  rw [ellU_apply]
  refine (ellA_norm_le he _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  linarith [ellB_norm_le he e, norm_nonneg e]

private lemma ell_log_aux {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    c * (Real.log a - Real.log c) ≤ a-c := by
  rw [← Real.log_div ha.ne' hc.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos ha hc)
  have h1 := mul_le_mul_of_nonneg_left h hc.le
  rw [mul_sub, mul_div_cancel₀ _ hc.ne', mul_one] at h1
  exact h1

lemma ellL_bound {η : ℂ} (he : ‖η‖ ≤ 1/4) (e : ℂ) :
    |ellL η e| ≤ 1 := by
  by_cases he0 : e = 0
  · simp [he0, ellL]
  have he' : ‖η‖ < 1 := by linarith
  have hu := ellU_norm_le he e
  have hv := ellU_norm_le he (ellU η e)
  rw [ellU_sq he', norm_neg] at hv
  have hp := norm_pos_iff.mpr he0
  have hq := norm_pos_iff.mpr (ellU_ne he' he0)
  rw [ellL, abs_le]
  constructor
  · have h := ell_log_aux hq hp
    apply le_of_mul_le_mul_left _ hp
    linarith
  · have h := ell_log_aux hp hq
    apply le_of_mul_le_mul_left _ hq
    linarith

private lemma ell_min_log {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    min a c * |Real.log a - Real.log c| ≤ |a-c| := by
  rcases le_total a c with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha h))]
    linarith [ell_log_aux hc ha]
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hc h))]
    exact ell_log_aux ha hc

lemma ellOnly_lipschitz :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η : ℂ} {W : ℝ}, ‖η‖ ≤ 1/4 → 0 < W →
      ∀ y p q : ℂ, W * ellOnly η W y p q ≤ K * ‖p-q‖ := by
  have hs := HasCompactSupport.of_support_subset_isCompact ellBall_compact ellG_support
  obtain ⟨C,hc⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs ellG_smooth (by simp)
  refine ⟨C * (4/3 : ℝ), by positivity, ?_⟩
  intro η W he hW y p q
  have h := hc.dist_le_mul (ellB η (p-y) / W) (ellB η (q-y) / W)
  rw [Real.dist_eq, dist_eq_norm, ← sub_div, ← map_sub, sub_sub_sub_cancel_right, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW, ← mul_div_assoc, le_div_iff₀ hW] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (ellB_norm_le he (p-q)) (by positivity))
  rw [← mul_assoc] at h'
  rw [ellOnly, mul_comm]
  refine (mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) hW.le).trans h'

lemma ellOnly_abs_bound {K : ℝ} (hK : 0 ≤ K) {η : ℂ} {W : ℝ}
    (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (hl : ∀ y p q : ℂ, W * ellOnly η W y p q ≤ K * ‖p-q‖) (y p q : ℂ) :
    ellOnly η W y p q * |ellX η y p q| ≤ 4*K := by
  by_cases h0 : ellOnly η W y p q = 0
  · rw [h0, zero_mul]
    positivity
  have he' : ‖η‖ < 1 := by linarith
  have hmin := hl y (ellRot η y p) q
  simp only [ellOnly, ellWeight_rot he'] at hmin
  change W * ellOnly η W y p q ≤ _ at hmin
  have hu := hl y p q
  have hp : 0 < W * ellOnly η W y p q := mul_pos hW
    (lt_of_le_of_ne (le_max_right _ _) (Ne.symm h0))
  have h1 : 0 < ‖p-q‖ := by
    by_contra! hn
    exact hp.not_ge (hu.trans (mul_nonpos_of_nonneg_of_nonpos hK hn))
  have h2 : 0 < ‖ellRot η y p - q‖ := by
    by_contra! hn
    exact hp.not_ge (hmin.trans (mul_nonpos_of_nonneg_of_nonpos hK hn))
  have hx : W * ellOnly η W y p q ≤ K * min ‖p-q‖ ‖ellRot η y p - q‖ := by
    rw [mul_min_of_nonneg _ _ hK]
    exact le_min hu hmin
  have h3 := ellOnly_local he hW h0
  have h4 := ellOnly_local (q := q) (p := ellRot η y p) (y := y) he hW
    (by simpa only [ellOnly, ellWeight_rot he'] using h0)
  have h5 := dist_triangle p y (ellRot η y p)
  simp only [dist_eq_norm] at h5
  have hd : |‖p-q‖ - ‖ellRot η y p - q‖| ≤ 4 * W := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    linarith [norm_sub_rev y (ellRot η y p)]
  rw [ellX, norm_sub_rev q p]
  apply le_of_mul_le_mul_left _ hW
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((ell_min_log h1 h2).trans hd) hK).trans_eq (by ring)

lemma ellAbsLayer_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {η : ℂ} {W : ℝ}, ‖η‖ ≤ 1/4 → 0 < W →
      ∀ y p q : ℂ, |ellAbsLayer η W y p q| ≤ K := by
  obtain ⟨K,hK,hL⟩ := ellOnly_lipschitz
  refine ⟨1+8*K, by positivity, ?_⟩
  intro η W he hW y p q
  have h1 := ellOnly_abs_bound hK he hW (hL he hW) y p q
  have h2 := ellOnly_abs_bound hK he hW (hL he hW) y q p
  have hb : 0 ≤ ellBoth η W y p q :=
    le_min (ellWeight_mem _ _ _ _).1 (ellWeight_mem _ _ _ _).1
  have hb' : ellBoth η W y p q ≤ 1 :=
    (min_le_left _ _).trans (ellWeight_mem _ _ _ _).2
  have h3 := mul_le_mul hb' (ellL_bound he (q-p)) (abs_nonneg _) zero_le_one
  have h4 (a b : ℂ) : 0 ≤ ellOnly η W y a b := le_max_right _ _
  have h5 : 0 ≤ ellAbsLayer η W y p q := by
    have h6 := h4 p q
    have h7 := h4 q p
    unfold ellAbsLayer
    positivity
  rw [abs_of_nonneg h5, ellAbsLayer]
  linarith

end GSQ
