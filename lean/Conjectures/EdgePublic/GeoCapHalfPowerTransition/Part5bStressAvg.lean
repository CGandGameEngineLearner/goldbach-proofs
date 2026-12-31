import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5bStressLocal

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion

/-! ## Section 1: Cutoff Extension of `eaDeformVec` and Traceless Part of `(S9)` -/

/-- Smooth cutoff extension of `eaDeformVec d z U R M` at radius `3 * W`, supported in
`closedBall (R • z) (6 * W)` and agreeing with `eaDeformVec` near `eaBall d z U R W`. -/
private lemma eaDeformVec_cutoff_ext_bounds {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ C_vext : ℝ, 0 < C_vext ∧
      ∀ {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {R W : ℝ} (_ : 0 < R) (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R)
        (M : Amb d →L[ℝ] Amb d),
        let v_ext : Amb d → Amb d := fun y =>
          stressChi (‖y - R • z‖ / (3 * W)) • Part4bGeomOps.eaDeformVec d z U R M y
        ContDiff ℝ (m : ℕ) v_ext ∧
        (∀ y : Amb d, 6 * W < ‖y - R • z‖ → v_ext y = 0) ∧
        (∀ y : Amb d, ‖y - R • z‖ < 3 * W → v_ext =ᶠ[𝓝 y] Part4bGeomOps.eaDeformVec d z U R M) ∧
        (∀ j ≤ m, ∀ y : Amb d, ‖iteratedFDeriv ℝ j v_ext y‖ ≤ C_vext * ‖M‖ * (6 * W) ^ (1 - (j : ℝ))) := by
  obtain ⟨C_ev, hC_ev, hev⟩ := Part4bGeomOps.eaDeformVec_contDiff_bounds hd m
  obtain ⟨C_rad, hC_rad, hrad⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) m
  set C_vext : ℝ := (2 ^ m : ℝ) * (C_rad * (2 : ℝ) ^ m) * C_ev
  refine ⟨C_vext, by positivity, fun {z} hz {U} hUz {R W} hR_pos hW1 hWR M => ?_⟩
  intro v_ext
  have hW_pos : 0 < W := by linarith
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have h6W_le_R : 6 * W ≤ R := by
    nlinarith only [hWR, hc'_le8, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
  let f3 : Amb d → ℝ := fun y => stressChi (‖y - R • z‖ / (3 * W))
  let f8 : Amb d → ℝ := fun y => stressChi (‖y - R • z‖ / (8 * W))
  let g_glob : Amb d → Amb d := fun y => f8 y • Part4bGeomOps.eaDeformVec d z U R M y
  have hf3_cd : ContDiff ℝ ∞ f3 := radial_cutoff_contDiff (R • z) (3 * W)
  have hf8_cd : ContDiff ℝ ∞ f8 := radial_cutoff_contDiff (R • z) (8 * W)
  have hg_cd : ContDiff ℝ ∞ g_glob := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : ‖y - R • z‖ ≤ 16 * W
    · have hy_ev : ‖y - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 2) * R := by
        nlinarith only [hy, hWR, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
      exact hf8_cd.contDiffAt.smul (hev hz hUz hR_pos M hy_ev).1
    · push Not at hy
      have hopen : IsOpen {w : Amb d | 16 * W < ‖w - R • z‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      have hev0 : g_glob =ᶠ[𝓝 y] fun _ => (0 : Amb d) :=
        Filter.eventually_of_mem (hopen.mem_nhds hy) fun w hw => by
          have hw' : 16 * W < ‖w - R • z‖ := hw
          dsimp only [g_glob, f8]
          rw [stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith only [hw']), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hv_eq_fg : v_ext = fun y => f3 y • g_glob y := funext fun y => by
    dsimp only [v_ext, g_glob, f3, f8]
    by_cases hy : ‖y - R • z‖ ≤ 6 * W
    · have h1 : stressChi (‖y - R • z‖ / (8 * W)) = 1 :=
        stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (by linarith only [hy, hW_pos]))
      rw [h1, one_smul]
    · push Not at hy
      have h0 : stressChi (‖y - R • z‖ / (3 * W)) = 0 :=
        stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith only [hy])
      rw [h0, zero_smul, zero_smul]
  have hv_cd : ContDiff ℝ ∞ v_ext := by rw [hv_eq_fg]; exact hf3_cd.smul hg_cd
  refine ⟨hv_cd.of_le (WithTop.coe_le_coe.mpr le_top), ?_, ?_, ?_⟩
  · intro y hy; dsimp only [v_ext]
    rw [stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith only [hy]), zero_smul]
  · intro y hy
    have hopen : IsOpen {w : Amb d | ‖w - R • z‖ < 3 * W} :=
      isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    exact Filter.eventually_of_mem (hopen.mem_nhds hy) fun w hw => by
      have hw' : ‖w - R • z‖ < 3 * W := hw
      dsimp only [v_ext]
      rw [stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr hw'.le), one_smul]
  · intro j hj y
    by_cases hy : 6 * W < ‖y - R • z‖
    · have hopen : IsOpen {w : Amb d | 6 * W < ‖w - R • z‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      have hev0 : v_ext =ᶠ[𝓝 y] fun _ => (0 : Amb d) :=
        Filter.eventually_of_mem (hopen.mem_nhds hy) fun w hw => by
          have hw' : 6 * W < ‖w - R • z‖ := hw
          dsimp only [v_ext]
          rw [stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith only [hw']), zero_smul]
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev0 j).eq_of_nhds]
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simp; positivity
      · rw [iteratedFDeriv_const_zero_of_pos hj_pos, norm_zero]; positivity
    · push Not at hy
      have hy_ev : ‖y - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 2) * R := by
        nlinarith only [hy, hWR, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
      have hopen8 : IsOpen {w : Amb d | ‖w - R • z‖ < 8 * W} :=
        isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
      have hg_ev : g_glob =ᶠ[𝓝 y] Part4bGeomOps.eaDeformVec d z U R M :=
        Filter.eventually_of_mem (hopen8.mem_nhds (show ‖y - R • z‖ < 8 * W by linarith only [hy, hW_pos])) fun w hw => by
          have hw' : ‖w - R • z‖ < 8 * W := hw
          dsimp only [g_glob, f8]
          rw [stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr hw'.le), one_smul]
      have hg_bd : ∀ k ≤ m, ‖iteratedFDeriv ℝ k g_glob y‖ ≤ C_ev * ‖M‖ * (6 * W) ^ (1 - (k : ℝ)) := fun k hk => by
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hg_ev k).eq_of_nhds]
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_one]
          exact (hev hz hUz hR_pos M hy_ev).2.1.trans (mul_le_mul_of_nonneg_left hy (by positivity))
        · have h1 := (hev hz hUz hR_pos M hy_ev).2.2 k hk_pos hk
          have hexp : 1 - (k : ℝ) ≤ 0 := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
            linarith
          exact h1.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) h6W_le_R hexp) (by positivity))
      have hf3_bd : ∀ k ≤ m, ‖iteratedFDeriv ℝ k f3 y‖ ≤ (C_rad * (2 : ℝ) ^ m) * (6 * W) ^ (-(k : ℝ)) := fun k hk => by
        have h1 := hrad (R • z) (3 * W) (by positivity) k hk y
        have hdiv : (3 * W) ^ (-(k : ℝ)) = (2 : ℝ) ^ k * (6 * W) ^ (-(k : ℝ)) := by
          rw [show (3 * W : ℝ) = (2 : ℝ)⁻¹ * (6 * W) by ring,
            Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
            Real.rpow_neg (by norm_num), inv_inv, Real.rpow_natCast]
        rw [hdiv] at h1
        have h2le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hk
        exact h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2le (by positivity)) (by linarith only [hC_rad])).trans_eq (by ring))
      rw [hv_eq_fg]
      refine (norm_iteratedFDeriv_smul_le hf3_cd hg_cd y (n := j) (by simp)).trans ?_
      have hterm : ∀ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f3 y‖ * ‖iteratedFDeriv ℝ (j - i) g_glob y‖ ≤
          (j.choose i : ℝ) * ((C_rad * (2 : ℝ) ^ m) * (C_ev * ‖M‖) * (6 * W) ^ (1 - (j : ℝ))) := fun i hi => by
        have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := hf3_bd i (by omega)
        have h2 := hg_bd (j - i) (by omega)
        have hpow : (6 * W) ^ (-(i : ℝ)) * (6 * W) ^ (1 - ((j - i : ℕ) : ℝ)) = (6 * W) ^ (1 - (j : ℝ)) := by
          rw [← Real.rpow_add (by positivity), Nat.cast_sub hi_le]; congr 1; ring
        calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f3 y‖ * ‖iteratedFDeriv ℝ (j - i) g_glob y‖
            ≤ (j.choose i : ℝ) * ((C_rad * (2 : ℝ) ^ m) * (6 * W) ^ (-(i : ℝ))) *
                (C_ev * ‖M‖ * (6 * W) ^ (1 - ((j - i : ℕ) : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
          _ = (j.choose i : ℝ) * ((C_rad * (2 : ℝ) ^ m) * (C_ev * ‖M‖) *
                ((6 * W) ^ (-(i : ℝ)) * (6 * W) ^ (1 - ((j - i : ℕ) : ℝ)))) := by ring
          _ = _ := by rw [hpow]
      have hsum_ch : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 ^ j : ℝ) := by
        exact_mod_cast Nat.sum_range_choose j
      have h2jm : (2 ^ j : ℝ) ≤ (2 ^ m : ℝ) := pow_le_pow_right₀ (by norm_num) hj
      calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f3 y‖ * ‖iteratedFDeriv ℝ (j - i) g_glob y‖
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((C_rad * (2 : ℝ) ^ m) * (C_ev * ‖M‖) * (6 * W) ^ (1 - (j : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (2 ^ j : ℝ) * ((C_rad * (2 : ℝ) ^ m) * (C_ev * ‖M‖) * (6 * W) ^ (1 - (j : ℝ))) := by
            rw [← Finset.sum_mul, hsum_ch]
        _ ≤ (2 ^ m : ℝ) * ((C_rad * (2 : ℝ) ^ m) * (C_ev * ‖M‖) * (6 * W) ^ (1 - (j : ℝ))) :=
            mul_le_mul_of_nonneg_right h2jm (by positivity)
        _ = C_vext * ‖M‖ * (6 * W) ^ (1 - (j : ℝ)) := by dsimp only [C_vext]; ring

/-- Traceless part of `(S9)`: `|stressRem W (1_D • opL (R⁻¹ • ·) z M)| ≤ C_opL * ‖M‖ * W ^ (d - γ)`. -/
private lemma stressRem_indicator_opL_bound {d : ℕ} (hd : 2 ≤ d) {s p γ : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2))
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_opL : ℝ, 0 < C_opL ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (M : Amb d →L[ℝ] Amb d),
        Part4bGeomOps.IsSymmTan 1 z M →
        Part4bGeomOps.tensorTrace M = 0 →
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let D : Set (Amb d) := eaBall d z U R W
        |stressRem d N x s W (D.indicator (fun y => Part4bGeomOps.opL d (R⁻¹ • y) z M))| ≤
          C_opL * ‖M‖ * W ^ ((d : ℝ) - γ) := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hp_pos : 0 < p := by linarith
  set a_exp : ℝ := 2 * p - ((d : ℝ) - s)
  obtain ⟨_, hγ_lt_a, hγ_le_half⟩ := gamma_lt_p_and_a (d := d) hsd hp_lo hγ_pos hγ_hi
  have hγ_lt1 : γ < 1 := by linarith
  obtain ⟨C_ball, hC_ball, hball_cc⟩ := clipped_count_eaBall hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_vext, hC_vext, hvext⟩ := eaDeformVec_cutoff_ext_bounds hd (2 * m_ord + 2)
  obtain ⟨C_sym, hC_sym, hsym⟩ := Part4bGeomOps.symTanDiff_contDiff_and_bounds (d := d) (2 * m_ord)
  obtain ⟨C_cr, hC_cr, hcr⟩ := stressOp_eaBall_cross_bound hd hs_gt hsd hp_lo hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_bsh, hC_bsh, hbsh⟩ := ptsDoubleOn_biv_shell_bound hd m_ord
  obtain ⟨C_biv, hC_biv, hbiv⟩ := stressShell_biv_deriv_bound (d := d) s m_ord 4 (by norm_num)
  obtain ⟨C_bp, hC_bp, hbp⟩ := eaBall_packing_le hd
  obtain ⟨C_tr, hC_tr, htr⟩ := traceless_deform_bound hd hs_gt hsd hp_lo hp_hi hγ_pos hγ_hi m_ord hm_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_lin, hC_lin, hlin⟩ := tanLinErr_double_bound hd hs_gt hsd hp_lo hγ_pos hγ_lt1 hγ_lt_a m_ord hc_sep (C_cov := C_cov) (C_sc := C_sc)
  obtain ⟨C_gam, hC_gam, hgam⟩ := energyErr_and_logFactor_le_rpow_gamma (d := d) hsd hp_lo hγ_pos hγ_hi
  set C_L : ℝ := C_sym * C_vext
  set C_cut_L : ℝ := C_bsh * C_ball * C_ball * C_biv * C_L * C_bp * ((2 : ℝ) ^ (-a_exp) + (4 : ℝ) ^ (-a_exp))
  set C_opL : ℝ := C_cr * C_L * C_gam + C_cut_L +
    s⁻¹ * (C_tr + C_lin * (1 + C_ball * C_ball) * C_vext * (6 : ℝ) ^ ((d : ℝ) - γ)) + 1
  refine ⟨C_opL, by positivity, fun {N x} hcfg {z} hz {U} hUz {W} hW1 hWR M hM_st hM_tr => ?_⟩
  intro R D
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith only [hWR, hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
  have h6W_le_3R : 6 * W ≤ 3 * R := by
    nlinarith only [hWR, hc'_le8, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
  have hD_cc : HasClippedCount d N N x p m_ord C_ball D := hball_cc hcfg hz hUz hW1 hWR
  have hD_meas : MeasurableSet D := hD_cc.1
  have hD_dist : ∀ y ∈ D, ‖y - R • z‖ ≤ 2 * W := fun y hy => eaBall_dist_le hd hz hUz hR_pos hW_le_cea hy
  -- Step 1: Global smooth cutoff extension `v_ext` and `L_ext = symTanDiff R v_ext`
  let v_ext : Amb d → Amb d := fun y =>
    stressChi (‖y - R • z‖ / (3 * W)) • Part4bGeomOps.eaDeformVec d z U R M y
  let L_ext : Amb d → (Amb d →L[ℝ] Amb d) := Part4bGeomOps.symTanDiff R v_ext
  have hv_all := hvext hz hUz hR_pos hW1 hWR M
  dsimp only at hv_all
  have hRz_norm : ‖R • z‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, hz, mul_one]
  have hsym_all := hsym hR_pos hRz_norm (show (1 : ℝ) ≤ 6 * W by linarith) h6W_le_3R (by positivity : 0 ≤ C_vext * ‖M‖)
    (hv_all.1.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (show 2 * m_ord + 1 ≤ 2 * m_ord + 2 by omega))))
    (fun j hj y => hv_all.2.2.2 j (by omega) y) hv_all.2.1
  have hL_cd : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) L_ext := hsym_all.1
  have hL_bd_W : ∀ j ≤ 2 * m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j L_ext y‖ ≤ (C_L * ‖M‖) * W ^ (-(j : ℝ)) := fun j hj y =>
    (hsym_all.2.2 j hj y).trans (by
      have h1 : (6 * W) ^ (-(j : ℝ)) ≤ W ^ (-(j : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hW_pos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg j))
      calc C_sym * (C_vext * ‖M‖) * (6 * W) ^ (-(j : ℝ))
          = (C_L * ‖M‖) * (6 * W) ^ (-(j : ℝ)) := by dsimp only [C_L]; ring
        _ ≤ (C_L * ‖M‖) * W ^ (-(j : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity))
  have hL_bd0 : ∀ y : Amb d, ‖L_ext y‖ ≤ C_L * ‖M‖ := fun y => by
    have h0 := hL_bd_W 0 (Nat.zero_le _) y; simpa [norm_iteratedFDeriv_zero] using h0
  have hL_eq_opL : ∀ y ∈ D, L_ext y = Part4bGeomOps.opL d (R⁻¹ • y) z M := fun y hy => by
    have h2W : ‖y - R • z‖ ≤ 2 * W := hD_dist y hy
    have hev_y := hv_all.2.2.1 y (by linarith only [h2W, hW_pos])
    have hfd_eq : fderiv ℝ v_ext y = fderiv ℝ (Part4bGeomOps.eaDeformVec d z U R M) y := hev_y.fderiv_eq
    have hsym_eq : L_ext y = Part4bGeomOps.symTanDiff R (Part4bGeomOps.eaDeformVec d z U R M) y := by
      dsimp only [L_ext, Part4bGeomOps.symTanDiff]; rw [hfd_eq]
    rw [hsym_eq]
    exact Part4bGeomOps.opL_eq_symTanDiff_scale hd hz hUz hR_pos M
      (by nlinarith only [h2W, hWR, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos])
  -- Step 2: Trace term vanishes so `stressRem = stressOp = ptsDoubleOn D D L_ext + ptsDoubleOn D Dᶜ L_ext`
  have htr_zero : ∀ y : S d,
      Part4bGeomOps.tensorTrace (D.indicator (fun a => Part4bGeomOps.opL d (R⁻¹ • a) z M) (R • (y : Amb d))) = 0 := fun y => by
    by_cases hy : R • (y : Amb d) ∈ D
    · rw [Set.indicator_of_mem hy, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
      have hy_dist : ‖(y : Amb d) - z‖ < Part4aEqualAreaAndDiv.c_ea' d / 2 := by
        have h1 : ‖R • (y : Amb d) - R • z‖ ≤ 2 * W := hD_dist _ hy
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos] at h1
        nlinarith only [h1, hWR, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
      exact Part4bGeomOps.opL_trace_zero hd hz (mem_sphere_zero_iff_norm.mp y.2) hy_dist hM_st hM_tr
    · rw [Set.indicator_of_notMem hy, Part4bGeomOps.tensorTrace_zero]
  have hrem_eq : stressRem d N x s W (D.indicator (fun y => Part4bGeomOps.opL d (R⁻¹ • y) z M)) =
      ptsDoubleOn d N N N x x D D (stressKernel s W L_ext) +
      ptsDoubleOn d N N N x x D Dᶜ (stressKernel s W L_ext) := by
    unfold stressRem; dsimp only
    have htr_int : ∫ y : S d, Part4bGeomOps.tensorTrace (D.indicator (fun a => Part4bGeomOps.opL d (R⁻¹ • a) z M) (R • (y : Amb d))) ∂(sigma d) = 0 := by
      rw [integral_congr_ae (Eventually.of_forall htr_zero), integral_zero]
    rw [show (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = R from rfl, htr_int, mul_zero, mul_zero, sub_zero]
    rw [stressOp_eq_ptsDoubleOn]
    have h1 : ptsDoubleOn d N N N x x Set.univ Set.univ
          (stressKernel s W (D.indicator (fun y => Part4bGeomOps.opL d (R⁻¹ • y) z M))) =
        ptsDoubleOn d N N N x x D Set.univ
          (stressKernel s W (D.indicator (fun y => Part4bGeomOps.opL d (R⁻¹ • y) z M))) := by
      refine ptsDoubleOn_congr_sets hd (Set.subset_univ D) subset_rfl fun y₁ y₂ _ _ _ hK => ?_
      refine ⟨?_, Set.mem_univ _⟩
      by_contra hnot; apply hK
      dsimp only [stressKernel]; rw [Set.indicator_of_notMem hnot, zero_apply, inner_zero_left, mul_zero]
    have h2 : ptsDoubleOn d N N N x x D Set.univ
          (stressKernel s W (D.indicator (fun y => Part4bGeomOps.opL d (R⁻¹ • y) z M))) =
        ptsDoubleOn d N N N x x D Set.univ (stressKernel s W L_ext) := by
      refine ptsDoubleOn_congr (fun y₁ y₂ h1' _ _ => ?_) hd
      dsimp only [stressKernel]; rw [Set.indicator_of_mem h1', hL_eq_opL _ h1']
    have hi_D := integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hD_meas hD_meas (M := C_L * ‖M‖)
      (stressKernel_measurable s W hL_cd.continuous.measurable) (by positivity) (stressKernel_abs_le (by positivity) hL_bd0)
    have hi_Dc := integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hD_meas hD_meas.compl (M := C_L * ‖M‖)
      (stressKernel_measurable s W hL_cd.continuous.measurable) (by positivity) (stressKernel_abs_le (by positivity) hL_bd0)
    dsimp only at hi_D hi_Dc
    rw [h1, h2, ← Set.union_compl_self D]
    exact ptsDoubleOn_disjoint_union_right disjoint_compl_right hi_D.1 hi_Dc.1 hi_D.2.2 hi_Dc.2.2
  -- Step 3: Cross term `D × Dᶜ`
  have hcross_bd : |ptsDoubleOn d N N N x x D Dᶜ (stressKernel s W L_ext)| ≤
      C_cr * C_L * C_gam * ‖M‖ * W ^ ((d : ℝ) - γ) := by
    have h1 := hcr hcfg hz hUz hW1 hWR (by positivity : 0 ≤ C_L * ‖M‖) hL_cd hL_bd_W
    have hg := (hgam hW1).2.1
    dsimp only at h1 hg
    calc _ ≤ C_cr * (C_L * ‖M‖) * energyErr d a_exp W := h1
      _ ≤ C_cr * (C_L * ‖M‖) * (C_gam * W ^ ((d : ℝ) - γ)) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = C_cr * C_L * C_gam * ‖M‖ * W ^ ((d : ℝ) - γ) := by ring
  -- Step 4: Cutoff difference on `D × D`: `stressKernel s W L_ext - stressKernel s (6 * W) L_ext`
  have hcut_diff_bd : |ptsDoubleOn d N N N x x D D (stressKernel s W L_ext) -
        ptsDoubleOn d N N N x x D D (stressKernel s (6 * W) L_ext)| ≤
      C_cut_L * ‖M‖ * W ^ ((d : ℝ) - γ) := by
    let H_c : ℝ → Amb d → Amb d → ℝ := fun c a b =>
      (1 : ℝ) * rieszShellK (s + 2) (c * W) (a - b) * ⟪L_ext a (a - b), a - b⟫_ℝ
    have hi_W := integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hD_meas hD_meas (M := C_L * ‖M‖)
      (stressKernel_measurable s W hL_cd.continuous.measurable) (by positivity) (stressKernel_abs_le (by positivity) hL_bd0)
    have hi_6W := integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hD_meas hD_meas (M := C_L * ‖M‖)
      (stressKernel_measurable s (6 * W) hL_cd.continuous.measurable) (by positivity) (stressKernel_abs_le (by positivity) hL_bd0)
    dsimp only at hi_W hi_6W
    rw [← ptsDoubleOn_sub (K₁ := stressKernel s W L_ext) (K₂ := stressKernel s (6 * W) L_ext)
      (fun i => hi_W.1 (x i)) (fun i => hi_6W.1 (x i))
      (fun j => hi_W.2.1 (x j)) (fun j => hi_6W.2.1 (x j)) hi_W.2.2 hi_6W.2.2]
    have hH_biv : ∀ {c : ℝ}, 1 ≤ c → c ≤ 4 →
        |ptsDoubleOn d N N N x x D D (H_c c)| ≤
          C_bsh * C_ball * C_ball * C_biv * C_L * C_bp * c ^ (-a_exp) * ‖M‖ * W ^ ((d : ℝ) - γ) := fun {c} hc1 hc4 => by
      have hc_pos : 0 < c := by linarith
      have hr_pos : 0 < c * W := mul_pos hc_pos hW_pos
      have hr1 : 1 ≤ c * W := one_le_mul_of_one_le_of_one_le hc1 hW1
      have h8r : 8 * (c * W) ≤ 3 * R := by nlinarith only [hc4, hW_pos, hWR, hc'_le8, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
      have hφ1_bd : ∀ k ≤ 2 * m_ord, ∀ w : Amb d, ‖iteratedFDeriv ℝ k (fun _ : Amb d => (1 : ℝ)) w‖ ≤ 1 * (c * W) ^ (-(k : ℝ)) := fun k _ w => by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [norm_iteratedFDeriv_zero]
        · rw [iteratedFDeriv_const_zero_of_pos hk, norm_zero]; positivity
      have hbiv_c := hbiv hr_pos hW_pos (by nlinarith only [hc4, hW_pos]) (by positivity : 0 ≤ C_L * ‖M‖) zero_le_one
        (contDiff_const : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) (fun _ : Amb d => (1 : ℝ))) hφ1_bd hL_cd hL_bd_W
      have hnet : ∀ A_f : Finset (S d),
          (∀ a ∈ A_f, a ∈ {y : S d | R • (y : Amb d) ∈ D ∧ ∃ y₂ : S d, R • (y₂ : Amb d) ∈ D ∧
            ‖R • (y : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * (c * W)}) →
          (∀ a ∈ A_f, ∀ b ∈ A_f, a ≠ b → (c * W) / R ≤ ‖(a : Amb d) - (b : Amb d)‖) →
          (A_f.card : ℝ) ≤ C_bp * (W / (c * W)) ^ d := fun A_f hAf hsepA => by
        have hsepR : ∀ a ∈ A_f, ∀ b ∈ A_f, a ≠ b → c * W ≤ ‖R • (a : Amb d) - R • (b : Amb d)‖ := fun a ha b hb hab => by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
          exact ((div_le_iff₀ hR_pos).mp (hsepA a ha b hb hab)).trans_eq (mul_comm _ _)
        exact hbp hz hUz hR_pos hW_pos hW_le_cea hr_pos (by nlinarith only [hc4, hW_pos]) A_f (fun a ha => (hAf a ha).1) hsepR
      have hb := hbsh hcfg.hN hp_pos.le hD_cc hD_cc hr1 h8r
        (M_H := C_biv * (C_L * ‖M‖) * 1 * (c * W) ^ (-s)) (N_net := C_bp * (W / (c * W)) ^ d)
        (by positivity) (by positivity) hbiv_c.1 hbiv_c.2.1 hbiv_c.2.2.1
        (fun l hl q => (hbiv_c.2.2.2 l hl q).trans_eq (by ring)) hnet
      have hexp : (c * W) ^ (-s) * (W / (c * W)) ^ d * (c * W) ^ (2 * ((d : ℝ) - p)) =
          c ^ (-a_exp) * W ^ ((d : ℝ) - a_exp) := by
        have hdiv : W / (c * W) = c⁻¹ := by field_simp [hW_pos.ne', hc_pos.ne']
        rw [hdiv, inv_pow, ← Real.rpow_natCast c d, ← Real.rpow_neg hc_pos.le,
          Real.mul_rpow hc_pos.le hW_pos.le, Real.mul_rpow hc_pos.le hW_pos.le]
        calc c ^ (-s) * W ^ (-s) * c ^ (-(d : ℝ)) * (c ^ (2 * ((d : ℝ) - p)) * W ^ (2 * ((d : ℝ) - p)))
            = (c ^ (-s) * c ^ (-(d : ℝ)) * c ^ (2 * ((d : ℝ) - p))) * (W ^ (-s) * W ^ (2 * ((d : ℝ) - p))) := by ring
          _ = c ^ (-s + -(d : ℝ) + 2 * ((d : ℝ) - p)) * W ^ (-s + 2 * ((d : ℝ) - p)) := by
              rw [← Real.rpow_add hc_pos, ← Real.rpow_add hc_pos, ← Real.rpow_add hW_pos]
          _ = c ^ (-a_exp) * W ^ ((d : ℝ) - a_exp) := by congr 2 <;> (dsimp only [a_exp]; ring)
      have hW_gam : W ^ ((d : ℝ) - a_exp) ≤ W ^ ((d : ℝ) - γ) :=
        Real.rpow_le_rpow_of_exponent_le hW1 (by dsimp only [a_exp]; linarith only [hγ_lt_a])
      calc |ptsDoubleOn d N N N x x D D (H_c c)|
          ≤ (C_bsh * C_ball * C_ball * C_biv * C_L * C_bp * ‖M‖) *
              ((c * W) ^ (-s) * (W / (c * W)) ^ d * (c * W) ^ (2 * ((d : ℝ) - p))) := hb.trans_eq (by ring)
        _ = (C_bsh * C_ball * C_ball * C_biv * C_L * C_bp * c ^ (-a_exp) * ‖M‖) * W ^ ((d : ℝ) - a_exp) := by rw [hexp]; ring
        _ ≤ C_bsh * C_ball * C_ball * C_biv * C_L * C_bp * c ^ (-a_exp) * ‖M‖ * W ^ ((d : ℝ) - γ) :=
            mul_le_mul_of_nonneg_left hW_gam (by positivity)
    have hHc_cont : ∀ {c : ℝ}, 0 < c → Continuous (Function.uncurry (H_c c)) := fun {c} hc => by
      have hdiff : Continuous (fun q : Amb d × Amb d => q.1 - q.2) := continuous_fst.sub continuous_snd
      have happ : Continuous (fun q : Amb d × Amb d => L_ext q.1 (q.1 - q.2)) :=
        isBoundedBilinearMap_apply.continuous.comp ((hL_cd.continuous.comp continuous_fst).prodMk hdiff)
      exact (continuous_const.mul ((rieszShellK_contDiff (mul_pos hc hW_pos)).continuous.comp hdiff)).mul (happ.inner hdiff)
    have hi_2 := integrable_cont_prod_sigma (N := N) hD_meas hD_meas (hHc_cont (by norm_num : (0 : ℝ) < 2))
    have hi_4 := integrable_cont_prod_sigma (N := N) hD_meas hD_meas (hHc_cont (by norm_num : (0 : ℝ) < 4))
    dsimp only at hi_2 hi_4
    have hcongr_c : ptsDoubleOn d N N N x x D D (fun a b => stressKernel s W L_ext a b - stressKernel s (6 * W) L_ext a b) =
        ptsDoubleOn d N N N x x D D (fun a b => (-1 : ℝ) * (H_c 2 a b + H_c 4 a b)) := by
      refine ptsDoubleOn_congr (fun y₁ y₂ hy₁ hy₂ _ => ?_) hd
      have h4W : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 4 * W := by
        have htri := norm_add_le (R • (y₁ : Amb d) - R • z) (R • z - R • (y₂ : Amb d))
        rw [norm_sub_rev (R • z)] at htri; simp only [sub_add_sub_cancel] at htri
        linarith only [htri, hD_dist _ hy₁, hD_dist _ hy₂]
      have h1_6W : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (6 * W)) = 1 :=
        stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (by linarith only [h4W, hW_pos]))
      have h1_4W : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (4 * W)) = 1 :=
        stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr h4W)
      have hsb : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W) - 1 =
          -(shellBump (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 * W)) +
            shellBump (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (4 * W))) := by
        rw [← h1_4W]; dsimp only [shellBump]
        have h2a : 2 * (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 * W)) = ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W := by
          field_simp [hW_pos.ne']
        have h2b : 2 * (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (4 * W)) = ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 * W) := by
          field_simp [hW_pos.ne']; ring
        rw [h2a, h2b]; ring
      dsimp only [stressKernel, H_c, rieszShellK]
      rw [h1_6W, show -(s + 2) = -s - 2 by ring]
      calc _ = (stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W) - 1) *
            (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s - 2) *
              ⟪L_ext (R • (y₁ : Amb d)) (R • (y₁ : Amb d) - R • (y₂ : Amb d)), R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫_ℝ) := by ring
        _ = _ := by rw [hsb]; ring
    rw [hcongr_c, ptsDoubleOn_smul (-1 : ℝ),
      ptsDoubleOn_add (K₁ := H_c 2) (K₂ := H_c 4)
        (fun i => hi_2.1 (x i)) (fun i => hi_4.1 (x i))
        (fun j => hi_2.2.1 (x j)) (fun j => hi_4.2.1 (x j)) hi_2.2.2 hi_4.2.2,
      abs_mul, abs_neg, abs_one, one_mul]
    have h2b := hH_biv (c := 2) (by norm_num) (by norm_num)
    have h4b := hH_biv (c := 4) (by norm_num) (by norm_num)
    exact (abs_add_le _ _).trans ((add_le_add h2b h4b).trans_eq (by dsimp only [C_cut_L]; ring))
  -- Step 5: Main term `ptsDoubleOn D D (stressKernel s (6 * W) L_ext)` via `(S7)` + `tanLinErr_double_bound`
  have hmain_bd : |ptsDoubleOn d N N N x x D D (stressKernel s (6 * W) L_ext)| ≤
      s⁻¹ * (C_tr + C_lin * (1 + C_ball * C_ball) * C_vext * (6 : ℝ) ^ ((d : ℝ) - γ)) * ‖M‖ * W ^ ((d : ℝ) - γ) := by
    let K_fv : Amb d → Amb d → ℝ := fun a b =>
      -s * ‖a - b‖ ^ (-s - 2) * ⟪Part4bGeomOps.eaDeformVec d z U R M a - Part4bGeomOps.eaDeformVec d z U R M b, a - b⟫_ℝ
    let K_lin : Amb d → Amb d → ℝ := fun a b =>
      stressChi (‖a - b‖ / (6 * W)) * (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v_ext a b
    let K_fv_ext : Amb d → Amb d → ℝ := fun a b =>
      stressChi (‖a - b‖ / (6 * W)) * (-s) * ‖a - b‖ ^ (-s - 2) * ⟪v_ext a - v_ext b, a - b⟫_ℝ
    have hfv_eq : ptsDoubleOn d N N N x x D D K_fv = ptsDoubleOn d N N N x x D D K_fv_ext := by
      refine ptsDoubleOn_congr (fun y₁ y₂ hy₁ hy₂ _ => ?_) hd
      have h4W : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 4 * W := by
        have htri := norm_add_le (R • (y₁ : Amb d) - R • z) (R • z - R • (y₂ : Amb d))
        rw [norm_sub_rev (R • z)] at htri; simp only [sub_add_sub_cancel] at htri
        linarith only [htri, hD_dist _ hy₁, hD_dist _ hy₂]
      have h1_6W : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (6 * W)) = 1 :=
        stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (by linarith only [h4W, hW_pos]))
      have hv1 : v_ext (R • (y₁ : Amb d)) = Part4bGeomOps.eaDeformVec d z U R M (R • (y₁ : Amb d)) :=
        (hv_all.2.2.1 _ (by linarith only [hD_dist _ hy₁, hW_pos])).self_of_nhds
      have hv2 : v_ext (R • (y₂ : Amb d)) = Part4bGeomOps.eaDeformVec d z U R M (R • (y₂ : Amb d)) :=
        (hv_all.2.2.1 _ (by linarith only [hD_dist _ hy₂, hW_pos])).self_of_nhds
      dsimp only [K_fv, K_fv_ext]; rw [h1_6W, one_mul, hv1, hv2]
    have hlin_rel : (-s) * ptsDoubleOn d N N N x x D D (stressKernel s (6 * W) L_ext) =
        ptsDoubleOn d N N N x x D D K_fv - ptsDoubleOn d N N N x x D D K_lin := by
      have hi_st := integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hD_meas hD_meas (M := C_L * ‖M‖)
        (stressKernel_measurable s (6 * W) hL_cd.continuous.measurable) (by positivity) (stressKernel_abs_le (by positivity) hL_bd0)
      have hK_lin_meas : Measurable (Function.uncurry K_lin) := by
        have hcd_tle := (Part4bGeomOps.tanLinErrKernel_mixed_deriv_bounds (d := d) 0).choose_spec.2
          hR_pos (show (1 : ℝ) ≤ 6 * W by linarith) h6W_le_3R (show (0 : ℝ) < 6 * W by positivity)
          (by linarith) (by positivity : 0 ≤ C_vext * ‖M‖) (show ‖(0 : Amb d)‖ ≤ 2 * R by simp; positivity)
          (show ‖(0 : Amb d) - 0‖ ≤ 4 * (6 * W) by simp; positivity)
          (hv_all.1.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (show 2 * 0 + 2 ≤ 2 * m_ord + 2 by omega))))
          (fun r hr y => hv_all.2.2.2 r (by omega) y)
        have hdiff : Measurable (fun q : Amb d × Amb d => q.1 - q.2) := (continuous_fst.sub continuous_snd).measurable
        have hn : Measurable (fun q : Amb d × Amb d => ‖q.1 - q.2‖) := continuous_norm.measurable.comp hdiff
        exact (((stressChi_contDiff.continuous.measurable.comp (hn.div_const (6 * W))).mul measurable_const).mul
          (hn.pow_const (-s - 2))).mul hcd_tle.1.continuous.measurable
      have hK_lin_dom : ∀ a b : Amb d,
          |K_lin a b| ≤ (s * (7 * (C_vext * ‖M‖) * (6 * W)⁻¹ * (12 * W) ^ 2 * (1 + 12 * W / R) +
            C_L * ‖M‖ + 2 * (C_vext * ‖M‖ * (6 * W)))) * ‖a - b‖ ^ (-s) := fun a b => by
        -- Clean uniform bound on `‖a - b‖ ≤ 12 * W` via `stressChi` support and `tanLinErrKernel` definition
        by_cases h12 : 12 * W ≤ ‖a - b‖
        · dsimp only [K_lin]
          rw [stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith only [h12]), zero_mul, zero_mul, zero_mul, abs_zero]
          positivity
        · push Not at h12
          by_cases hab : a = b
          · subst hab; dsimp only [K_lin]; simp [Part4bGeomOps.tanLinErrKernel]; positivity
          · have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
            have hchi : |stressChi (‖a - b‖ / (6 * W))| ≤ 1 := by
              rw [abs_of_nonneg (stressChi_nonneg _)]; exact stressChi_le_one _
            have htle : |Part4bGeomOps.tanLinErrKernel R v_ext a b| ≤
                (7 * (C_vext * ‖M‖) * (6 * W)⁻¹ * (12 * W) ^ 2 * (1 + 12 * W / R) +
                 C_L * ‖M‖ + 2 * (C_vext * ‖M‖ * (6 * W))) * ‖a - b‖ ^ 2 := by
              by_cases ha2R : ‖a‖ ≤ 2 * R
              · have h1 := Part4bGeomOps.tanLinErrKernel_pointwise_unrestricted_le convex_univ hR_pos
                  (show (1 : ℝ) ≤ 6 * W by linarith) h6W_le_3R (by positivity : 0 ≤ C_vext * ‖M‖)
                  (Set.mem_univ a) (Set.mem_univ b) ha2R
                  (by have := hv_all.2.2.2 1 (by omega) a; simpa using this)
                  (fun y _ => by
                    have h2 := hv_all.2.2.2 2 (by omega) y
                    rw [show (1 : ℝ) - ((2 : ℕ) : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one] at h2
                    exact h2)
                have h2 : ‖a - b‖ ^ 3 * (1 + ‖a - b‖ / R) ≤ (12 * W) * (1 + 12 * W / R) * ‖a - b‖ ^ 2 := by
                  have hrat : 1 + ‖a - b‖ / R ≤ 1 + 12 * W / R := by gcongr
                  calc ‖a - b‖ ^ 3 * (1 + ‖a - b‖ / R) = (‖a - b‖ * (1 + ‖a - b‖ / R)) * ‖a - b‖ ^ 2 := by ring
                    _ ≤ ((12 * W) * (1 + 12 * W / R)) * ‖a - b‖ ^ 2 :=
                        mul_le_mul_of_nonneg_right (mul_le_mul h12.le hrat (by positivity) (by positivity)) (sq_nonneg _)
                have h12_1 : (12 * W : ℝ) ≤ (12 * W) ^ 2 := by nlinarith only [hW1]
                calc |Part4bGeomOps.tanLinErrKernel R v_ext a b|
                    ≤ 7 * (C_vext * ‖M‖) * (6 * W)⁻¹ * ((12 * W) * (1 + 12 * W / R) * ‖a - b‖ ^ 2) :=
                      h1.trans (by rw [mul_assoc (7 * (C_vext * ‖M‖) * (6 * W)⁻¹)]; exact mul_le_mul_of_nonneg_left h2 (by positivity))
                  _ ≤ (7 * (C_vext * ‖M‖) * (6 * W)⁻¹ * (12 * W) ^ 2 * (1 + 12 * W / R)) * ‖a - b‖ ^ 2 := by
                      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h12_1 (show 0 ≤ (1 + 12 * W / R) * ‖a - b‖ ^ 2 by positivity))
                        (show 0 ≤ 7 * (C_vext * ‖M‖) * (6 * W)⁻¹ by positivity)
                      linarith only [this, show 7 * (C_vext * ‖M‖) * (6 * W)⁻¹ * ((12 * W) * (1 + 12 * W / R) * ‖a - b‖ ^ 2) =
                        7 * (C_vext * ‖M‖) * (6 * W)⁻¹ * (12 * W * ((1 + 12 * W / R) * ‖a - b‖ ^ 2)) by ring,
                        show 7 * (C_vext * ‖M‖) * (6 * W)⁻¹ * ((12 * W) ^ 2 * ((1 + 12 * W / R) * ‖a - b‖ ^ 2)) =
                        (7 * (C_vext * ‖M‖) * (6 * W)⁻¹ * (12 * W) ^ 2 * (1 + 12 * W / R)) * ‖a - b‖ ^ 2 by ring]
                  _ ≤ _ := mul_le_mul_of_nonneg_right
                      (by linarith only [show 0 ≤ C_L * ‖M‖ by positivity, show 0 ≤ 2 * (C_vext * ‖M‖ * (6 * W)) by positivity])
                      (sq_nonneg _)
              · push Not at ha2R
                -- Outside `‖a‖ ≤ 2 * R`, `‖a - R•z‖ > R ≥ 6*W` and `‖b - R•z‖ > R - 12*W ≥ 6*W`, so `v_ext = 0` on segment `[b, a]`!
                have hseg0 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 6 * W < ‖(a - τ • (a - b)) - R • z‖ := fun τ hτ => by
                  have h1 : ‖a - R • z‖ > R := by
                    have htri := norm_add_le (a - R • z) (R • z)
                    rw [sub_add_cancel, hRz_norm] at htri; linarith only [htri, ha2R]
                  have h2 : ‖τ • (a - b)‖ ≤ 12 * W := by
                    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
                    calc τ * ‖a - b‖ ≤ 1 * (12 * W) := mul_le_mul hτ.2 h12.le (norm_nonneg _) zero_le_one
                      _ = 12 * W := one_mul _
                  have htri := norm_add_le ((a - τ • (a - b)) - R • z) (τ • (a - b))
                  have hsimp : ((a - τ • (a - b)) - R • z) + τ • (a - b) = a - R • z := by abel
                  rw [hsimp] at htri
                  nlinarith only [htri, h1, h2, hWR, hc'_le8, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
                have hzero_k : Part4bGeomOps.tanLinErrKernel R v_ext a b = 0 := by
                  have hopen : IsOpen {w : Amb d | 6 * W < ‖w - R • z‖} :=
                    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
                  have ha_gt : 6 * W < ‖a - R • z‖ := by
                    have := hseg0 0 ⟨le_rfl, zero_le_one⟩; simpa using this
                  have heva : v_ext =ᶠ[𝓝 a] fun _ => (0 : Amb d) :=
                    Filter.eventually_of_mem (hopen.mem_nhds ha_gt) fun w hw => hv_all.2.1 w hw
                  have hfa : fderiv ℝ v_ext a = 0 := by rw [heva.fderiv_eq, fderiv_const_apply]
                  have hint0 : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
                      (1 - τ) * ⟪iteratedFDeriv ℝ 2 v_ext (a - τ • (a - b)) ![a - b, a - b], a - b⟫_ℝ = 0 := fun τ hτ => by
                    have hevt : v_ext =ᶠ[𝓝 (a - τ • (a - b))] fun _ => (0 : Amb d) :=
                      Filter.eventually_of_mem (hopen.mem_nhds (hseg0 τ hτ)) fun w hw => hv_all.2.1 w hw
                    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hevt 2).eq_of_nhds,
                      iteratedFDeriv_const_zero_of_pos (by omega : 0 < 2)]; simp
                  have hint_eq : ∫ τ in (0 : ℝ)..1, (1 - τ) * ⟪iteratedFDeriv ℝ 2 v_ext (a - τ • (a - b)) ![a - b, a - b], a - b⟫_ℝ = 0 := by
                    rw [intervalIntegral.integral_of_le zero_le_one]
                    have hcongr : Set.EqOn (fun τ => (1 - τ) * ⟪iteratedFDeriv ℝ 2 v_ext (a - τ • (a - b)) ![a - b, a - b], a - b⟫_ℝ)
                        (fun _ => (0 : ℝ)) (Set.Ioc 0 1) := fun τ hτ => hint0 τ ⟨hτ.1.le, hτ.2⟩
                    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_zero]
                  dsimp only [Part4bGeomOps.tanLinErrKernel]; rw [hint_eq, hfa]; simp
                rw [hzero_k, abs_zero]; positivity
            have hpow : ‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2 = ‖a - b‖ ^ (-s) := by
              rw [← Real.rpow_natCast ‖a - b‖ 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
            dsimp only [K_lin]
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hs_pos,
              abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            calc |stressChi (‖a - b‖ / (6 * W))| * s * ‖a - b‖ ^ (-s - 2) * |Part4bGeomOps.tanLinErrKernel R v_ext a b|
                ≤ 1 * s * ‖a - b‖ ^ (-s - 2) *
                    ((7 * (C_vext * ‖M‖) * (6 * W)⁻¹ * (12 * W) ^ 2 * (1 + 12 * W / R) +
                      C_L * ‖M‖ + 2 * (C_vext * ‖M‖ * (6 * W))) * ‖a - b‖ ^ 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hchi hs_pos.le) (Real.rpow_nonneg (norm_nonneg _) _))
                    htle (abs_nonneg _) (by positivity)
              _ = _ := by rw [← hpow]; ring
      have hi_lin := integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hD_meas hD_meas hK_lin_meas (by positivity) hK_lin_dom
      dsimp only at hi_lin
      rw [hfv_eq, ← ptsDoubleOn_smul (-s) (stressKernel s (6 * W) L_ext)]
      have hsub_eq : ptsDoubleOn d N N N x x D D (fun a b => (-s) * stressKernel s (6 * W) L_ext a b) +
            ptsDoubleOn d N N N x x D D K_lin =
          ptsDoubleOn d N N N x x D D K_fv_ext := by
        have hi_sm1 : ∀ i : Fin N, Integrable (fun y : S d => D.indicator (fun b => (-s) * stressKernel s (6 * W) L_ext (R • (x i : Amb d)) b) (R • (y : Amb d))) (sigma d) :=
          fun i => ((hi_st.1 (x i)).const_mul (-s)).congr (Eventually.of_forall fun y => by
            change (-s) * D.indicator (stressKernel s (6 * W) L_ext (R • (x i : Amb d))) (R • (y : Amb d)) =
              D.indicator (fun b => (-s) * stressKernel s (6 * W) L_ext (R • (x i : Amb d)) b) (R • (y : Amb d))
            by_cases hy : R • (y : Amb d) ∈ D
            · simp only [Set.indicator_of_mem hy]
            · simp only [Set.indicator_of_notMem hy, mul_zero])
        have hi_sm2 : ∀ j : Fin N, Integrable (fun y : S d => D.indicator (fun a => (-s) * stressKernel s (6 * W) L_ext a (R • (x j : Amb d))) (R • (y : Amb d))) (sigma d) :=
          fun j => ((hi_st.2.1 (x j)).const_mul (-s)).congr (Eventually.of_forall fun y => by
            change (-s) * D.indicator (fun a => stressKernel s (6 * W) L_ext a (R • (x j : Amb d))) (R • (y : Amb d)) =
              D.indicator (fun a => (-s) * stressKernel s (6 * W) L_ext a (R • (x j : Amb d))) (R • (y : Amb d))
            by_cases hy : R • (y : Amb d) ∈ D
            · simp only [Set.indicator_of_mem hy]
            · simp only [Set.indicator_of_notMem hy, mul_zero])
        have hi_smp : Integrable (fun p : S d × S d => D.indicator (fun a => D.indicator (fun b => (-s) * stressKernel s (6 * W) L_ext a b) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) :=
          (hi_st.2.2.const_mul (-s)).congr (Eventually.of_forall fun p => by
            change (-s) * D.indicator (fun a => D.indicator (stressKernel s (6 * W) L_ext a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)) =
              D.indicator (fun a => D.indicator (fun b => (-s) * stressKernel s (6 * W) L_ext a b) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))
            by_cases h1 : R • (p.1 : Amb d) ∈ D
            · by_cases h2 : R • (p.2 : Amb d) ∈ D
              · simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
              · simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, mul_zero]
            · simp only [Set.indicator_of_notMem h1, mul_zero])
        rw [← ptsDoubleOn_add (K₁ := fun a b => (-s) * stressKernel s (6 * W) L_ext a b) (K₂ := K_lin)
          hi_sm1 (fun i => hi_lin.1 (x i)) hi_sm2 (fun j => hi_lin.2.1 (x j)) hi_smp hi_lin.2.2]
        refine ptsDoubleOn_congr (fun y₁ y₂ _ _ _ => ?_) hd
        have h1n : ‖R • (y₁ : Amb d)‖ = R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₁.2, mul_one]
        have h2n : ‖R • (y₂ : Amb d)‖ = R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₂.2, mul_one]
        have ht := Part4bGeomOps.tanLinErrKernel_eq_on_sphere h1n h2n hR_pos
          (hv_all.1.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (show 2 ≤ 2 * m_ord + 2 by omega))))
        dsimp only [stressKernel, K_lin, K_fv_ext, L_ext]
        rw [← ht]; ring
      linarith only [hsub_eq]
    have htr_bd := htr hcfg hz hUz hW1 hWR M hM_st hM_tr
    have hlin_bd := hlin hcfg hD_cc hD_cc hRz_norm (show (1 : ℝ) ≤ 6 * W by linarith) h6W_le_3R
      (by positivity : 0 ≤ C_vext * ‖M‖) hv_all.1 (fun y hy => hv_all.2.1 y (by linarith only [hy, hW_pos]))
      hv_all.2.2.2
    dsimp only at htr_bd hlin_bd
    have h6W_pow : (6 * W) ^ ((d : ℝ) - γ) = (6 : ℝ) ^ ((d : ℝ) - γ) * W ^ ((d : ℝ) - γ) :=
      Real.mul_rpow (by norm_num) hW_pos.le
    rw [h6W_pow] at hlin_bd
    have habs_s : s * |ptsDoubleOn d N N N x x D D (stressKernel s (6 * W) L_ext)| ≤
        (C_tr + C_lin * (1 + C_ball * C_ball) * C_vext * (6 : ℝ) ^ ((d : ℝ) - γ)) * ‖M‖ * W ^ ((d : ℝ) - γ) := by
      have h1 : s * |ptsDoubleOn d N N N x x D D (stressKernel s (6 * W) L_ext)| =
          |(-s) * ptsDoubleOn d N N N x x D D (stressKernel s (6 * W) L_ext)| := by
        rw [abs_mul, abs_neg, abs_of_pos hs_pos]
      rw [h1, hlin_rel]
      calc |ptsDoubleOn d N N N x x D D K_fv - ptsDoubleOn d N N N x x D D K_lin|
          ≤ |ptsDoubleOn d N N N x x D D K_fv| + |ptsDoubleOn d N N N x x D D K_lin| := abs_sub _ _
        _ ≤ C_tr * ‖M‖ * W ^ ((d : ℝ) - γ) +
            C_lin * (1 + C_ball * C_ball) * (C_vext * ‖M‖) * ((6 : ℝ) ^ ((d : ℝ) - γ) * W ^ ((d : ℝ) - γ)) := by
            exact add_le_add htr_bd hlin_bd
        _ = _ := by ring
    calc |ptsDoubleOn d N N N x x D D (stressKernel s (6 * W) L_ext)|
        = s⁻¹ * (s * |ptsDoubleOn d N N N x x D D (stressKernel s (6 * W) L_ext)|) := by field_simp [hs_pos.ne']
      _ ≤ s⁻¹ * ((C_tr + C_lin * (1 + C_ball * C_ball) * C_vext * (6 : ℝ) ^ ((d : ℝ) - γ)) * ‖M‖ * W ^ ((d : ℝ) - γ)) :=
          mul_le_mul_of_nonneg_left habs_s (by positivity)
      _ = _ := by ring
  -- Step 6: Combine Steps 3, 4, 5
  rw [hrem_eq]
  have hDD_bd : |ptsDoubleOn d N N N x x D D (stressKernel s W L_ext)| ≤
      (C_cut_L + s⁻¹ * (C_tr + C_lin * (1 + C_ball * C_ball) * C_vext * (6 : ℝ) ^ ((d : ℝ) - γ))) *
        ‖M‖ * W ^ ((d : ℝ) - γ) := by
    have htri := abs_sub_abs_le_abs_sub (ptsDoubleOn d N N N x x D D (stressKernel s W L_ext))
      (ptsDoubleOn d N N N x x D D (stressKernel s (6 * W) L_ext))
    linarith only [htri, hcut_diff_bd, hmain_bd]
  calc |ptsDoubleOn d N N N x x D D (stressKernel s W L_ext) + ptsDoubleOn d N N N x x D Dᶜ (stressKernel s W L_ext)|
      ≤ |ptsDoubleOn d N N N x x D D (stressKernel s W L_ext)| +
        |ptsDoubleOn d N N N x x D Dᶜ (stressKernel s W L_ext)| := abs_add_le _ _
    _ ≤ (C_cr * C_L * C_gam + C_cut_L +
          s⁻¹ * (C_tr + C_lin * (1 + C_ball * C_ball) * C_vext * (6 : ℝ) ^ ((d : ℝ) - γ))) *
        ‖M‖ * W ^ ((d : ℝ) - γ) := by linarith only [hDD_bd, hcross_bd]
    _ ≤ C_opL * ‖M‖ * W ^ ((d : ℝ) - γ) := by
        dsimp only [C_opL]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg M)) (by positivity)

/-! ## Section 2: Master `(S9)` Transported Equal-Area Ball Bound and Averaged Tensor Bound -/

/-- `(S9)`: For any symmetric-tangent `M` at `z`, `|stressRem W (1_D • opA (R⁻¹ • ·) z M)| ≤ C_S9 * ‖M‖ * W ^ (d - γ)`. -/
theorem stressRem_indicator_opA_bound {d : ℕ} (hd : 2 ≤ d) {s p γ : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2))
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_S9 : ℝ, 0 < C_S9 ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (M : Amb d →L[ℝ] Amb d),
        Part4bGeomOps.IsSymmTan 1 z M →
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let D : Set (Amb d) := eaBall d z U R W
        |stressRem d N x s W (D.indicator (fun y => Part4bGeomOps.opA d (R⁻¹ • y) z M))| ≤
          C_S9 * ‖M‖ * W ^ ((d : ℝ) - γ) := by
  obtain ⟨C_id, hC_id, hid⟩ := stressRem_indicator_tanId_bound hd hs_gt hsd hp_lo hp_hi hγ_pos hγ_hi m_ord hm_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_opL, hC_opL, hopL⟩ := stressRem_indicator_opL_bound hd hs_gt hsd hp_lo hp_hi hγ_pos hγ_hi m_ord hm_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_ev, hC_ev, hev⟩ := Part4bGeomOps.eaDeformVec_contDiff_bounds hd 1
  obtain ⟨C_ball, hC_ball, hball_cc⟩ := clipped_count_eaBall hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  set K_tr : ℝ := ((d + 1 : ℕ) : ℝ) / (d : ℝ)
  set C_S9 : ℝ := C_opL * (1 + K_tr) + C_id * K_tr + 1
  refine ⟨C_S9, by positivity, fun {N x} hcfg {z} hz {U} hUz {W} hW1 hWR M hM_st => ?_⟩
  intro R D
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith only [hWR, hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
  have hD_meas : MeasurableSet D := (hball_cc hcfg hz hUz hW1 hWR).1
  have hD_dist : ∀ y ∈ D, ‖y - R • z‖ ≤ 2 * W := fun y hy => eaBall_dist_le hd hz hUz hR_pos hW_le_cea hy
  set c_tr : ℝ := Part4bGeomOps.tensorTrace M / (d : ℝ)
  set M_0 : Amb d →L[ℝ] Amb d := M - c_tr • Part4bGeomOps.tanId 1 z
  have htr_abs : |c_tr| ≤ K_tr * ‖M‖ := by
    have htr_le : |Part4bGeomOps.tensorTrace M| ≤ ((d + 1 : ℕ) : ℝ) * ‖M‖ := by
      unfold Part4bGeomOps.tensorTrace
      calc |∑ i : Fin (d + 1), ⟪M (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ|
          ≤ ∑ i : Fin (d + 1), |⟪M (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (d + 1), ‖M‖ := Finset.sum_le_sum fun i _ => by
            have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
            calc |⟪M (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ|
                ≤ ‖M (EuclideanSpace.single i 1)‖ * ‖EuclideanSpace.single i 1‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖M‖ * ‖EuclideanSpace.single i 1‖) * ‖EuclideanSpace.single i 1‖ :=
                  mul_le_mul_of_nonneg_right (M.le_opNorm _) (norm_nonneg _)
              _ = ‖M‖ := by rw [h1]; ring
        _ = ((d + 1 : ℕ) : ℝ) * ‖M‖ := by simp [Finset.sum_const, nsmul_eq_mul]
    dsimp only [c_tr, K_tr]; rw [abs_div, abs_of_pos hd_pos, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right htr_le hd_pos.le
  have hM0_norm : ‖M_0‖ ≤ (1 + K_tr) * ‖M‖ := by
    have htan1 : ‖Part4bGeomOps.tanId 1 z‖ ≤ 1 := Part4bGeomOps.tanId_opNorm_le_one hz one_pos
    calc ‖M - c_tr • Part4bGeomOps.tanId 1 z‖
        ≤ ‖M‖ + ‖c_tr • Part4bGeomOps.tanId 1 z‖ := norm_sub_le _ _
      _ = ‖M‖ + |c_tr| * ‖Part4bGeomOps.tanId 1 z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖M‖ + (K_tr * ‖M‖) * 1 := add_le_add le_rfl (mul_le_mul htr_abs htan1 (norm_nonneg _) (by positivity))
      _ = (1 + K_tr) * ‖M‖ := by ring
  have hM0_st : Part4bGeomOps.IsSymmTan 1 z M_0 :=
    Part4bGeomOps.isSymmTan_sub hM_st (Part4bGeomOps.isSymmTan_smul c_tr (Part4bGeomOps.tanId_isSymmTan hz one_pos))
  have hM0_tr : Part4bGeomOps.tensorTrace M_0 = 0 := by
    rw [Part4bGeomOps.tensorTrace_sub, Part4bGeomOps.tensorTrace_smul, Part4bGeomOps.tensorTrace_tanId hz one_pos]
    dsimp only [c_tr]; field_simp [hd_pos.ne']; ring
  -- Split `1_D • opA (R⁻¹ • y) z M = 1_D • opL (R⁻¹ • y) z M_0 + c_tr • (1_D • tanId R y)`
  let A_L : Amb d → (Amb d →L[ℝ] Amb d) := D.indicator (fun y => Part4bGeomOps.opL d (R⁻¹ • y) z M_0)
  let A_I : Amb d → (Amb d →L[ℝ] Amb d) := D.indicator (Part4bGeomOps.tanId R)
  have hsplit_opA : (D.indicator (fun y => Part4bGeomOps.opA d (R⁻¹ • y) z M)) =
      fun y => A_L y + c_tr • A_I y := funext fun y => by
    dsimp only [A_L, A_I]
    by_cases hy : y ∈ D
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Set.indicator_of_mem hy,
        Part4bGeomOps.opA, ← Part4bGeomOps.tanId_scale hR_pos.ne']
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; ext u; simp
  -- Measurability & uniform norm bounds for `A_L` and `c_tr • A_I`
  have hAI_meas : Measurable A_I :=
    (Part4bGeomOps.tanId_contDiff R).continuous.measurable.indicator hD_meas
  have hAI_bd : ∀ y : Amb d, ‖A_I y‖ ≤ 1 := fun y => by
    dsimp only [A_I]
    by_cases hy : y ∈ D
    · rw [Set.indicator_of_mem hy]
      obtain ⟨u, hu, rfl⟩ := hy
      have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hyn : ‖Part4aEqualAreaAndDiv.eaChart d z U R u‖ = R :=
        Part4aEqualAreaAndDiv.eaChart_norm d hd hz hUz hR_pos (by
          unfold Part4aEqualAreaAndDiv.c_ea at hW_le_cea
          linarith [huW, hW_le_cea, Real.sqrt_pos.mpr (Part4aEqualAreaAndDiv.delta_ea_pos d hd)])
      exact Part4bGeomOps.tanId_opNorm_le_one hyn hR_pos
    · rw [Set.indicator_of_notMem hy, norm_zero]; exact zero_le_one
  have hAL_meas_bd : Measurable A_L ∧ ∃ M_L : ℝ, 0 ≤ M_L ∧ ∀ y : Amb d, ‖A_L y‖ ≤ M_L := by
    -- Use `v_ext` and `L_ext = symTanDiff R v_ext` (globally continuous!) agreeing with `opL` on `D`
    obtain ⟨C_v0, hC_v0, hv0⟩ := eaDeformVec_cutoff_ext_bounds hd 2
    obtain ⟨C_s0, hC_s0, hs0⟩ := Part4bGeomOps.symTanDiff_contDiff_and_bounds (d := d) 0
    let v0 : Amb d → Amb d := fun y => stressChi (‖y - R • z‖ / (3 * W)) • Part4bGeomOps.eaDeformVec d z U R M_0 y
    let L0 : Amb d → (Amb d →L[ℝ] Amb d) := Part4bGeomOps.symTanDiff R v0
    have hv0_a := hv0 hz hUz hR_pos hW1 hWR M_0; dsimp only at hv0_a
    have hRz_n : ‖R • z‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, hz, mul_one]
    have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
    have h6W_3R : 6 * W ≤ 3 * R := by nlinarith only [hWR, hc'_le8, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
    have hs0_a := hs0 hR_pos hRz_n (show (1 : ℝ) ≤ 6 * W by linarith) h6W_3R (by positivity)
      (hv0_a.1.of_le (by norm_num)) (fun j hj y => hv0_a.2.2.2 j (by omega) y) hv0_a.2.1
    have hAL_eq : A_L = D.indicator L0 := funext fun y => by
      dsimp only [A_L]
      by_cases hy : y ∈ D
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        have h2W := hD_dist y hy
        have hfd : fderiv ℝ v0 y = fderiv ℝ (Part4bGeomOps.eaDeformVec d z U R M_0) y :=
          (hv0_a.2.2.1 y (by linarith only [h2W, hW_pos])).fderiv_eq
        dsimp only [L0, Part4bGeomOps.symTanDiff]; rw [hfd]
        exact (Part4bGeomOps.opL_eq_symTanDiff_scale hd hz hUz hR_pos M_0
          (by nlinarith only [h2W, hWR, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos])).symm
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
    rw [hAL_eq]
    refine ⟨hs0_a.1.continuous.measurable.indicator hD_meas, C_s0 * (C_v0 * ‖M_0‖), by positivity, fun y => ?_⟩
    by_cases hy : y ∈ D
    · rw [Set.indicator_of_mem hy]; have h0 := hs0_a.2.2 0 le_rfl y; simpa [norm_iteratedFDeriv_zero] using h0
    · rw [Set.indicator_of_notMem hy, norm_zero]; positivity
  obtain ⟨hAL_meas, M_L, hML_nn, hAL_bd⟩ := hAL_meas_bd
  rw [hsplit_opA, stressRem_add hd hcfg.hN hsd (A₁ := A_L) (A₂ := fun y => c_tr • A_I y)
    hML_nn (abs_nonneg c_tr) hAL_meas (hAI_meas.const_smul c_tr)
    hAL_bd (fun y => by rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul_of_nonneg_left (hAI_bd y) (abs_nonneg _)).trans_eq (mul_one _)),
    stressRem_smul]
  have hbL := hopL hcfg hz hUz hW1 hWR M_0 hM0_st hM0_tr
  have hbI := hid hcfg hz hUz hW1 hWR
  dsimp only at hbL hbI
  calc |stressRem d N x s W A_L + c_tr * stressRem d N x s W A_I|
      ≤ |stressRem d N x s W A_L| + |c_tr| * |stressRem d N x s W A_I| := by
        calc _ ≤ |stressRem d N x s W A_L| + |c_tr * stressRem d N x s W A_I| := abs_add_le _ _
          _ = _ := by rw [abs_mul]
    _ ≤ C_opL * ‖M_0‖ * W ^ ((d : ℝ) - γ) + (K_tr * ‖M‖) * (C_id * W ^ ((d : ℝ) - γ)) := by
        exact add_le_add hbL (mul_le_mul htr_abs hbI (abs_nonneg _) (by positivity))
    _ ≤ C_opL * ((1 + K_tr) * ‖M‖) * W ^ ((d : ℝ) - γ) + (K_tr * ‖M‖) * (C_id * W ^ ((d : ℝ) - γ)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM0_norm hC_opL.le) (by positivity)) le_rfl
    _ = (C_opL * (1 + K_tr) + C_id * K_tr) * ‖M‖ * W ^ ((d : ℝ) - γ) := by ring
    _ ≤ C_S9 * ‖M‖ * W ^ ((d : ℝ) - γ) := by
        dsimp only [C_S9]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg M)) (by positivity)

/-! ## Section 3: Fubini Swap and Averaged Stress Tensor Bound `stressRem_ballAvgOp_bound` -/

/-- Helper: Fubini swap for `stressRem` of a jointly measurable, uniformly bounded family
`F : S d → Amb d → (Amb d →L[ℝ] Amb d)`. -/
private lemma stressRem_integral_swap {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (x : Fin N → S d) {s W M_F : ℝ} (hsd : s < (d : ℝ)) (hM_F : 0 ≤ M_F)
    (F : S d → Amb d → (Amb d →L[ℝ] Amb d))
    (hF_meas : Measurable (fun p : S d × S d => F p.1 ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 : Amb d))))
    (hF_bd : ∀ z y : S d, ‖F z ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))‖ ≤ M_F) :
    stressRem d N x s W (fun a => ∫ z : S d, F z a ∂(sigma d)) =
      ∫ z : S d, stressRem d N x s W (F z) ∂(sigma d) := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have : CompleteSpace (Amb d →L[ℝ] Amb d) := Part4bGeomOps.completeSpace_clm_amb d
  have hR_pos : 0 < R := scaleR_pos hN
  have hF_int_z : ∀ y : S d, Integrable (fun z : S d => F z (R • (y : Amb d))) (sigma d) := fun y =>
    (integrable_const M_F).mono'
      (hF_meas.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : S d => y)))).aestronglyMeasurable
      (Eventually.of_forall fun z => hF_bd z y)
  -- Helper: linear functionals commute with Bochner integral `∫ z, F z (R • y)`
  have hquad_int : ∀ (y : S d) (w : Amb d),
      ⟪(∫ z : S d, F z (R • (y : Amb d)) ∂(sigma d)) w, w⟫_ℝ =
      ∫ z : S d, ⟪F z (R • (y : Amb d)) w, w⟫_ℝ ∂(sigma d) := fun y w => by
    let φ : (Amb d →L[ℝ] Amb d) →L[ℝ] ℝ :=
      (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ (Amb d) w)
    have h1 := φ.integral_comp_comm (hF_int_z y)
    simpa [φ, real_inner_comm] using h1.symm
  have htr_int : ∀ y : S d,
      Part4bGeomOps.tensorTrace (∫ z : S d, F z (R • (y : Amb d)) ∂(sigma d)) =
      ∫ z : S d, Part4bGeomOps.tensorTrace (F z (R • (y : Amb d))) ∂(sigma d) := fun y => by
    unfold Part4bGeomOps.tensorTrace
    have hci : ∀ i : Fin (d + 1), Integrable (fun z : S d =>
        ⟪F z (R • (y : Amb d)) (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ) (sigma d) := fun i => by
      let φ : (Amb d →L[ℝ] Amb d) →L[ℝ] ℝ :=
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp (ContinuousLinearMap.apply ℝ (Amb d) (EuclideanSpace.single i (1 : ℝ)))
      have h1 := φ.integrable_comp (hF_int_z y)
      simpa [φ, real_inner_comm] using h1
    rw [integral_finsetSum Finset.univ (fun i _ => hci i)]
    refine Finset.sum_congr rfl fun i _ => hquad_int y (EuclideanSpace.single i (1 : ℝ))
  have hker_int : ∀ y₁ y₂ : S d,
      stressKernel s W (fun a => ∫ z : S d, F z a ∂(sigma d)) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
      ∫ z : S d, stressKernel s W (F z) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) := fun y₁ y₂ => by
    dsimp only [stressKernel]
    rw [hquad_int y₁ (R • (y₁ : Amb d) - R • (y₂ : Amb d)), ← integral_const_mul]
  -- Dominating Riesz integrability on `S d` and `S d × S d`
  have hi_rz := integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
    (K := fun a b : Amb d => M_F * ‖a - b‖ ^ (-s)) (M := M_F)
    (measurable_const.mul ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
    hM_F (fun a b => by rw [abs_mul, abs_of_nonneg hM_F, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
  dsimp only at hi_rz
  have hker_abs : ∀ z y₁ y₂ : S d,
      |stressKernel s W (F z) (R • (y₁ : Amb d)) (R • (y₂ : Amb d))| ≤
      M_F * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s) := fun z y₁ y₂ => by
    by_cases h12 : y₁ = y₂
    · subst h12; rw [stressKernel_self, abs_zero]; positivity
    · have hab : R • (y₁ : Amb d) ≠ R • (y₂ : Amb d) := fun h => h12 (Subtype.ext (smul_right_injective (Amb d) hR_pos.ne' h))
      have hpos : 0 < ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      have hchi : |stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W)| ≤ 1 := by
        rw [abs_of_nonneg (stressChi_nonneg _)]; exact stressChi_le_one _
      have hinn : |⟪F z (R • (y₁ : Amb d)) (R • (y₁ : Amb d) - R • (y₂ : Amb d)), R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫_ℝ| ≤
          M_F * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2 := by
        calc _ ≤ ‖F z (R • (y₁ : Amb d)) (R • (y₁ : Amb d) - R • (y₂ : Amb d))‖ * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (M_F * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖) * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ :=
              mul_le_mul_of_nonneg_right ((F z _).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hF_bd z y₁) (norm_nonneg _))) (norm_nonneg _)
          _ = _ := by ring
      have hpow : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s - 2) * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2 =
          ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
      dsimp only [stressKernel]
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc _ ≤ 1 * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s - 2) * (M_F * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hchi (Real.rpow_nonneg (norm_nonneg _) _)) hinn (abs_nonneg _) (by positivity)
        _ = M_F * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s) := by rw [← hpow]; ring
  have hker_meas3 : Measurable (fun q : S d × (S d × S d) =>
      stressKernel s W (F q.1) (R • (q.2.1 : Amb d)) (R • (q.2.2 : Amb d))) := by
    have hdiff : Measurable (fun q : S d × (S d × S d) => R • (q.2.1 : Amb d) - R • (q.2.2 : Amb d)) :=
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).const_smul R).sub
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).const_smul R)).measurable
    have hn : Measurable (fun q : S d × (S d × S d) => ‖R • (q.2.1 : Amb d) - R • (q.2.2 : Amb d)‖) :=
      continuous_norm.measurable.comp hdiff
    have hF3 : Measurable (fun q : S d × (S d × S d) => F q.1 (R • (q.2.1 : Amb d))) :=
      hF_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have happ : Measurable (fun q : S d × (S d × S d) => F q.1 (R • (q.2.1 : Amb d)) (R • (q.2.1 : Amb d) - R • (q.2.2 : Amb d))) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp (hF3.prodMk hdiff)
    exact ((stressChi_contDiff.continuous.measurable.comp (hn.div_const W)).mul (hn.pow_const (-s - 2))).mul
      (continuous_inner.measurable.comp (happ.prodMk hdiff))
  -- Joint integrability for each term
  have hI1_int : ∀ i j : Fin N, Integrable (fun z : S d => if i = j then (0 : ℝ) else
      stressKernel s W (F z) (R • (x i : Amb d)) (R • (x j : Amb d))) (sigma d) := fun i j => by
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ite_false]
      refine (integrable_const (M_F * ‖R • (x i : Amb d) - R • (x j : Amb d)‖ ^ (-s))).mono'
        (hker_meas3.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : S d => (x i, x j))))).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hker_abs z (x i) (x j))
  have hI2_prod : ∀ i : Fin N, Integrable (fun p : S d × S d =>
      stressKernel s W (F p.1) (R • (x i : Amb d)) (R • (p.2 : Amb d))) ((sigma d).prod (sigma d)) := fun i => by
    have hdom1 : Integrable (fun y : S d => M_F * ‖R • (x i : Amb d) - R • (y : Amb d)‖ ^ (-s)) (sigma d) :=
      (hi_rz.1 (x i)).congr (Eventually.of_forall fun _ => by simp only [Set.indicator_univ]; rfl)
    refine (hdom1.comp_snd (sigma d)).mono'
      (hker_meas3.comp (measurable_fst.prodMk
        ((measurable_const : Measurable (fun _ : S d × S d => x i)).prodMk measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hker_abs p.1 (x i) p.2)
  have hI3_prod : ∀ j : Fin N, Integrable (fun p : S d × S d =>
      stressKernel s W (F p.1) (R • (p.2 : Amb d)) (R • (x j : Amb d))) ((sigma d).prod (sigma d)) := fun j => by
    have hdom1 : Integrable (fun y : S d => M_F * ‖R • (y : Amb d) - R • (x j : Amb d)‖ ^ (-s)) (sigma d) :=
      (hi_rz.2.1 (x j)).congr (Eventually.of_forall fun _ => by simp only [Set.indicator_univ]; rfl)
    refine (hdom1.comp_snd (sigma d)).mono'
      (hker_meas3.comp (measurable_fst.prodMk
        (measurable_snd.prodMk (measurable_const : Measurable (fun _ : S d × S d => x j))))).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hker_abs p.1 p.2 (x j))
  have hI4_prod : Integrable (fun q : S d × (S d × S d) =>
      stressKernel s W (F q.1) (R • (q.2.1 : Amb d)) (R • (q.2.2 : Amb d))) ((sigma d).prod ((sigma d).prod (sigma d))) := by
    have hdom1 : Integrable (fun p : S d × S d => M_F * ‖R • (p.1 : Amb d) - R • (p.2 : Amb d)‖ ^ (-s))
        ((sigma d).prod (sigma d)) :=
      hi_rz.2.2.congr (Eventually.of_forall fun _ => by simp only [Set.indicator_univ]; rfl)
    refine (hdom1.comp_snd (sigma d)).mono' hker_meas3.aestronglyMeasurable
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hker_abs q.1 q.2.1 q.2.2)
  have hI4_z : ∀ z : S d, Integrable (fun p : S d × S d =>
      stressKernel s W (F z) (R • (p.1 : Amb d)) (R • (p.2 : Amb d))) ((sigma d).prod (sigma d)) := fun z => by
    have hdom1 : Integrable (fun p : S d × S d => M_F * ‖R • (p.1 : Amb d) - R • (p.2 : Amb d)‖ ^ (-s))
        ((sigma d).prod (sigma d)) :=
      hi_rz.2.2.congr (Eventually.of_forall fun _ => by simp only [Set.indicator_univ]; rfl)
    exact hdom1.mono'
      (hker_meas3.comp ((measurable_const : Measurable (fun _ : S d × S d => z)).prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hker_abs z p.1 p.2)
  have hItr_prod : Integrable (fun p : S d × S d => Part4bGeomOps.tensorTrace (F p.1 (R • (p.2 : Amb d))))
      ((sigma d).prod (sigma d)) := by
    have hm : Measurable (fun p : S d × S d => Part4bGeomOps.tensorTrace (F p.1 (R • (p.2 : Amb d)))) := by
      unfold Part4bGeomOps.tensorTrace
      exact Finset.measurable_sum _ fun i _ =>
        continuous_inner.measurable.comp
          ((isBoundedBilinearMap_apply.continuous.measurable.comp
            (hF_meas.prodMk (measurable_const : Measurable (fun _ : S d × S d => EuclideanSpace.single i (1 : ℝ))))).prodMk
            (measurable_const : Measurable (fun _ : S d × S d => EuclideanSpace.single i (1 : ℝ))))
    refine (integrable_const (((d + 1 : ℕ) : ℝ) * M_F)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]; unfold Part4bGeomOps.tensorTrace
    calc |∑ i : Fin (d + 1), ⟪F p.1 (R • (p.2 : Amb d)) (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ|
        ≤ ∑ i : Fin (d + 1), |⟪F p.1 (R • (p.2 : Amb d)) (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (d + 1), M_F := Finset.sum_le_sum fun i _ => by
          have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
          calc _ ≤ ‖F p.1 (R • (p.2 : Amb d)) (EuclideanSpace.single i 1)‖ * ‖EuclideanSpace.single i 1‖ := abs_real_inner_le_norm _ _
            _ ≤ (M_F * 1) * 1 := by
                rw [h1]
                exact mul_le_mul_of_nonneg_right
                  ((F p.1 _).le_opNorm _ |>.trans (by rw [h1]; exact mul_le_mul_of_nonneg_right (hF_bd p.1 p.2) zero_le_one))
                  zero_le_one
            _ = M_F := by ring
      _ = ((d + 1 : ℕ) : ℝ) * M_F := by simp [Finset.sum_const, nsmul_eq_mul]
  -- Swap each of the 5 terms
  have hS1 : (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        stressKernel s W (fun a => ∫ z : S d, F z a ∂(sigma d)) (R • (x i : Amb d)) (R • (x j : Amb d))) =
      ∫ z : S d, (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        stressKernel s W (F z) (R • (x i : Amb d)) (R • (x j : Amb d))) ∂(sigma d) := by
    rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun j _ => hI1_int i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ (fun j _ => hI1_int i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ite_false]; exact hker_int (x i) (x j)
  have hS2 : (∑ i : Fin N, ∫ y : S d,
        stressKernel s W (fun a => ∫ z : S d, F z a ∂(sigma d)) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) =
      ∫ z : S d, (∑ i : Fin N, ∫ y : S d,
        stressKernel s W (F z) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) ∂(sigma d) := by
    rw [integral_finsetSum Finset.univ (fun i _ => (hI2_prod i).integral_prod_left)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hker_int (x i)]
    exact (MeasureTheory.integral_integral_swap (hI2_prod i)).symm
  have hS3 : (∑ j : Fin N, ∫ y : S d,
        stressKernel s W (fun a => ∫ z : S d, F z a ∂(sigma d)) (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) =
      ∫ z : S d, (∑ j : Fin N, ∫ y : S d,
        stressKernel s W (F z) (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) ∂(sigma d) := by
    rw [integral_finsetSum Finset.univ (fun j _ => (hI3_prod j).integral_prod_left)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [hker_int _ (x j)]
    exact (MeasureTheory.integral_integral_swap (hI3_prod j)).symm
  have hS4 : (∫ y₁ : S d, ∫ y₂ : S d,
        stressKernel s W (fun a => ∫ z : S d, F z a ∂(sigma d)) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) =
      ∫ z : S d, (∫ y₁ : S d, ∫ y₂ : S d,
        stressKernel s W (F z) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) ∂(sigma d) := by
    have h1 : ∀ z : S d, (∫ y₁ : S d, ∫ y₂ : S d,
          stressKernel s W (F z) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) =
        ∫ p : S d × S d, stressKernel s W (F z) (R • (p.1 : Amb d)) (R • (p.2 : Amb d)) ∂((sigma d).prod (sigma d)) :=
      fun z => (MeasureTheory.integral_prod _ (hI4_z z)).symm
    simp_rw [h1]
    rw [show (∫ z : S d, ∫ p : S d × S d, stressKernel s W (F z) (R • (p.1 : Amb d)) (R • (p.2 : Amb d)) ∂((sigma d).prod (sigma d)) ∂(sigma d)) =
        ∫ p : S d × S d, ∫ z : S d, stressKernel s W (F z) (R • (p.1 : Amb d)) (R • (p.2 : Amb d)) ∂(sigma d) ∂((sigma d).prod (sigma d)) from
      MeasureTheory.integral_integral_swap hI4_prod]
    have hp_int : Integrable (fun p : S d × S d => ∫ z : S d,
        stressKernel s W (F z) (R • (p.1 : Amb d)) (R • (p.2 : Amb d)) ∂(sigma d)) ((sigma d).prod (sigma d)) :=
      hI4_prod.swap.integral_prod_left
    rw [MeasureTheory.integral_prod _ hp_int]
    refine integral_congr_ae (Eventually.of_forall fun y₁ => integral_congr_ae (Eventually.of_forall fun y₂ => ?_))
    exact hker_int y₁ y₂
  have hS5 : (∫ y : S d, Part4bGeomOps.tensorTrace (∫ z : S d, F z (R • (y : Amb d)) ∂(sigma d)) ∂(sigma d)) =
      ∫ z : S d, (∫ y : S d, Part4bGeomOps.tensorTrace (F z (R • (y : Amb d))) ∂(sigma d)) ∂(sigma d) := by
    simp_rw [htr_int]
    exact (MeasureTheory.integral_integral_swap hItr_prod).symm
  -- Combine via integral linearity on `z : S d`
  have hi1 : Integrable (fun z : S d => ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
      stressKernel s W (F z) (R • (x i : Amb d)) (R • (x j : Amb d))) (sigma d) :=
    integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hI1_int i j
  have hi2 : Integrable (fun z : S d => (N : ℝ) * ∑ i : Fin N, ∫ y : S d,
      stressKernel s W (F z) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) (sigma d) :=
    (integrable_finsetSum Finset.univ fun i _ => (hI2_prod i).integral_prod_left).const_mul (N : ℝ)
  have hi3 : Integrable (fun z : S d => (N : ℝ) * ∑ j : Fin N, ∫ y : S d,
      stressKernel s W (F z) (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) (sigma d) :=
    (integrable_finsetSum Finset.univ fun j _ => (hI3_prod j).integral_prod_left).const_mul (N : ℝ)
  have hi4 : Integrable (fun z : S d => (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
      stressKernel s W (F z) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) (sigma d) := by
    refine Integrable.const_mul (hI4_prod.integral_prod_left.congr (Eventually.of_forall fun z => ?_)) ((N : ℝ) ^ 2)
    exact MeasureTheory.integral_prod _ (hI4_z z)
  have hi5 : Integrable (fun z : S d => stressConst d N x s * ((N : ℝ) *
      ∫ y : S d, Part4bGeomOps.tensorTrace (F z (R • (y : Amb d))) ∂(sigma d))) (sigma d) :=
    (hItr_prod.integral_prod_left.const_mul (N : ℝ)).const_mul _
  have hi12 : Integrable (fun z : S d =>
      (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        stressKernel s W (F z) (R • (x i : Amb d)) (R • (x j : Amb d))) -
      (N : ℝ) * ∑ i : Fin N, ∫ y : S d,
        stressKernel s W (F z) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) (sigma d) :=
    hi1.sub hi2
  have hi123 : Integrable (fun z : S d =>
      (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        stressKernel s W (F z) (R • (x i : Amb d)) (R • (x j : Amb d))) -
      (N : ℝ) * ∑ i : Fin N, ∫ y : S d,
        stressKernel s W (F z) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d) -
      (N : ℝ) * ∑ j : Fin N, ∫ y : S d,
        stressKernel s W (F z) (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) (sigma d) :=
    hi12.sub hi3
  have hi1234 : Integrable (fun z : S d =>
      (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        stressKernel s W (F z) (R • (x i : Amb d)) (R • (x j : Amb d))) -
      (N : ℝ) * ∑ i : Fin N, ∫ y : S d,
        stressKernel s W (F z) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d) -
      (N : ℝ) * ∑ j : Fin N, ∫ y : S d,
        stressKernel s W (F z) (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d) +
      (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
        stressKernel s W (F z) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) (sigma d) :=
    hi123.add hi4
  change _ = ∫ z : S d,
    ((∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        stressKernel s W (F z) (R • (x i : Amb d)) (R • (x j : Amb d))) -
      (N : ℝ) * ∑ i : Fin N, ∫ y : S d,
        stressKernel s W (F z) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d) -
      (N : ℝ) * ∑ j : Fin N, ∫ y : S d,
        stressKernel s W (F z) (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d) +
      (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
        stressKernel s W (F z) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) -
    stressConst d N x s * ((N : ℝ) *
      ∫ y : S d, Part4bGeomOps.tensorTrace (F z (R • (y : Amb d))) ∂(sigma d)) ∂(sigma d)
  rw [integral_sub hi1234 hi5,
      integral_add hi123 hi4,
      integral_sub hi12 hi3,
      integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      ← hS1, ← hS2, ← hS3, ← hS4, ← hS5]
  rfl

/-- Fast continuity of two-sided CLM composition `L ↦ P ∘ L ∘ Q` without `ContinuousLinearMap.compL`. -/
private lemma continuous_conj_clm {d : ℕ} (P Q : Amb d →L[ℝ] Amb d) :
    Continuous (fun L : Amb d →L[ℝ] Amb d => P.comp (L.comp Q)) := by
  let φ : (Amb d →L[ℝ] Amb d) →L[ℝ] (Amb d →L[ℝ] Amb d) :=
    LinearMap.mkContinuous
      { toFun := fun L => P.comp (L.comp Q)
        map_add' := fun L₁ L₂ => by ext u; simp
        map_smul' := fun c L => by ext u; simp }
      (‖P‖ * ‖Q‖)
      (fun L => by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖P‖ * ‖L.comp Q‖ ≤ ‖P‖ * (‖L‖ * ‖Q‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ = ‖P‖ * ‖Q‖ * ‖L‖ := by ring)
  exact φ.continuous

/-- Joint measurability and uniform norm bound for `F_op z (R • y)` in `stressRem_ballAvgOp_bound`. -/
private lemma ballAvgOp_F_meas_and_bound {d : ℕ} (hd : 2 ≤ d)
    {R T W B C_opA : ℝ} (hR_pos : 0 < R) (_hW_pos : 0 < W) (h4WT : 4 * W ≤ T)
    (hTR : T ≤ Part4bGeomOps.c_geom d * R) (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R)
    (hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R)
    (hB : 0 ≤ B) (hC_opA : 0 < C_opA)
    (hopA : ∀ (M : Amb d →L[ℝ] Amb d) {z x : Amb d}, ‖z‖ = 1 → ‖x‖ = 1 →
      ‖x - z‖ ≤ Part4aEqualAreaAndDiv.c_ea' d / 2 → ‖Part4bGeomOps.opA d x z M‖ ≤ C_opA * ‖M‖)
    {x₀ : Amb d} (hx₀ : ‖x₀‖ = R)
    {U₀ : Ed d →ₗᵢ[ℝ] Amb d} (hU₀ : ∀ u, ⟪U₀ u, R⁻¹ • x₀⟫_ℝ = 0)
    {A : Amb d → (Amb d →L[ℝ] Amb d)}
    (hA_cont : Continuous A) (hA_supp : ∀ y : Amb d, T < ‖y - x₀‖ → A y = 0)
    (hA0 : ∀ y : Amb d, ‖A y‖ ≤ B)
    (r_W : ℝ) (cap : S d → Set (Amb d))
    (hcap_def : cap = fun z : S d => {a : Amb d | ‖a‖ = R ∧ ‖a - R • (z : Amb d)‖ ≤ r_W})
    (hcap_eq : ∀ z : S d, cap z = eaBall d z.1 (Part4bGeomOps.unitTangentFrame d z.1) R W) :
    let F_op : S d → Amb d → (Amb d →L[ℝ] Amb d) := fun z =>
      (cap z).indicator (fun a => Part4bGeomOps.opA d (R⁻¹ • a) z.1 (A (R • z.1)))
    Measurable (fun p : S d × S d => F_op p.1 (R • (p.2 : Amb d))) ∧
    ∀ z y : S d, ‖F_op z (R • (y : Amb d))‖ ≤ C_opA * B := by
  intro F_op
  have hz0_norm : ‖R⁻¹ • x₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), hx₀, inv_mul_cancel₀ hR_pos.ne']
  let J := Part4aEqualAreaAndDiv.frameIso d (R⁻¹ • x₀) hz0_norm U₀ hU₀
  have hJ_z0 : J (Part4aEqualAreaAndDiv.z0 d) = R⁻¹ • x₀ :=
    Part4aEqualAreaAndDiv.frameIso_apply_z0 d (R⁻¹ • x₀) hz0_norm U₀ hU₀
  have hcap_dist : ∀ z y : S d, R • (y : Amb d) ∈ cap z → ‖(y : Amb d) - (z : Amb d)‖ ≤ 2 * W / R := fun z y hy => by
    rw [hcap_eq z] at hy
    have hd2 := eaBall_dist_le hd (mem_sphere_zero_iff_norm.mp z.2)
      (Part4bGeomOps.unitTangentFrame_ortho (mem_sphere_zero_iff_norm.mp z.2)) hR_pos hW_lt_cea.le hy
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos] at hd2
    exact (le_div_iff₀ hR_pos).mpr (by linarith only [hd2])
  let S_act : Set (S d × S d) := {p : S d × S d | ‖R • (p.1 : Amb d) - x₀‖ ≤ T ∧ ‖R • (p.2 : Amb d) - R • (p.1 : Amb d)‖ ≤ r_W}
  have hS_act_closed : IsClosed S_act :=
    (isClosed_le (continuous_norm.comp (((continuous_subtype_val.comp continuous_fst).const_smul R).sub continuous_const)) continuous_const).inter
      (isClosed_le (continuous_norm.comp (((continuous_subtype_val.comp continuous_snd).const_smul R).sub
        ((continuous_subtype_val.comp continuous_fst).const_smul R))) continuous_const)
  let U_op : Set (S d × S d) :=
    {p : S d × S d | ‖J.symm (p.1 : Amb d) - Part4aEqualAreaAndDiv.z0 d‖ < Part4aEqualAreaAndDiv.c_ea' d / 4 ∧
                     ‖J.symm (p.2 : Amb d) - Part4aEqualAreaAndDiv.z0 d‖ < Part4aEqualAreaAndDiv.c_ea' d / 4}
  have hU_open : IsOpen U_op :=
    (isOpen_lt (continuous_norm.comp ((J.symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp ((J.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)).sub continuous_const)) continuous_const)
  have hS_sub_U : S_act ⊆ U_op := fun p hp => by
    have hp1_dist : ‖(p.1 : Amb d) - R⁻¹ • x₀‖ ≤ T / R := by
      have h1 : ‖R • (p.1 : Amb d) - x₀‖ ≤ T := hp.1
      have h2 : (p.1 : Amb d) - R⁻¹ • x₀ = R⁻¹ • (R • (p.1 : Amb d) - x₀) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
      rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right h1 hR_pos.le
    have hp2_p1 : ‖(p.2 : Amb d) - (p.1 : Amb d)‖ ≤ 2 * W / R := by
      have hyn : ‖R • (p.2 : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
      have hmem : R • (p.2 : Amb d) ∈ cap p.1 := by rw [hcap_def]; exact ⟨hyn, hp.2⟩
      exact hcap_dist p.1 p.2 hmem
    have hJ1 : ‖J.symm (p.1 : Amb d) - Part4aEqualAreaAndDiv.z0 d‖ = ‖(p.1 : Amb d) - R⁻¹ • x₀‖ := by
      rw [show Part4aEqualAreaAndDiv.z0 d = J.symm (R⁻¹ • x₀) by rw [← hJ_z0, J.symm_apply_apply],
        ← map_sub, J.symm.norm_map]
    have hJ2 : ‖J.symm (p.2 : Amb d) - Part4aEqualAreaAndDiv.z0 d‖ = ‖(p.2 : Amb d) - R⁻¹ • x₀‖ := by
      rw [show Part4aEqualAreaAndDiv.z0 d = J.symm (R⁻¹ • x₀) by rw [← hJ_z0, J.symm_apply_apply],
        ← map_sub, J.symm.norm_map]
    have hp2_dist : ‖(p.2 : Amb d) - R⁻¹ • x₀‖ ≤ (T + 2 * W) / R := by
      have htri := norm_add_le ((p.2 : Amb d) - (p.1 : Amb d)) ((p.1 : Amb d) - R⁻¹ • x₀)
      rw [sub_add_sub_cancel] at htri
      calc _ ≤ 2 * W / R + T / R := htri.trans (add_le_add hp2_p1 hp1_dist)
        _ = (T + 2 * W) / R := by ring
    unfold Part4bGeomOps.c_geom at hTR
    constructor
    · rw [hJ1]
      exact hp1_dist.trans_lt (by rw [div_lt_iff₀ hR_pos]; nlinarith only [hTR, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos])
    · rw [hJ2]
      have hlt : (T + 2 * W) / R < Part4aEqualAreaAndDiv.c_ea' d / 4 := by
        rw [div_lt_iff₀ hR_pos]; nlinarith only [h4WT, hTR, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
      exact hp2_dist.trans_lt hlt
  let G : S d × S d → (Amb d →L[ℝ] Amb d) := fun p =>
    J.toContinuousLinearMap.comp
      ((∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
        ⟪(J.symm.toContinuousLinearMap.comp ((A (R • (p.1 : Amb d))).comp J.toContinuousLinearMap))
            (EuclideanSpace.single b (1 : ℝ)), EuclideanSpace.single a (1 : ℝ)⟫_ℝ •
          Part4bGeomOps.opAStdSmooth d (Part4bGeomOps.stdBasisMat d a b)
            (J.symm (p.2 : Amb d), J.symm (p.1 : Amb d))).comp J.symm.toContinuousLinearMap)
  have hF_eq_ind : (fun p : S d × S d => F_op p.1 (R • (p.2 : Amb d))) = S_act.indicator G := funext fun p => by
    dsimp only [F_op]
    have hyn : ‖R • (p.2 : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
    by_cases hp : p ∈ S_act
    · have hmem : R • (p.2 : Amb d) ∈ cap p.1 := by rw [hcap_def]; exact ⟨hyn, hp.2⟩
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hmem,
        smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
      have hU := hS_sub_U hp
      have hJp1_n : ‖J.symm (p.1 : Amb d)‖ = 1 := by rw [J.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp p.1.2
      have hJp_dist : ‖J.symm (p.2 : Amb d) - J.symm (p.1 : Amb d)‖ < Part4aEqualAreaAndDiv.c_ea' d := by
        have htri := norm_add_le (J.symm (p.2 : Amb d) - Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.z0 d - J.symm (p.1 : Amb d))
        rw [sub_add_sub_cancel, norm_sub_rev (Part4aEqualAreaAndDiv.z0 d)] at htri
        linarith only [htri, hU.1, hU.2, Part4aEqualAreaAndDiv.c_ea'_pos d hd]
      have heq_std := Part4bGeomOps.opA_eq_sum_stdBasisMat d hd hJp1_n hU.2 hU.1
        (J.symm.toContinuousLinearMap.comp ((A (R • (p.1 : Amb d))).comp J.toContinuousLinearMap))
      have heq_eqv := Part4bGeomOps.opA_equivariant hd hJp1_n hJp_dist J
        (J.symm.toContinuousLinearMap.comp ((A (R • (p.1 : Amb d))).comp J.toContinuousLinearMap))
      have hJ_conj : J.toContinuousLinearMap.comp ((J.symm.toContinuousLinearMap.comp
          ((A (R • (p.1 : Amb d))).comp J.toContinuousLinearMap)).comp J.symm.toContinuousLinearMap) =
          A (R • (p.1 : Amb d)) := by ext u; simp
      rw [J.apply_symm_apply, J.apply_symm_apply, hJ_conj] at heq_eqv
      rw [heq_eqv, heq_std]
    · rw [Set.indicator_of_notMem hp]
      by_cases hcap_m : R • (p.2 : Amb d) ∈ cap p.1
      · rw [Set.indicator_of_mem hcap_m]
        have hcap_m2 : ‖R • (p.2 : Amb d) - R • (p.1 : Amb d)‖ ≤ r_W := by
          rw [hcap_def] at hcap_m; exact hcap_m.2
        have hgtT : T < ‖R • (p.1 : Amb d) - x₀‖ := by
          by_contra hle; push Not at hle; exact hp ⟨hle, hcap_m2⟩
        rw [hA_supp _ hgtT, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
        exact Part4bGeomOps.opA_zero (p.2 : Amb d) (p.1 : Amb d)
      · rw [Set.indicator_of_notMem hcap_m]
  have hG_cont : ContinuousOn G U_op := by
    have hconj_cont : Continuous (fun p : S d × S d =>
        J.symm.toContinuousLinearMap.comp ((A (R • (p.1 : Amb d))).comp J.toContinuousLinearMap)) :=
      (continuous_conj_clm J.symm.toContinuousLinearMap J.toContinuousLinearMap).comp
        (hA_cont.comp ((continuous_subtype_val.comp continuous_fst).const_smul R))
    have hsum_cont : ContinuousOn (fun p : S d × S d =>
        ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
          ⟪(J.symm.toContinuousLinearMap.comp ((A (R • (p.1 : Amb d))).comp J.toContinuousLinearMap))
              (EuclideanSpace.single b (1 : ℝ)), EuclideanSpace.single a (1 : ℝ)⟫_ℝ •
            Part4bGeomOps.opAStdSmooth d (Part4bGeomOps.stdBasisMat d a b)
              (J.symm (p.2 : Amb d), J.symm (p.1 : Amb d))) U_op := by
      refine Part4bGeomOps.continuousOn_sum_geom Finset.univ fun a _ =>
        Part4bGeomOps.continuousOn_sum_geom Finset.univ fun b _ => ?_
      have hcoeff : ContinuousOn (fun p : S d × S d =>
          ⟪(J.symm.toContinuousLinearMap.comp ((A (R • (p.1 : Amb d))).comp J.toContinuousLinearMap))
              (EuclideanSpace.single b (1 : ℝ)), EuclideanSpace.single a (1 : ℝ)⟫_ℝ) U_op :=
        (((ContinuousLinearMap.apply ℝ (Amb d) (EuclideanSpace.single b (1 : ℝ))).continuous.comp hconj_cont).inner
          continuous_const).continuousOn
      have hop : ContinuousOn (fun p : S d × S d =>
          Part4bGeomOps.opAStdSmooth d (Part4bGeomOps.stdBasisMat d a b)
            (J.symm (p.2 : Amb d), J.symm (p.1 : Amb d))) U_op :=
        (Part4bGeomOps.opAStdSmooth_contDiffOn d hd (Part4bGeomOps.stdBasisMat d a b)).continuousOn.comp
          ((J.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)).prodMk
            (J.symm.continuous.comp (continuous_subtype_val.comp continuous_fst))).continuousOn
          (fun p hp => ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hp.2,
                        by rw [Metric.mem_ball, dist_eq_norm]; exact hp.1⟩)
      exact hcoeff.smul hop
    exact (continuous_conj_clm J.toContinuousLinearMap J.symm.toContinuousLinearMap).comp_continuousOn hsum_cont
  have hF_meas : Measurable (fun p : S d × S d => F_op p.1 (R • (p.2 : Amb d))) := by
    rw [hF_eq_ind]
    intro s_t hs_t
    have h1 : S_act.indicator G ⁻¹' s_t = (S_act ∩ G ⁻¹' s_t) ∪ (S_actᶜ ∩ (fun _ => (0 : Amb d →L[ℝ] Amb d)) ⁻¹' s_t) := by
      ext p; by_cases hp : p ∈ S_act <;> simp [hp]
    rw [h1]
    refine MeasurableSet.union ?_ (hS_act_closed.measurableSet.compl.inter (measurable_const hs_t))
    have h2 : S_act ∩ G ⁻¹' s_t = S_act ∩ (Subtype.val '' ((U_op.domRestrict G) ⁻¹' s_t)) := by
      ext p; constructor
      · rintro ⟨hpa, hpg⟩; exact ⟨hpa, ⟨⟨p, hS_sub_U hpa⟩, hpg, rfl⟩⟩
      · rintro ⟨hpa, ⟨⟨q, _⟩, hqg, rfl⟩⟩; exact ⟨hpa, hqg⟩
    rw [h2]
    exact hS_act_closed.measurableSet.inter
      ((MeasurableEmbedding.subtype_coe hU_open.measurableSet).measurableSet_image.mpr
        ((continuousOn_iff_continuous_domRestrict.mp hG_cont).measurable hs_t))
  refine ⟨hF_meas, fun z y => ?_⟩
  dsimp only [F_op]
  by_cases hm : R • (y : Amb d) ∈ cap z
  · rw [Set.indicator_of_mem hm, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
    have hdist : ‖(y : Amb d) - (z : Amb d)‖ ≤ Part4aEqualAreaAndDiv.c_ea' d / 2 := by
      have h1 := hcap_dist z y hm
      have h2 : 2 * W / R ≤ Part4aEqualAreaAndDiv.c_ea' d / 2 := by
        rw [div_le_iff₀ hR_pos]; nlinarith only [hWR, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
      exact h1.trans h2
    exact (hopA (A (R • (z : Amb d))) (mem_sphere_zero_iff_norm.mp z.2) (mem_sphere_zero_iff_norm.mp y.2) hdist).trans
      (mul_le_mul_of_nonneg_left (hA0 _) hC_opA.le)
  · rw [Set.indicator_of_notMem hm, norm_zero]; positivity

/-- Averaged stress operator bound: for any `T`-scale stress test `A` with `4 * W ≤ T ≤ c_geom d * R`,
`|stressRem W (ballAvgOp d R x₀ U₀ T W A)| ≤ C_avg * B * T ^ d * W ^ (-γ)`. -/
theorem stressRem_ballAvgOp_bound {d : ℕ} (hd : 2 ≤ d) {s p γ : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2))
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_avg : ℝ, 0 < C_avg ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {U₀ : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U₀ u, ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ • x₀⟫_ℝ = 0)
        {T W B : ℝ} (_ : 1 ≤ W) (_ : 4 * W ≤ T)
        (_ : T ≤ Part4bGeomOps.c_geom d * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {A : Amb d → (Amb d →L[ℝ] Amb d)}
        (_ : IsStressTest d ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (2 * m_ord) x₀ T B A),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        |stressRem d N x s W (Part4bGeomOps.ballAvgOp d R x₀ U₀ T W A)| ≤
          C_avg * B * T ^ d * W ^ (-γ) := by
  obtain ⟨C_S9, hC_S9, hS9⟩ := stressRem_indicator_opA_bound hd hs_gt hsd hp_lo hp_hi hγ_pos hγ_hi m_ord hm_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_opA, hC_opA, hopA⟩ := Part4bGeomOps.opA_opNorm_le hd
  obtain ⟨C_vol, _, hC_vol, _, hvc⟩ := ball_vol_and_pts_card_bounds hd hc_sep
  set vol1 : ℝ := volume.real (Metric.closedBall (0 : Ed d) 1)
  have hvol1 : 0 < vol1 := volume_real_unit_closedBall_ed_pos d
  set C_avg : ℝ := sphereArea d * vol1⁻¹ * C_vol * C_S9 + 1
  refine ⟨C_avg, by have := sphereArea_pos d; positivity,
    fun {N x} hcfg {x₀} hx₀ {U₀} hU₀ {T W B} hW1 h4WT hTR {A} hA_st => ?_⟩
  intro R
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hB : 0 ≤ B := hA_st.1
  have hA_cont : Continuous A := hA_st.2.1.continuous
  have hA_supp : ∀ y : Amb d, T < ‖y - x₀‖ → A y = 0 := hA_st.2.2.1
  have hA_sym : ∀ y : Amb d, ‖y‖ = R → Part4bGeomOps.IsSymmTan R y (A y) := hA_st.2.2.2.1
  have hA0 : ∀ y : Amb d, ‖A y‖ ≤ B := fun y => by
    have h0 := hA_st.2.2.2.2 0 (Nat.zero_le _) y; simpa [norm_iteratedFDeriv_zero] using h0
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R := by
    unfold Part4bGeomOps.c_geom at hTR
    nlinarith only [h4WT, hTR, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
  have hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith only [hWR, hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
  -- Step 1: Express `ballAvgOp` on `S_R^d` as `c_avg • ∫ z : S d, F_op z (R • y) ∂(sigma d)`
  set r_W : ℝ := R * Real.sqrt (2 * (1 - Part4aEqualAreaAndDiv.α_ea d (W ^ 2 / R ^ 2)))
  let cap : S d → Set (Amb d) := fun z => {a : Amb d | ‖a‖ = R ∧ ‖a - R • (z : Amb d)‖ ≤ r_W}
  let F_op : S d → Amb d → (Amb d →L[ℝ] Amb d) := fun z =>
    (cap z).indicator (fun a => Part4bGeomOps.opA d (R⁻¹ • a) z.1 (A (R • z.1)))
  set c_avg : ℝ := (volume.real (Metric.ball (0 : Ed d) W))⁻¹ * R ^ d * sphereArea d
  have hc_avg_nn : 0 ≤ c_avg := by
    have := sphereArea_pos d; have := volume_real_ball_ed d 0 hW_pos; positivity
  have hcap_eq : ∀ z : S d, cap z = eaBall d z.1 (Part4bGeomOps.unitTangentFrame d z.1) R W := fun z =>
    (Part4bGeomOps.eaBall_eq_chord_cap d hd (mem_sphere_zero_iff_norm.mp z.2)
      (Part4bGeomOps.unitTangentFrame_ortho (mem_sphere_zero_iff_norm.mp z.2)) hR_pos hW_pos.le hW_lt_cea).symm
  have hcap_eq_tf : ∀ z : S d, cap z = eaBall d z.1 (Part1bStereoAndDiv.tangentFrame z) R W := fun z =>
    (Part4bGeomOps.eaBall_eq_chord_cap d hd (mem_sphere_zero_iff_norm.mp z.2)
      (Part1bStereoAndDiv.tangentFrame_ortho z) hR_pos hW_pos.le hW_lt_cea).symm
  have hball_eq : ∀ y : S d,
      Part4bGeomOps.ballAvgOp d R x₀ U₀ T W A (R • (y : Amb d)) =
      c_avg • ∫ z : S d, F_op z (R • (y : Amb d)) ∂(sigma d) := fun y => by
    have hyn : ‖R • (y : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y.2, mul_one]
    have h1 := Part4bGeomOps.ballAvgOp_eq_sphere_avg hd hR_pos hx₀ hU₀ hW1 h4WT hTR hA_cont hA_supp hyn
    have hF_pt : (fun z : S d =>
        if R • (y : Amb d) ∈ Part4bGeomOps.eaBall d z.1 (Part1bStereoAndDiv.tangentFrame z) R W then
          Part4bGeomOps.opA d (R⁻¹ • (R • (y : Amb d))) z.1 (A (R • z.1)) else 0) =
        fun z : S d => F_op z (R • (y : Amb d)) := funext fun z => by
      dsimp only [F_op]
      have hcz : cap z = Part4bGeomOps.eaBall d z.1 (Part1bStereoAndDiv.tangentFrame z) R W := hcap_eq_tf z
      rw [← hcz]
      by_cases hm : R • (y : Amb d) ∈ cap z
      · simp only [hm, ite_true, Set.indicator_of_mem hm]
      · simp only [hm, ite_false, Set.indicator_of_notMem hm]
    have hsurf : (∫ z : S d, F_op z (R • (y : Amb d)) ∂(surfMeasure d)) =
        sphereArea d • ∫ z : S d, F_op z (R • (y : Amb d)) ∂(sigma d) := by
      rw [integral_sigma, smul_smul, mul_inv_cancel₀ (sphereArea_pos d).ne', one_smul]
    rw [h1, hF_pt, hsurf, smul_smul, smul_smul]
  -- Step 2: Joint measurability & uniform norm bound of `(z, y) ↦ F_op z (R • y)`
  have hF_meas_bd : Measurable (fun p : S d × S d => F_op p.1 (R • (p.2 : Amb d))) ∧
      ∀ z y : S d, ‖F_op z (R • (y : Amb d))‖ ≤ C_opA * B :=
    ballAvgOp_F_meas_and_bound hd hR_pos hW_pos h4WT hTR hWR hW_lt_cea hB hC_opA
      (fun M {z x} hz hx hdx => hopA M hz hx hdx) hx₀ hU₀
      hA_cont hA_supp hA0 r_W cap rfl hcap_eq
  -- Step 3: Apply Fubini swap + `(S9)` bound on `closedBall x₀ T`
  rw [stressRem_congr_on_sphere (A₁ := Part4bGeomOps.ballAvgOp d R x₀ U₀ T W A)
      (A₂ := fun a => c_avg • ∫ z : S d, F_op z a ∂(sigma d)) hball_eq,
    stressRem_smul,
    stressRem_integral_swap hd hcfg.hN x hsd (by positivity : 0 ≤ C_opA * B) F_op hF_meas_bd.1 hF_meas_bd.2]
  set B_T : Set (S d) := {z : S d | R • (z : Amb d) ∈ Metric.closedBall x₀ T}
  have hBT_meas : MeasurableSet B_T :=
    (isClosed_le (continuous_norm.comp ((continuous_subtype_val.const_smul R).sub continuous_const)) continuous_const).measurableSet
  have hpt_S9 : ∀ z : S d, |stressRem d N x s W (F_op z)| ≤ B_T.indicator (fun _ => C_S9 * B * W ^ ((d : ℝ) - γ)) z := fun z => by
    by_cases hzT : z ∈ B_T
    · rw [Set.indicator_of_mem hzT]
      have hz_n : ‖(z : Amb d)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      have hRz_n : ‖R • (z : Amb d)‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, hz_n, mul_one]
      have hM_st : Part4bGeomOps.IsSymmTan 1 (z : Amb d) (A (R • (z : Amb d))) :=
        (Part4bGeomOps.isSymmTan_scale_x hR_pos.ne').mp (hA_sym _ hRz_n)
      have hb := hS9 hcfg hz_n (Part4bGeomOps.unitTangentFrame_ortho hz_n) hW1 hWR (A (R • (z : Amb d))) hM_st
      dsimp only at hb
      dsimp only [F_op]; rw [hcap_eq z]
      exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA0 _) hC_S9.le) (by positivity))
    · rw [Set.indicator_of_notMem hzT]
      have hgt : T < ‖R • (z : Amb d) - x₀‖ := by
        simp only [B_T, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, not_le] at hzT; exact hzT
      have hFz0 : ∀ y : S d, F_op z (R • (y : Amb d)) = 0 := fun y => by
        dsimp only [F_op]
        by_cases hm : R • (y : Amb d) ∈ cap z
        · rw [Set.indicator_of_mem hm, hA_supp _ hgt, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
          exact Part4bGeomOps.opA_zero (y : Amb d) (z : Amb d)
        · rw [Set.indicator_of_notMem hm]
      rw [stressRem_congr_on_sphere (A₁ := F_op z) (A₂ := fun _ => 0) hFz0, stressRem_zero, abs_zero]
  have hvol_BT : (N : ℝ) * (sigma d).real B_T ≤ C_vol * T ^ d := (hvc hcfg hx₀ hT1).1
  have hvol_ballW : volume.real (Metric.ball (0 : Ed d) W) = W ^ d * vol1 := by
    rw [volume_real_ball_ed d 0 hW_pos, volume_real_ball_eq_closedBall_ed (by omega) 0 one_pos]
  have hRd_eq_N : R ^ d = (N : ℝ) := scaleR_pow_d (by omega) hcfg.hN
  have hW_pow_cancel : W ^ (-((d : ℝ))) * W ^ ((d : ℝ) - γ) = W ^ (-γ) := by
    rw [← Real.rpow_add hW_pos]; congr 1; ring
  have hc_avg_eq : c_avg = (sphereArea d * vol1⁻¹ * W ^ (-(d : ℝ))) * (N : ℝ) := by
    dsimp only [c_avg]; rw [hvol_ballW, hRd_eq_N, mul_inv, ← Real.rpow_natCast W d, ← Real.rpow_neg hW_pos.le]; ring
  rw [abs_mul, abs_of_nonneg hc_avg_nn]
  calc c_avg * |∫ z : S d, stressRem d N x s W (F_op z) ∂(sigma d)|
      ≤ c_avg * ∫ z : S d, |stressRem d N x s W (F_op z)| ∂(sigma d) :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hc_avg_nn
    _ ≤ c_avg * ∫ z : S d, B_T.indicator (fun _ => C_S9 * B * W ^ ((d : ℝ) - γ)) z ∂(sigma d) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          ((integrable_const _).indicator hBT_meas) (Eventually.of_forall hpt_S9)) hc_avg_nn
    _ = c_avg * ((sigma d).real B_T * (C_S9 * B * W ^ ((d : ℝ) - γ))) := by
        rw [integral_indicator_const _ hBT_meas, smul_eq_mul]
    _ = (sphereArea d * vol1⁻¹ * W ^ (-(d : ℝ))) * ((N : ℝ) * (sigma d).real B_T) * (C_S9 * B * W ^ ((d : ℝ) - γ)) := by
        rw [hc_avg_eq]; ring
    _ ≤ (sphereArea d * vol1⁻¹ * W ^ (-(d : ℝ))) * (C_vol * T ^ d) * (C_S9 * B * W ^ ((d : ℝ) - γ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_BT (by have := sphereArea_pos d; positivity)) (by positivity)
    _ = (sphereArea d * vol1⁻¹ * C_vol * C_S9) * B * T ^ d * (W ^ (-(d : ℝ)) * W ^ ((d : ℝ) - γ)) := by ring
    _ = (sphereArea d * vol1⁻¹ * C_vol * C_S9) * B * T ^ d * W ^ (-γ) := by rw [hW_pow_cancel]
    _ ≤ C_avg * B * T ^ d * W ^ (-γ) := by
        dsimp only [C_avg]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hB) (by positivity)) (by positivity)

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion
