import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszInv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3dSepAndInitialCount
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3eInitialCount
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCore
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aPotFromDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aCountKern
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6bCapDiscrepancy

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3dSepAndInitialCount
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3eInitialCount
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aCountKern

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aCountUpgrade

/-! ### 3. Local §S10 Inversion: `PotBound → SmoothCount` at Small Scale -/

/-- Near-field derivative bound for `Ψ_near(a) = χ₀(a) * stereoWeightAmb(R⁻¹ a) * fracOp φ(R • stereoInvAmb(R⁻¹ a))`. -/
private lemma nearField_contDiff_and_bounds {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (m_pot : ℕ) :
    ∃ C_nr : ℝ, 0 < C_nr ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ (z : S d) {T B : ℝ} {ψ : Amb d → ℝ},
        let α : ℝ := (d : ℝ) - s
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let h : ℝ := h0 d N
        let U := tangentFrame z
        let φ : Ed d → ℝ := fun w => (stereoWeight h w) ^ (-s) * ψ (stereo z U h w)
        let Ψ_near : Amb d → ℝ := fun a =>
          Part6bCapDiscrepancy.capCut (R • (z : Amb d)) (4 * T) (8 * T) a *
            stereoWeightAmb d α z (R⁻¹ • a) *
            Part3aFracOp.fracOp d α φ (R • stereoInvAmb z U (R⁻¹ • a))
        1 ≤ T → 8 * T ≤ R / 4 → 0 ≤ B →
        ContDiff ℝ ((m_pot + 1 : ℕ) : ℕ∞) ψ →
        (∀ y : S d, T * h < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0) →
        (∀ j ≤ m_pot + 1, ∀ v : Amb d, ‖v‖ ≤ 2 →
          ‖iteratedFDeriv ℝ j ψ v‖ ≤ B * (T * h) ^ (-(j : ℝ))) →
        ContDiff ℝ (m_pot : ℕ) Ψ_near ∧
        (∀ a : Amb d, 8 * T < ‖a - R • (z : Amb d)‖ → Ψ_near a = 0) ∧
        (∀ j ≤ m_pot, ∀ a : Amb d,
          ‖iteratedFDeriv ℝ j Ψ_near a‖ ≤ (C_nr * B * T ^ (-α)) * (8 * T) ^ (-(j : ℝ))) := by
  let α : ℝ := (d : ℝ) - s
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  obtain ⟨C_pb, hCpb, hpb⟩ := stereo_pullback_iteratedFDeriv_bounds hd s (m_pot + 1)
  obtain ⟨C_fr, hCfr, hfr⟩ := Part3aFracOp.fracOp_bound_and_decay hd hα0 hα1 m_pot
  obtain ⟨C_cut, hCcut, hcut⟩ := Part6bCapDiscrepancy.capCut_iteratedFDeriv_le d m_pot
  obtain ⟨C_si, hCsi, hsi⟩ := stereoInvAmb_deriv_bounds d m_pot
  obtain ⟨C_sw, hCsw, hsw⟩ := stereoWeightAmb_deriv_bounds d α m_pot
  let C_comp : ℝ := (m_pot.factorial : ℝ) * C_fr * C_pb * C_si ^ m_pot
  let C_nr : ℝ := (4 : ℝ) ^ m_pot * (2 : ℝ) ^ m_pot * (8 : ℝ) ^ m_pot * C_cut * C_sw * C_comp
  refine ⟨C_nr, by positivity, fun {N} hN z {T B ψ} hT1 h8T hB hψ_cd hψ_supp hψ_der => ?_⟩
  dsimp only
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let h : ℝ := h0 d N
  let U := tangentFrame z
  let φ : Ed d → ℝ := fun w => (stereoWeight h w) ^ (-s) * ψ (stereo z U h w)
  have hR : 0 < R := Part4bClippedEnergy.scaleR_pos hN
  have hh : 0 < h := h0_pos (by omega)
  have hRh : R * h = 1 := Part4bClippedEnergy.scaleR_mul_inv hN
  have hT_pos : 0 < T := by linarith
  have hTR : T ≤ R := by linarith
  have hTh : T * h ≤ 1 / 4 := by
    have h1 : T ≤ R / 4 := by linarith
    calc T * h ≤ (R / 4) * h := mul_le_mul_of_nonneg_right h1 hh.le
      _ = (R * h) / 4 := by ring
      _ = 1 / 4 := by rw [hRh]
  have hU := tangentFrame_ortho z
  obtain ⟨hφ_cd, hφ_supp, _, hφ_der⟩ :=
    hpb z U hU hh hT1 hTh hB hψ_cd hψ_supp hψ_der
  obtain ⟨hLφ_cd, hLφ_bd, _⟩ :=
    hfr T (C_pb * B) 2 0 φ hT_pos (by positivity) two_pos hφ_cd
      (by simpa [Metric.closedBall] using hφ_supp) hφ_der
  let χ₀ : Amb d → ℝ := Part6bCapDiscrepancy.capCut (R • (z : Amb d)) (4 * T) (8 * T)
  let W_fn : Amb d → ℝ := fun a => stereoWeightAmb d α z (R⁻¹ • a)
  let L_fn : Amb d → ℝ := fun a => Part3aFracOp.fracOp d α φ (R • stereoInvAmb z U (R⁻¹ • a))
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ₀ := Part6bCapDiscrepancy.capCut_contDiff _ _ _
  have hW_cd : ContDiff ℝ (⊤ : ℕ∞) W_fn :=
    (stereoWeightAmb_contDiff d α z).comp (contDiff_id.const_smul R⁻¹)
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) (fun a : Amb d => R • stereoInvAmb z U (R⁻¹ • a)) :=
    ((stereoInvAmb_contDiff z U).comp (contDiff_id.const_smul R⁻¹)).const_smul R
  have hL_cd : ContDiff ℝ (m_pot : ℕ) L_fn :=
    hLφ_cd.comp (hS_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤)))
  have hΨ_cd : ContDiff ℝ (m_pot : ℕ) (fun a => χ₀ a * W_fn a * L_fn a) :=
    ((hχ_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤))).mul
      (hW_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤)))).mul hL_cd
  have hΨ_supp : ∀ a : Amb d, 8 * T < ‖a - R • (z : Amb d)‖ → χ₀ a * W_fn a * L_fn a = 0 :=
    fun a ha => by
      have hz0 : χ₀ a = 0 :=
        Part6bCapDiscrepancy.capCut_eq_zero _ (by positivity) (by linarith) ha.le
      simp [hz0]
  refine ⟨hΨ_cd, hΨ_supp, fun j hj a => ?_⟩
  by_cases ha_out : 8 * T < ‖a - R • (z : Amb d)‖
  · have hopen : IsOpen {b : Amb d | 8 * T < ‖b - R • (z : Amb d)‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hev : (fun b => χ₀ b * W_fn b * L_fn b) =ᶠ[𝓝 a] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds ha_out) fun b hb => hΨ_supp b hb
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    cases j with
    | zero => rw [norm_iteratedFDeriv_zero, norm_zero]; positivity
    | succ j' =>
      rw [congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Amb d) (Nat.succ_ne_zero j') (0 : ℝ)) a,
        Pi.zero_apply, norm_zero]
      positivity
  · push Not at ha_out
    have hRa_le2 : ‖R⁻¹ • a‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      have htri : ‖a‖ ≤ ‖a - R • (z : Amb d)‖ + ‖R • (z : Amb d)‖ := by
        calc ‖a‖ = ‖(a - R • (z : Amb d)) + R • (z : Amb d)‖ := by congr 1; abel
          _ ≤ ‖a - R • (z : Amb d)‖ + ‖R • (z : Amb d)‖ := norm_add_le _ _
      have hRz : ‖R • (z : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg hR.le]; simp
      have ha_le : ‖a‖ ≤ 2 * R := by linarith
      calc R⁻¹ * ‖a‖ ≤ R⁻¹ * (2 * R) := mul_le_mul_of_nonneg_left ha_le (inv_nonneg.mpr hR.le)
        _ = 2 := by field_simp [hR.ne']
    -- Bounds on χ₀, W_fn, L_fn at a
    have hχ_bd : ∀ i ≤ j, ‖iteratedFDeriv ℝ i χ₀ a‖ ≤ C_cut * T ^ (-(i : ℝ)) := fun i hi => by
      have h1 := hcut (R • (z : Amb d)) (by positivity) (by linarith : 4 * T < 8 * T) i (by omega) a
      have hsub : 8 * T - 4 * T = 4 * T := by ring
      rw [hsub] at h1
      have hpow : (4 * T) ^ (-(i : ℝ)) ≤ T ^ (-(i : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hT_pos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg i))
      exact h1.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
    have hW_bd : ∀ i ≤ j, ‖iteratedFDeriv ℝ i W_fn a‖ ≤ C_sw * T ^ (-(i : ℝ)) := fun i hi => by
      have h1 := norm_iteratedFDeriv_comp_smul_le
        ((stereoWeightAmb_contDiff d α z).of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤)))
        (inv_pos.mpr hR) (show i ≤ m_pot by omega) a
      have h2 := hsw z i (by omega) (R⁻¹ • a) hRa_le2
      have hRinv : (R⁻¹) ^ i ≤ T ^ (-(i : ℝ)) := by
        rw [Real.rpow_neg hT_pos.le, Real.rpow_natCast, ← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hR.le) (inv_anti₀ hT_pos hTR) i
      calc ‖iteratedFDeriv ℝ i W_fn a‖
          ≤ (R⁻¹) ^ i * ‖iteratedFDeriv ℝ i (stereoWeightAmb d α z) (R⁻¹ • a)‖ := h1
        _ ≤ T ^ (-(i : ℝ)) * C_sw := mul_le_mul hRinv h2 (norm_nonneg _) (by positivity)
        _ = C_sw * T ^ (-(i : ℝ)) := mul_comm _ _
    have hL_bd : ∀ i ≤ j, ‖iteratedFDeriv ℝ i L_fn a‖ ≤ C_comp * B * T ^ (-α) * T ^ (-(i : ℝ)) :=
      fun i hi => by
        let g : Ed d → ℝ := fun w => Part3aFracOp.fracOp d α φ (T • w)
        let f : Amb d → Ed d := fun b => (R / T) • stereoInvAmb z U (R⁻¹ • b)
        have hcomp_eq : L_fn = g ∘ f := funext fun b => by
          dsimp only [L_fn, g, f, Function.comp_apply]
          rw [smul_smul, mul_div_cancel₀ R hT_pos.ne']
        rw [hcomp_eq]
        have hg_cd : ContDiff ℝ (m_pot : ℕ) g := hLφ_cd.comp (contDiff_id.const_smul T)
        have hf_cd : ContDiff ℝ (m_pot : ℕ) f :=
          (((stereoInvAmb_contDiff z U).comp (contDiff_id.const_smul R⁻¹)).const_smul (R / T)).of_le
            (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤))
        have hg_bd : ∀ r ≤ i, ‖iteratedFDeriv ℝ r g (f a)‖ ≤ C_fr * C_pb * B * T ^ (-α) := fun r hr => by
          have h1 := norm_iteratedFDeriv_comp_smul_le hLφ_cd hT_pos (show r ≤ m_pot by omega) (f a)
          have h2 := hLφ_bd r (by omega) (T • f a)
          have hpow : T ^ r * T ^ (-α - (r : ℝ)) = T ^ (-α) := by
            rw [← Real.rpow_natCast T r, ← Real.rpow_add hT_pos]; congr 1; ring
          calc ‖iteratedFDeriv ℝ r g (f a)‖
              ≤ T ^ r * ‖iteratedFDeriv ℝ r (Part3aFracOp.fracOp d α φ) (T • f a)‖ := h1
            _ ≤ T ^ r * (C_fr * (C_pb * B) * T ^ (-α - (r : ℝ))) :=
                mul_le_mul_of_nonneg_left h2 (pow_nonneg hT_pos.le r)
            _ = C_fr * C_pb * B * (T ^ r * T ^ (-α - (r : ℝ))) := by ring
            _ = C_fr * C_pb * B * T ^ (-α) := by rw [hpow]
        have hf_bd : ∀ r, 1 ≤ r → r ≤ i → ‖iteratedFDeriv ℝ r f a‖ ≤ (C_si * T⁻¹) ^ r :=
          fun r hr1 hri => by
            have hsm := iteratedFDeriv_const_smul_apply' (x := a) (a := R / T)
              (f := fun b : Amb d => stereoInvAmb z U (R⁻¹ • b))
              (((stereoInvAmb_contDiff z U).comp (contDiff_id.const_smul R⁻¹)).contDiffAt.of_le
                (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤)))
            have hsc : ‖iteratedFDeriv ℝ r (fun b => stereoInvAmb z U (R⁻¹ • b)) a‖ ≤
                (R⁻¹) ^ r * ‖iteratedFDeriv ℝ r (stereoInvAmb z U) (R⁻¹ • a)‖ := by
              let Lsc : Amb d →L[ℝ] Amb d := R⁻¹ • ContinuousLinearMap.id ℝ (Amb d)
              have heqL : (fun b => stereoInvAmb z U (R⁻¹ • b)) = stereoInvAmb z U ∘ Lsc :=
                funext fun b => by simp [Lsc]
              rw [heqL, Lsc.iteratedFDeriv_comp_right (f := stereoInvAmb z U) (x := a)
                ((stereoInvAmb_contDiff z U).of_le (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤))) le_rfl]
              have hLsc : ‖Lsc‖ ≤ R⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hR.le)
                fun b => by
                  change ‖R⁻¹ • b‖ ≤ R⁻¹ * ‖b‖
                  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
              have hprod : (∏ _ : Fin r, ‖Lsc‖) ≤ (R⁻¹) ^ r := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                exact pow_le_pow_left₀ (norm_nonneg Lsc) hLsc r
              calc ‖(iteratedFDeriv ℝ r (stereoInvAmb z U) (Lsc a)).compContinuousLinearMap fun _ => Lsc‖
                  ≤ ‖iteratedFDeriv ℝ r (stereoInvAmb z U) (Lsc a)‖ * ∏ _ : Fin r, ‖Lsc‖ :=
                    ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
                _ ≤ ‖iteratedFDeriv ℝ r (stereoInvAmb z U) (Lsc a)‖ * (R⁻¹) ^ r :=
                    mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
                _ = (R⁻¹) ^ r * ‖iteratedFDeriv ℝ r (stereoInvAmb z U) (R⁻¹ • a)‖ := by
                    simp [Lsc, mul_comm]
            have h1 : ‖iteratedFDeriv ℝ r f a‖ ≤ (R / T) * ((R⁻¹) ^ r * C_si) := by
              change ‖iteratedFDeriv ℝ r (fun b => (R / T) • stereoInvAmb z U (R⁻¹ • b)) a‖ ≤ _
              rw [hsm, norm_smul, Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left
                (hsc.trans (mul_le_mul_of_nonneg_left (hsi z U r (by omega) (R⁻¹ • a) hRa_le2)
                  (pow_nonneg (inv_nonneg.mpr hR.le) r))) (by positivity)
            have hRT_pow : (R / T) * (R⁻¹) ^ r ≤ (T⁻¹) ^ r := by
              have hRpow : (R⁻¹) ^ r = R⁻¹ * (R⁻¹) ^ (r - 1) := by
                conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
              have hTpow : (T⁻¹) ^ r = T⁻¹ * (T⁻¹) ^ (r - 1) := by
                conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
              rw [hRpow, hTpow]
              have hcancel : R / T * (R⁻¹ * (R⁻¹) ^ (r - 1)) = T⁻¹ * (R⁻¹) ^ (r - 1) := by
                field_simp [hR.ne', hT_pos.ne']
              rw [hcancel]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (inv_nonneg.mpr hR.le) (inv_anti₀ hT_pos hTR) (r - 1))
                (inv_nonneg.mpr hT_pos.le)
            have hC_pow : C_si ≤ C_si ^ r := by
              calc C_si = C_si ^ 1 := (pow_one C_si).symm
                _ ≤ C_si ^ r := pow_le_pow_right₀ hCsi hr1
            rw [mul_pow]
            calc ‖iteratedFDeriv ℝ r f a‖
                ≤ C_si * ((R / T) * (R⁻¹) ^ r) := by linarith
              _ ≤ C_si ^ r * (T⁻¹) ^ r := mul_le_mul hC_pow hRT_pow (by positivity) (by positivity)
        have hcomp := norm_iteratedFDeriv_comp_le hg_cd hf_cd (by exact_mod_cast (show i ≤ m_pot by omega)) a
          hg_bd hf_bd
        have hTi : (T⁻¹) ^ i = T ^ (-(i : ℝ)) := by
          rw [Real.rpow_neg hT_pos.le, Real.rpow_natCast, inv_pow]
        rw [mul_pow, hTi] at hcomp
        have hfac : (i.factorial : ℝ) ≤ (m_pot.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        have hC_i : C_si ^ i ≤ C_si ^ m_pot := pow_le_pow_right₀ hCsi (by omega)
        calc ‖iteratedFDeriv ℝ i (g ∘ f) a‖
            ≤ (i.factorial : ℝ) * (C_fr * C_pb * B * T ^ (-α)) * (C_si ^ i * T ^ (-(i : ℝ))) := hcomp
          _ = ((i.factorial : ℝ) * C_fr * C_pb * C_si ^ i) * B * T ^ (-α) * T ^ (-(i : ℝ)) := by ring
          _ ≤ C_comp * B * T ^ (-α) * T ^ (-(i : ℝ)) := by
              dsimp only [C_comp]; gcongr
    -- Combine χ₀ * W_fn first, then multiply by L_fn
    have hχW_bd : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun b => χ₀ b * W_fn b) a‖ ≤
        (2 : ℝ) ^ m_pot * C_cut * C_sw * T ^ (-(i : ℝ)) := fun i hi => by
      have hleib := norm_iteratedFDeriv_mul_le (N := (m_pot : ℕ))
        (hχ_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤)))
        (hW_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤))) a (by exact_mod_cast (show i ≤ m_pot by omega))
      have hsum : ∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) = (2 : ℝ) ^ i := by
        exact_mod_cast Nat.sum_range_choose i
      have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m_pot := pow_le_pow_right₀ (by norm_num) (by omega)
      calc ‖iteratedFDeriv ℝ i (fun b => χ₀ b * W_fn b) a‖
          ≤ ∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) *
              ‖iteratedFDeriv ℝ r χ₀ a‖ * ‖iteratedFDeriv ℝ (i - r) W_fn a‖ := hleib
        _ ≤ ∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) * (C_cut * C_sw * T ^ (-(i : ℝ))) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have h1 := hχ_bd r (by omega)
            have h2 := hW_bd (i - r) (by omega)
            have hp : T ^ (-(r : ℝ)) * T ^ (-((i - r : ℕ) : ℝ)) = T ^ (-(i : ℝ)) := by
              rw [← Real.rpow_add hT_pos]; congr 1; rw [Nat.cast_sub hri]; ring
            calc (i.choose r : ℝ) * ‖iteratedFDeriv ℝ r χ₀ a‖ * ‖iteratedFDeriv ℝ (i - r) W_fn a‖
                ≤ (i.choose r : ℝ) * (C_cut * T ^ (-(r : ℝ))) * (C_sw * T ^ (-((i - r : ℕ) : ℝ))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
              _ = (i.choose r : ℝ) * (C_cut * C_sw * (T ^ (-(r : ℝ)) * T ^ (-((i - r : ℕ) : ℝ)))) := by ring
              _ = (i.choose r : ℝ) * (C_cut * C_sw * T ^ (-(i : ℝ))) := by rw [hp]
        _ = (2 : ℝ) ^ i * (C_cut * C_sw * T ^ (-(i : ℝ))) := by rw [← Finset.sum_mul, hsum]
        _ ≤ (2 : ℝ) ^ m_pot * C_cut * C_sw * T ^ (-(i : ℝ)) := by
            have := mul_le_mul_of_nonneg_right h2i (show 0 ≤ C_cut * C_sw * T ^ (-(i : ℝ)) by positivity)
            linarith
    have hleib2 := norm_iteratedFDeriv_mul_le
      ((hχ_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤))).mul
        (hW_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤))))
      hL_cd a (by exact_mod_cast hj)
    have hsum : ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) = (2 : ℝ) ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m_pot := pow_le_pow_right₀ (by norm_num) hj
    have h8j : T ^ (-(j : ℝ)) ≤ (8 : ℝ) ^ m_pot * (8 * T) ^ (-(j : ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hT_pos.le, ← mul_assoc]
      have h1 : (8 : ℝ) ^ (j : ℝ) * (8 : ℝ) ^ (-(j : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 8), add_neg_cancel, Real.rpow_zero]
      have h2 : (8 : ℝ) ^ (j : ℝ) ≤ (8 : ℝ) ^ m_pot := by
        rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
      calc T ^ (-(j : ℝ)) = ((8 : ℝ) ^ (j : ℝ) * (8 : ℝ) ^ (-(j : ℝ))) * T ^ (-(j : ℝ)) := by rw [h1, one_mul]
        _ ≤ ((8 : ℝ) ^ m_pot * (8 : ℝ) ^ (-(j : ℝ))) * T ^ (-(j : ℝ)) := by gcongr
    have h24 : (2 : ℝ) ^ m_pot * (2 : ℝ) ^ m_pot = (4 : ℝ) ^ m_pot := by
      rw [← mul_pow]; norm_num
    calc ‖iteratedFDeriv ℝ j (fun b => χ₀ b * W_fn b * L_fn b) a‖
        ≤ ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) *
            ‖iteratedFDeriv ℝ r (fun b => χ₀ b * W_fn b) a‖ * ‖iteratedFDeriv ℝ (j - r) L_fn a‖ := hleib2
      _ ≤ ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) *
            ((2 : ℝ) ^ m_pot * C_cut * C_sw * C_comp * B * T ^ (-α) * T ^ (-(j : ℝ))) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have h1 := hχW_bd r hrj
          have h2 := hL_bd (j - r) (Nat.sub_le j r)
          have hp : T ^ (-(r : ℝ)) * T ^ (-((j - r : ℕ) : ℝ)) = T ^ (-(j : ℝ)) := by
            rw [← Real.rpow_add hT_pos]; congr 1; rw [Nat.cast_sub hrj]; ring
          calc (j.choose r : ℝ) * ‖iteratedFDeriv ℝ r (fun b => χ₀ b * W_fn b) a‖ *
                ‖iteratedFDeriv ℝ (j - r) L_fn a‖
              ≤ (j.choose r : ℝ) * ((2 : ℝ) ^ m_pot * C_cut * C_sw * T ^ (-(r : ℝ))) *
                  (C_comp * B * T ^ (-α) * T ^ (-((j - r : ℕ) : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
            _ = (j.choose r : ℝ) * ((2 : ℝ) ^ m_pot * C_cut * C_sw * C_comp * B * T ^ (-α) *
                  (T ^ (-(r : ℝ)) * T ^ (-((j - r : ℕ) : ℝ)))) := by ring
            _ = (j.choose r : ℝ) * ((2 : ℝ) ^ m_pot * C_cut * C_sw * C_comp * B * T ^ (-α) *
                  T ^ (-(j : ℝ))) := by rw [hp]
      _ = (2 : ℝ) ^ j * ((2 : ℝ) ^ m_pot * C_cut * C_sw * C_comp * B * T ^ (-α) * T ^ (-(j : ℝ))) := by
          rw [← Finset.sum_mul, hsum]
      _ ≤ (2 : ℝ) ^ m_pot * ((2 : ℝ) ^ m_pot * C_cut * C_sw * C_comp * B * T ^ (-α) *
            ((8 : ℝ) ^ m_pot * (8 * T) ^ (-(j : ℝ)))) := by gcongr
      _ = ((4 : ℝ) ^ m_pot * (8 : ℝ) ^ m_pot * C_cut * C_sw * C_comp * B * T ^ (-α)) *
            (8 * T) ^ (-(j : ℝ)) := by rw [← h24]; ring
      _ ≤ (C_nr * B * T ^ (-α)) * (8 * T) ^ (-(j : ℝ)) := by
          have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m_pot := one_le_pow₀ (by norm_num)
          dsimp only [C_nr]
          have hle : (4 : ℝ) ^ m_pot * (8 : ℝ) ^ m_pot * C_cut * C_sw * C_comp ≤
              (4 : ℝ) ^ m_pot * (2 : ℝ) ^ m_pot * (8 : ℝ) ^ m_pot * C_cut * C_sw * C_comp := by
            have := mul_le_mul_of_nonneg_left h2ge1
              (show 0 ≤ (4 : ℝ) ^ m_pot * (8 : ℝ) ^ m_pot * C_cut * C_sw * C_comp by positivity)
            linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle hB) (Real.rpow_nonneg hT_pos.le _))
            (Real.rpow_nonneg (by positivity) _)

/-- Single dyadic annulus bound via `PotBound` at scale `4 * rk`. -/
private lemma dyadic_annulus_pot_bound {d N m_pot : ℕ} {s c_pot C_pot γ C_cut C_ff T B rk : ℝ}
    {x : Fin N → S d} (z : S d) {F_far : Amb d → ℝ}
    (_hCpot : 0 < C_pot) (hCcut : 1 ≤ C_cut) (hCff : 0 < C_ff)
    (hα0 : 0 < (d : ℝ) - s) (hT1 : 1 ≤ T) (hB : 0 ≤ B)
    (hrk_ge4T : 4 * T ≤ rk) (h4rk_le : 4 * rk ≤ c_pot * ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))))
    (hcut : ∀ (w : Amb d) {a b : ℝ}, 0 ≤ a → a < b →
      ∀ j ≤ m_pot, ∀ v : Amb d, ‖iteratedFDeriv ℝ j (Part6bCapDiscrepancy.capCut w a b) v‖ ≤
        C_cut * (b - a) ^ (-(j : ℝ)))
    (hFfar_cd : ContDiff ℝ (m_pot : ℕ) F_far)
    (hFfar_der : ∀ j ≤ m_pot, ∀ a : Amb d,
      2 * T < ‖a - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (z : Amb d)‖ →
      ‖iteratedFDeriv ℝ j F_far a‖ ≤
        C_ff * B * T ^ (d : ℝ) *
          ‖a - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (z : Amb d)‖ ^ (-((d : ℝ) + ((d : ℝ) - s) + (j : ℝ))))
    (hpot : PotBound d s N x m_pot c_pot C_pot γ) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let α : ℝ := (d : ℝ) - s
    |R ^ d * ∫ y : S d, F0 s x y *
      ((Part6bCapDiscrepancy.capCut (R • (z : Amb d)) (2 * rk) (4 * rk) (R • (y : Amb d)) -
        Part6bCapDiscrepancy.capCut (R • (z : Amb d)) rk (2 * rk) (R • (y : Amb d))) *
        F_far (R • (y : Amb d))) ∂(surfMeasure d)| ≤
      C_pot * ((2 : ℝ) ^ m_pot * (2 * C_cut) * C_ff * (4 : ℝ) ^ m_pot) *
        (4 : ℝ) ^ ((d : ℝ) - γ) * B * T ^ (d : ℝ) * rk ^ (-(α + γ)) := by
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let α : ℝ := (d : ℝ) - s
  have hT_pos : 0 < T := by linarith
  have hrk_pos : 0 < rk := by linarith
  let χ1 : Amb d → ℝ := Part6bCapDiscrepancy.capCut (R • (z : Amb d)) (2 * rk) (4 * rk)
  let χ0 : Amb d → ℝ := Part6bCapDiscrepancy.capCut (R • (z : Amb d)) rk (2 * rk)
  let δχ : Amb d → ℝ := fun a => χ1 a - χ0 a
  let piece : Amb d → ℝ := fun a => δχ a * F_far a
  have hδχ_cd : ContDiff ℝ (⊤ : ℕ∞) δχ :=
    (Part6bCapDiscrepancy.capCut_contDiff _ _ _).sub (Part6bCapDiscrepancy.capCut_contDiff _ _ _)
  have hpiece_cd : ContDiff ℝ (m_pot : ℕ) piece :=
    (hδχ_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤))).mul hFfar_cd
  have hpiece_supp : ∀ a : Amb d, 4 * rk < ‖a - R • (z : Amb d)‖ → piece a = 0 := fun a ha => by
    have h1 : χ1 a = 0 :=
      Part6bCapDiscrepancy.capCut_eq_zero _ (by positivity) (by linarith) ha.le
    have h2 : χ0 a = 0 :=
      Part6bCapDiscrepancy.capCut_eq_zero _ hrk_pos.le (by linarith) (by linarith)
    simp [piece, δχ, h1, h2]
  have hpiece_zero_in : ∀ a : Amb d, ‖a - R • (z : Amb d)‖ < rk → piece a = 0 := fun a ha => by
    have h1 : χ1 a = 1 :=
      Part6bCapDiscrepancy.capCut_eq_one _ (by positivity) (by linarith) (by linarith)
    have h2 : χ0 a = 1 :=
      Part6bCapDiscrepancy.capCut_eq_one _ hrk_pos.le (by linarith) ha.le
    simp [piece, δχ, h1, h2]
  have hpiece_der : ∀ j ≤ m_pot, ∀ a : Amb d,
      ‖iteratedFDeriv ℝ j piece a‖ ≤
        ((2 : ℝ) ^ m_pot * (2 * C_cut) * C_ff * (4 : ℝ) ^ m_pot * B * T ^ (d : ℝ) *
          rk ^ (-((d : ℝ) + α))) * (4 * rk) ^ (-(j : ℝ)) := fun j hj a => by
    by_cases hin : ‖a - R • (z : Amb d)‖ < rk
    · have hopen : IsOpen {b : Amb d | ‖b - R • (z : Amb d)‖ < rk} :=
        isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
      have hev : piece =ᶠ[𝓝 a] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hin) fun b hb => hpiece_zero_in b hb
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => rw [norm_iteratedFDeriv_zero, norm_zero]; positivity
      | succ j' =>
        rw [congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Amb d) (Nat.succ_ne_zero j') (0 : ℝ)) a,
          Pi.zero_apply, norm_zero]
        positivity
    · push Not at hin
      have hgt2T : 2 * T < ‖a - R • (z : Amb d)‖ := by linarith
      have hδ_der : ∀ i ≤ j, ‖iteratedFDeriv ℝ i δχ a‖ ≤ (2 * C_cut) * rk ^ (-(i : ℝ)) := fun i hi => by
        have hsub := iteratedFDeriv_sub_apply (𝕜 := ℝ) (x := a)
          ((Part6bCapDiscrepancy.capCut_contDiff (R • (z : Amb d)) (2 * rk) (4 * rk)).contDiffAt.of_le
            (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)))
          ((Part6bCapDiscrepancy.capCut_contDiff (R • (z : Amb d)) rk (2 * rk)).contDiffAt.of_le
            (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)))
        have h1 := hcut (R • (z : Amb d)) (by positivity) (by linarith : 2 * rk < 4 * rk) i (by omega) a
        have h2 := hcut (R • (z : Amb d)) hrk_pos.le (by linarith : rk < 2 * rk) i (by omega) a
        rw [show 4 * rk - 2 * rk = 2 * rk by ring] at h1
        rw [show 2 * rk - rk = rk by ring] at h2
        have hpow : (2 * rk) ^ (-(i : ℝ)) ≤ rk ^ (-(i : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hrk_pos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg i))
        have h1' : ‖iteratedFDeriv ℝ i χ1 a‖ ≤ C_cut * rk ^ (-(i : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
        calc ‖iteratedFDeriv ℝ i δχ a‖
            = ‖iteratedFDeriv ℝ i χ1 a - iteratedFDeriv ℝ i χ0 a‖ := by
              rw [show δχ = χ1 - χ0 from rfl, hsub]
          _ ≤ ‖iteratedFDeriv ℝ i χ1 a‖ + ‖iteratedFDeriv ℝ i χ0 a‖ := norm_sub_le _ _
          _ ≤ C_cut * rk ^ (-(i : ℝ)) + C_cut * rk ^ (-(i : ℝ)) := add_le_add h1' h2
          _ = (2 * C_cut) * rk ^ (-(i : ℝ)) := by ring
      have hF_der : ∀ i ≤ j, ‖iteratedFDeriv ℝ i F_far a‖ ≤
          C_ff * B * T ^ (d : ℝ) * rk ^ (-((d : ℝ) + α)) * rk ^ (-(i : ℝ)) := fun i hi => by
        have h1 := hFfar_der i (by omega) a hgt2T
        have hexp : -((d : ℝ) + α + (i : ℝ)) ≤ 0 := by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
        have h2 : ‖a - R • (z : Amb d)‖ ^ (-((d : ℝ) + α + (i : ℝ))) ≤
            rk ^ (-((d : ℝ) + α + (i : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos hrk_pos hin hexp
        have hsplit : rk ^ (-((d : ℝ) + α + (i : ℝ))) = rk ^ (-((d : ℝ) + α)) * rk ^ (-(i : ℝ)) := by
          rw [← Real.rpow_add hrk_pos]; congr 1; ring
        calc ‖iteratedFDeriv ℝ i F_far a‖
            ≤ C_ff * B * T ^ (d : ℝ) * ‖a - R • (z : Amb d)‖ ^ (-((d : ℝ) + α + (i : ℝ))) := h1
          _ ≤ C_ff * B * T ^ (d : ℝ) * rk ^ (-((d : ℝ) + α + (i : ℝ))) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = C_ff * B * T ^ (d : ℝ) * rk ^ (-((d : ℝ) + α)) * rk ^ (-(i : ℝ)) := by rw [hsplit]; ring
      have hleib := norm_iteratedFDeriv_mul_le (N := (m_pot : ℕ))
        (hδχ_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤)))
        hFfar_cd a (by exact_mod_cast hj)
      have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m_pot := pow_le_pow_right₀ (by norm_num) hj
      have h4j : rk ^ (-(j : ℝ)) ≤ (4 : ℝ) ^ m_pot * (4 * rk) ^ (-(j : ℝ)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hrk_pos.le, ← mul_assoc]
        have h1 : (4 : ℝ) ^ (j : ℝ) * (4 : ℝ) ^ (-(j : ℝ)) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel, Real.rpow_zero]
        have h2 : (4 : ℝ) ^ (j : ℝ) ≤ (4 : ℝ) ^ m_pot := by
          rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
        calc rk ^ (-(j : ℝ)) = ((4 : ℝ) ^ (j : ℝ) * (4 : ℝ) ^ (-(j : ℝ))) * rk ^ (-(j : ℝ)) := by rw [h1, one_mul]
          _ ≤ ((4 : ℝ) ^ m_pot * (4 : ℝ) ^ (-(j : ℝ))) * rk ^ (-(j : ℝ)) := by gcongr
      calc ‖iteratedFDeriv ℝ j piece a‖
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i δχ a‖ * ‖iteratedFDeriv ℝ (j - i) F_far a‖ := hleib
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              ((2 * C_cut) * C_ff * B * T ^ (d : ℝ) * rk ^ (-((d : ℝ) + α)) * rk ^ (-(j : ℝ))) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have h1 := hδ_der i hij
            have h2 := hF_der (j - i) (Nat.sub_le j i)
            have hp : rk ^ (-(i : ℝ)) * rk ^ (-((j - i : ℕ) : ℝ)) = rk ^ (-(j : ℝ)) := by
              rw [← Real.rpow_add hrk_pos]; congr 1; rw [Nat.cast_sub hij]; ring
            calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i δχ a‖ * ‖iteratedFDeriv ℝ (j - i) F_far a‖
                ≤ (j.choose i : ℝ) * ((2 * C_cut) * rk ^ (-(i : ℝ))) *
                    (C_ff * B * T ^ (d : ℝ) * rk ^ (-((d : ℝ) + α)) * rk ^ (-((j - i : ℕ) : ℝ))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
              _ = (j.choose i : ℝ) * ((2 * C_cut) * C_ff * B * T ^ (d : ℝ) * rk ^ (-((d : ℝ) + α)) *
                    (rk ^ (-(i : ℝ)) * rk ^ (-((j - i : ℕ) : ℝ)))) := by ring
              _ = _ := by rw [hp]
        _ = (2 : ℝ) ^ j * ((2 * C_cut) * C_ff * B * T ^ (d : ℝ) * rk ^ (-((d : ℝ) + α)) * rk ^ (-(j : ℝ))) := by
            rw [← Finset.sum_mul, hsum]
        _ ≤ (2 : ℝ) ^ m_pot * ((2 * C_cut) * C_ff * B * T ^ (d : ℝ) * rk ^ (-((d : ℝ) + α)) *
              ((4 : ℝ) ^ m_pot * (4 * rk) ^ (-(j : ℝ)))) := by gcongr
        _ = ((2 : ℝ) ^ m_pot * (2 * C_cut) * C_ff * (4 : ℝ) ^ m_pot * B * T ^ (d : ℝ) *
              rk ^ (-((d : ℝ) + α))) * (4 * rk) ^ (-(j : ℝ)) := by ring
  have hb := hpot z (T := 4 * rk)
    (B := (2 : ℝ) ^ m_pot * (2 * C_cut) * C_ff * (4 : ℝ) ^ m_pot * B * T ^ (d : ℝ) * rk ^ (-((d : ℝ) + α)))
    piece (by linarith) h4rk_le (by positivity) hpiece_cd hpiece_supp hpiece_der
  refine hb.trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hrk_pos.le]
  have hrk_pow : rk ^ (-((d : ℝ) + α)) * rk ^ ((d : ℝ) - γ) = rk ^ (-(α + γ)) := by
    rw [← Real.rpow_add hrk_pos]; congr 1; ring
  calc C_pot * ((2 : ℝ) ^ m_pot * (2 * C_cut) * C_ff * (4 : ℝ) ^ m_pot * B * T ^ (d : ℝ) *
          rk ^ (-((d : ℝ) + α))) * ((4 : ℝ) ^ ((d : ℝ) - γ) * rk ^ ((d : ℝ) - γ))
      = C_pot * ((2 : ℝ) ^ m_pot * (2 * C_cut) * C_ff * (4 : ℝ) ^ m_pot) * (4 : ℝ) ^ ((d : ℝ) - γ) * B *
          T ^ (d : ℝ) * (rk ^ (-((d : ℝ) + α)) * rk ^ ((d : ℝ) - γ)) := by ring
    _ = _ := by rw [hrk_pow]

/-- Single large-scale partition-of-unity piece bound via `PotBound` at scale `r₀ * R`. -/
private lemma large_scale_piece_pot_bound {d N m_pot : ℕ}
    {s c_pot C_pot γ r₀ C_pou C_cut C_ff T B rK : ℝ}
    {x : Fin N → S d} (z p : S d) {ηp F_far : Amb d → ℝ}
    (hN : 2 ≤ N) (hcpot : 0 < c_pot) (hcpot_le : c_pot ≤ 1) (hCpot : 0 < C_pot)
    (hγ0 : 0 < γ) (hα0 : 0 < (d : ℝ) - s)
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 4) (hr₀_cpot : r₀ ≤ c_pot / 2)
    (hCpou : 0 < C_pou) (hCcut : 1 ≤ C_cut) (hCff : 0 < C_ff)
    (hT1 : 1 ≤ T) (hTR : T ≤ ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) (hB : 0 ≤ B)
    (hrK_gt : (c_pot / 8) * ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) < rK)
    (hrK_ge4T : 4 * T ≤ rK) (hr₀R_ge1 : 1 ≤ r₀ * ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))))
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) ηp)
    (hη_supp : ∀ v : Amb d, r₀ ≤ ‖v - (p : Amb d)‖ → ηp v = 0)
    (hη_der : ∀ j ≤ m_pot, ∀ v : Amb d, ‖v‖ ≤ 2 → ‖iteratedFDeriv ℝ j ηp v‖ ≤ C_pou)
    (hcut : ∀ (w : Amb d) {a b : ℝ}, 0 ≤ a → a < b →
      ∀ j ≤ m_pot, ∀ v : Amb d, ‖iteratedFDeriv ℝ j (Part6bCapDiscrepancy.capCut w a b) v‖ ≤
        C_cut * (b - a) ^ (-(j : ℝ)))
    (hFfar_cd : ContDiff ℝ (m_pot : ℕ) F_far)
    (hFfar_der : ∀ j ≤ m_pot, ∀ a : Amb d,
      2 * T < ‖a - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (z : Amb d)‖ →
      ‖iteratedFDeriv ℝ j F_far a‖ ≤
        C_ff * B * T ^ (d : ℝ) *
          ‖a - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (z : Amb d)‖ ^ (-((d : ℝ) + ((d : ℝ) - s) + (j : ℝ))))
    (hpot : PotBound d s N x m_pot c_pot C_pot γ) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let α : ℝ := (d : ℝ) - s
    |R ^ d * ∫ y : S d, F0 s x y *
      (ηp (R⁻¹ • (R • (y : Amb d))) *
        (1 - Part6bCapDiscrepancy.capCut (R • (z : Amb d)) rK (2 * rK) (R • (y : Amb d))) *
        F_far (R • (y : Amb d))) ∂(surfMeasure d)| ≤
      C_pot * ((2 : ℝ) ^ m_pot * ((2 : ℝ) ^ m_pot * C_pou * (1 + C_cut)) * C_ff *
        (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) * (8 / c_pot) ^ m_pot) *
        r₀ ^ ((d : ℝ) - γ) * B * T ^ (s - γ) := by
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let α : ℝ := (d : ℝ) - s
  have hR : 0 < R := Part4bClippedEnergy.scaleR_pos hN
  have hT_pos : 0 < T := by linarith
  have hrK_pos : 0 < rK := by linarith
  let χK : Amb d → ℝ := Part6bCapDiscrepancy.capCut (R • (z : Amb d)) rK (2 * rK)
  let Φ_p : Amb d → ℝ := fun a => ηp (R⁻¹ • a) * (1 - χK a) * F_far a
  have hηR_cd : ContDiff ℝ (⊤ : ℕ∞) (fun a : Amb d => ηp (R⁻¹ • a)) :=
    hη_cd.comp (contDiff_id.const_smul R⁻¹)
  have h1χ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun a : Amb d => 1 - χK a) :=
    contDiff_const.sub (Part6bCapDiscrepancy.capCut_contDiff _ _ _)
  have hΦ_cd : ContDiff ℝ (m_pot : ℕ) Φ_p :=
    ((hηR_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤))).mul
      (h1χ_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤)))).mul hFfar_cd
  have hΦ_supp : ∀ a : Amb d, r₀ * R < ‖a - R • (p : Amb d)‖ → Φ_p a = 0 := fun a ha => by
    have h1 : r₀ ≤ ‖R⁻¹ • a - (p : Amb d)‖ := by
      have hEq : R⁻¹ • a - (p : Amb d) = R⁻¹ • (a - R • (p : Amb d)) := by
        rw [smul_sub, inv_smul_smul₀ hR.ne']
      rw [hEq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      exact ((le_inv_mul_iff₀ hR).mpr (by linarith)).trans le_rfl
    simp [Φ_p, hη_supp (R⁻¹ • a) h1]
  have hΦ_zero_in : ∀ a : Amb d, ‖a - R • (z : Amb d)‖ < rK → Φ_p a = 0 := fun a ha => by
    have h1 : χK a = 1 :=
      Part6bCapDiscrepancy.capCut_eq_one _ hrK_pos.le (by linarith) ha.le
    simp [Φ_p, h1]
  have hΦ_der : ∀ j ≤ m_pot, ∀ a : Amb d,
      ‖iteratedFDeriv ℝ j Φ_p a‖ ≤
        ((2 : ℝ) ^ m_pot * ((2 : ℝ) ^ m_pot * C_pou * (1 + C_cut)) * C_ff *
          (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) * (8 / c_pot) ^ m_pot *
          B * T ^ (d : ℝ) * R ^ (-((d : ℝ) + α))) * (r₀ * R) ^ (-(j : ℝ)) := fun j hj a => by
    by_cases hout : r₀ * R < ‖a - R • (p : Amb d)‖
    · have hopen : IsOpen {b : Amb d | r₀ * R < ‖b - R • (p : Amb d)‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      have hev : Φ_p =ᶠ[𝓝 a] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hout) fun b hb => hΦ_supp b hb
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => rw [norm_iteratedFDeriv_zero, norm_zero]; positivity
      | succ j' =>
        rw [congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Amb d) (Nat.succ_ne_zero j') (0 : ℝ)) a,
          Pi.zero_apply, norm_zero]
        positivity
    · push Not at hout
      by_cases hin : ‖a - R • (z : Amb d)‖ < rK
      · have hopen : IsOpen {b : Amb d | ‖b - R • (z : Amb d)‖ < rK} :=
          isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
        have hev : Φ_p =ᶠ[𝓝 a] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hin) fun b hb => hΦ_zero_in b hb
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
        cases j with
        | zero => rw [norm_iteratedFDeriv_zero, norm_zero]; positivity
        | succ j' =>
          rw [congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Amb d) (Nat.succ_ne_zero j') (0 : ℝ)) a,
            Pi.zero_apply, norm_zero]
          positivity
      · push Not at hin
        have hgt2T : 2 * T < ‖a - R • (z : Amb d)‖ := by linarith
        have hRa_le2 : ‖R⁻¹ • a‖ ≤ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
          have htri : ‖a‖ ≤ ‖a - R • (p : Amb d)‖ + ‖R • (p : Amb d)‖ := by
            calc ‖a‖ = ‖(a - R • (p : Amb d)) + R • (p : Amb d)‖ := by congr 1; abel
              _ ≤ ‖a - R • (p : Amb d)‖ + ‖R • (p : Amb d)‖ := norm_add_le _ _
          have hRp : ‖R • (p : Amb d)‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le]; simp
          have ha_le : ‖a‖ ≤ 2 * R := by nlinarith
          calc R⁻¹ * ‖a‖ ≤ R⁻¹ * (2 * R) := mul_le_mul_of_nonneg_left ha_le (inv_nonneg.mpr hR.le)
            _ = 2 := by field_simp [hR.ne']
        have h8cp_ge1 : 1 ≤ 8 / c_pot := by rw [le_div_iff₀ hcpot]; linarith
        have hcp8R_pos : 0 < (c_pot / 8) * R := by positivity
        have hrK_ge_cp : (c_pot / 8) * R ≤ rK := hrK_gt.le
        have hη_bd : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun b => ηp (R⁻¹ • b)) a‖ ≤
            C_pou * R ^ (-(i : ℝ)) := fun i hi => by
          have h1 := norm_iteratedFDeriv_comp_smul_le
            (hη_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤)))
            (inv_pos.mpr hR) (show i ≤ m_pot by omega) a
          have h2 := hη_der i (by omega) (R⁻¹ • a) hRa_le2
          rw [← Real.rpow_natCast R⁻¹ i, Real.inv_rpow hR.le, ← Real.rpow_neg hR.le] at h1
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hR.le _)).trans_eq (mul_comm _ _))
        have h1χ_bd : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun b => 1 - χK b) a‖ ≤
            (1 + C_cut) * (8 / c_pot) ^ m_pot * R ^ (-(i : ℝ)) := fun i hi => by
          have hcut_i := hcut (R • (z : Amb d)) hrK_pos.le (by linarith : rK < 2 * rK)
            i (by omega) a
          rw [show 2 * rK - rK = rK by ring] at hcut_i
          have hpow_rK : rK ^ (-(i : ℝ)) ≤ (8 / c_pot) ^ m_pot * R ^ (-(i : ℝ)) := by
            have h1 : rK ^ (-(i : ℝ)) ≤ ((c_pot / 8) * R) ^ (-(i : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hcp8R_pos hrK_ge_cp (neg_nonpos.mpr (Nat.cast_nonneg i))
            rw [Real.mul_rpow (by positivity) hR.le,
              Real.rpow_neg (by positivity : (0 : ℝ) ≤ c_pot / 8),
              ← Real.inv_rpow (by positivity : (0 : ℝ) ≤ c_pot / 8),
              show (c_pot / 8)⁻¹ = 8 / c_pot by field_simp [hcpot.ne'],
              Real.rpow_natCast] at h1
            have h2 : (8 / c_pot) ^ i ≤ (8 / c_pot) ^ m_pot := pow_le_pow_right₀ h8cp_ge1 (by omega)
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hR.le _))
          cases i with
          | zero =>
            rw [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, Real.norm_eq_abs]
            have h0 := Part6bCapDiscrepancy.capCut_nonneg (R • (z : Amb d)) rK (2 * rK) a
            have h1 := Part6bCapDiscrepancy.capCut_le_one (R • (z : Amb d)) rK (2 * rK) a
            have hle1 : |1 - χK a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            have h1pow : (1 : ℝ) ≤ (8 / c_pot) ^ m_pot := one_le_pow₀ h8cp_ge1
            calc |1 - χK a| ≤ 1 := hle1
              _ ≤ 1 * (8 / c_pot) ^ m_pot := by rw [one_mul]; exact h1pow
              _ ≤ (1 + C_cut) * (8 / c_pot) ^ m_pot :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          | succ i' =>
            have hsub := iteratedFDeriv_sub_apply (𝕜 := ℝ) (x := a) (i := i' + 1)
              (contDiff_const (c := (1 : ℝ))).contDiffAt
              ((Part6bCapDiscrepancy.capCut_contDiff (R • (z : Amb d)) rK (2 * rK)).contDiffAt.of_le
                (by exact_mod_cast (le_top : ((i' + 1 : ℕ) : ℕ∞) ≤ ⊤)))
            have hc0 : iteratedFDeriv ℝ (i' + 1) (fun _ : Amb d => (1 : ℝ)) a = 0 := by
              rw [congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Amb d) (Nat.succ_ne_zero i') (1 : ℝ)) a]
              rfl
            rw [show (fun b => 1 - χK b) = (fun _ => (1 : ℝ)) - χK from rfl, hsub, hc0,
              zero_sub, norm_neg]
            calc ‖iteratedFDeriv ℝ (i' + 1) χK a‖
                ≤ C_cut * rK ^ (-((i' + 1 : ℕ) : ℝ)) := hcut_i
              _ ≤ C_cut * ((8 / c_pot) ^ m_pot * R ^ (-((i' + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left hpow_rK (by linarith)
              _ ≤ (1 + C_cut) * (8 / c_pot) ^ m_pot * R ^ (-((i' + 1 : ℕ) : ℝ)) := by
                  have hnn : 0 ≤ (8 / c_pot) ^ m_pot * R ^ (-((i' + 1 : ℕ) : ℝ)) := by positivity
                  nlinarith
        have hF_bd : ∀ i ≤ j, ‖iteratedFDeriv ℝ i F_far a‖ ≤
            C_ff * (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) * B * T ^ (d : ℝ) *
              R ^ (-((d : ℝ) + α)) * R ^ (-(i : ℝ)) := fun i hi => by
          have h1 := hFfar_der i (by omega) a hgt2T
          have hexp : -((d : ℝ) + α + (i : ℝ)) ≤ 0 := by
            have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
          have h2 : ‖a - R • (z : Amb d)‖ ^ (-((d : ℝ) + α + (i : ℝ))) ≤
              ((c_pot / 8) * R) ^ (-((d : ℝ) + α + (i : ℝ))) :=
            Real.rpow_le_rpow_of_nonpos hcp8R_pos (hrK_ge_cp.trans hin) hexp
          rw [Real.mul_rpow (by positivity) hR.le,
            Real.rpow_neg (by positivity : (0 : ℝ) ≤ c_pot / 8),
            ← Real.inv_rpow (by positivity : (0 : ℝ) ≤ c_pot / 8),
            show (c_pot / 8)⁻¹ = 8 / c_pot by field_simp [hcpot.ne']] at h2
          have h3 : (8 / c_pot) ^ ((d : ℝ) + α + (i : ℝ)) ≤ (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le h8cp_ge1 (by
              have : (i : ℝ) ≤ (m_pot : ℝ) := by exact_mod_cast (show i ≤ m_pot by omega)
              linarith)
          have hRsplit : R ^ (-((d : ℝ) + α + (i : ℝ))) = R ^ (-((d : ℝ) + α)) * R ^ (-(i : ℝ)) := by
            rw [← Real.rpow_add hR]; congr 1; ring
          calc ‖iteratedFDeriv ℝ i F_far a‖
              ≤ C_ff * B * T ^ (d : ℝ) * ((8 / c_pot) ^ ((d : ℝ) + α + (i : ℝ)) *
                  R ^ (-((d : ℝ) + α + (i : ℝ)))) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
            _ ≤ C_ff * B * T ^ (d : ℝ) * ((8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) *
                  (R ^ (-((d : ℝ) + α)) * R ^ (-(i : ℝ)))) := by
                rw [hRsplit]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity)
            _ = _ := by ring
        have hη1χ_bd : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun b => ηp (R⁻¹ • b) * (1 - χK b)) a‖ ≤
            (2 : ℝ) ^ m_pot * C_pou * (1 + C_cut) * (8 / c_pot) ^ m_pot * R ^ (-(i : ℝ)) := fun i hi => by
          have hleib := norm_iteratedFDeriv_mul_le (N := (m_pot : ℕ))
            (hηR_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤)))
            (h1χ_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤))) a
            (by exact_mod_cast (show i ≤ m_pot by omega))
          have hsum : ∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) = (2 : ℝ) ^ i := by
            exact_mod_cast Nat.sum_range_choose i
          have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m_pot := pow_le_pow_right₀ (by norm_num) (by omega)
          calc ‖iteratedFDeriv ℝ i (fun b => ηp (R⁻¹ • b) * (1 - χK b)) a‖
              ≤ ∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) *
                  ‖iteratedFDeriv ℝ r (fun b => ηp (R⁻¹ • b)) a‖ *
                  ‖iteratedFDeriv ℝ (i - r) (fun b => 1 - χK b) a‖ := hleib
            _ ≤ ∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) *
                  (C_pou * (1 + C_cut) * (8 / c_pot) ^ m_pot * R ^ (-(i : ℝ))) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                have h1 := hη_bd r (by omega)
                have h2 := h1χ_bd (i - r) (by omega)
                have hp : R ^ (-(r : ℝ)) * R ^ (-((i - r : ℕ) : ℝ)) = R ^ (-(i : ℝ)) := by
                  rw [← Real.rpow_add hR]; congr 1; rw [Nat.cast_sub hri]; ring
                calc (i.choose r : ℝ) * ‖iteratedFDeriv ℝ r (fun b => ηp (R⁻¹ • b)) a‖ *
                      ‖iteratedFDeriv ℝ (i - r) (fun b => 1 - χK b) a‖
                    ≤ (i.choose r : ℝ) * (C_pou * R ^ (-(r : ℝ))) *
                        ((1 + C_cut) * (8 / c_pot) ^ m_pot * R ^ (-((i - r : ℕ) : ℝ))) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
                  _ = (i.choose r : ℝ) * (C_pou * (1 + C_cut) * (8 / c_pot) ^ m_pot *
                        (R ^ (-(r : ℝ)) * R ^ (-((i - r : ℕ) : ℝ)))) := by ring
                  _ = _ := by rw [hp]
            _ = (2 : ℝ) ^ i * (C_pou * (1 + C_cut) * (8 / c_pot) ^ m_pot * R ^ (-(i : ℝ))) := by
                rw [← Finset.sum_mul, hsum]
            _ ≤ (2 : ℝ) ^ m_pot * C_pou * (1 + C_cut) * (8 / c_pot) ^ m_pot * R ^ (-(i : ℝ)) := by
                have := mul_le_mul_of_nonneg_right h2i
                  (show 0 ≤ C_pou * (1 + C_cut) * (8 / c_pot) ^ m_pot * R ^ (-(i : ℝ)) by positivity)
                linarith
        have hleib2 := norm_iteratedFDeriv_mul_le (N := (m_pot : ℕ))
          ((hηR_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤))).mul
            (h1χ_cd.of_le (by exact_mod_cast (le_top : (m_pot : ℕ∞) ≤ ⊤))))
          hFfar_cd a (by exact_mod_cast hj)
        have hsum : ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) = (2 : ℝ) ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m_pot := pow_le_pow_right₀ (by norm_num) hj
        have hr₀_pow : R ^ (-(j : ℝ)) ≤ (r₀ * R) ^ (-(j : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (mul_le_of_le_one_left hR.le (by linarith))
            (neg_nonpos.mpr (Nat.cast_nonneg j))
        calc ‖iteratedFDeriv ℝ j Φ_p a‖
            ≤ ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) *
                ‖iteratedFDeriv ℝ r (fun b => ηp (R⁻¹ • b) * (1 - χK b)) a‖ *
                ‖iteratedFDeriv ℝ (j - r) F_far a‖ := hleib2
          _ ≤ ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) *
                (((2 : ℝ) ^ m_pot * C_pou * (1 + C_cut)) * C_ff *
                  (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) * (8 / c_pot) ^ m_pot *
                  B * T ^ (d : ℝ) * R ^ (-((d : ℝ) + α)) * R ^ (-(j : ℝ))) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              have h1 := hη1χ_bd r hrj
              have h2 := hF_bd (j - r) (Nat.sub_le j r)
              have hp : R ^ (-(r : ℝ)) * R ^ (-((j - r : ℕ) : ℝ)) = R ^ (-(j : ℝ)) := by
                rw [← Real.rpow_add hR]; congr 1; rw [Nat.cast_sub hrj]; ring
              calc (j.choose r : ℝ) * ‖iteratedFDeriv ℝ r (fun b => ηp (R⁻¹ • b) * (1 - χK b)) a‖ *
                    ‖iteratedFDeriv ℝ (j - r) F_far a‖
                  ≤ (j.choose r : ℝ) * ((2 : ℝ) ^ m_pot * C_pou * (1 + C_cut) * (8 / c_pot) ^ m_pot * R ^ (-(r : ℝ))) *
                      (C_ff * (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) * B * T ^ (d : ℝ) *
                        R ^ (-((d : ℝ) + α)) * R ^ (-((j - r : ℕ) : ℝ))) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
                _ = (j.choose r : ℝ) * (((2 : ℝ) ^ m_pot * C_pou * (1 + C_cut)) * C_ff *
                      (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) * (8 / c_pot) ^ m_pot *
                      B * T ^ (d : ℝ) * R ^ (-((d : ℝ) + α)) * (R ^ (-(r : ℝ)) * R ^ (-((j - r : ℕ) : ℝ)))) := by ring
                _ = _ := by rw [hp]
          _ = (2 : ℝ) ^ j * (((2 : ℝ) ^ m_pot * C_pou * (1 + C_cut)) * C_ff *
                (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) * (8 / c_pot) ^ m_pot *
                B * T ^ (d : ℝ) * R ^ (-((d : ℝ) + α)) * R ^ (-(j : ℝ))) := by
              rw [← Finset.sum_mul, hsum]
          _ ≤ (2 : ℝ) ^ m_pot * (((2 : ℝ) ^ m_pot * C_pou * (1 + C_cut)) * C_ff *
                (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) * (8 / c_pot) ^ m_pot *
                B * T ^ (d : ℝ) * R ^ (-((d : ℝ) + α)) * (r₀ * R) ^ (-(j : ℝ))) := by gcongr
          _ = _ := by ring
  have hb := hpot p (T := r₀ * R)
    (B := (2 : ℝ) ^ m_pot * ((2 : ℝ) ^ m_pot * C_pou * (1 + C_cut)) * C_ff *
      (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) * (8 / c_pot) ^ m_pot *
      B * T ^ (d : ℝ) * R ^ (-((d : ℝ) + α)))
    Φ_p hr₀R_ge1 (mul_le_mul_of_nonneg_right (by linarith) hR.le) (by positivity)
    hΦ_cd hΦ_supp hΦ_der
  refine hb.trans ?_
  rw [Real.mul_rpow hr₀_pos.le hR.le]
  have hR_comb : R ^ (-((d : ℝ) + α)) * R ^ ((d : ℝ) - γ) = R ^ (-(α + γ)) := by
    rw [← Real.rpow_add hR]; congr 1; ring
  have hR_le_T : R ^ (-(α + γ)) ≤ T ^ (-(α + γ)) :=
    Real.rpow_le_rpow_of_nonpos hT_pos hTR (by linarith)
  have hT_comb : T ^ (d : ℝ) * T ^ (-(α + γ)) = T ^ (s - γ) := by
    rw [← Real.rpow_add hT_pos]; congr 1; dsimp [α]; ring
  calc C_pot * ((2 : ℝ) ^ m_pot * ((2 : ℝ) ^ m_pot * C_pou * (1 + C_cut)) * C_ff *
          (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) * (8 / c_pot) ^ m_pot *
          B * T ^ (d : ℝ) * R ^ (-((d : ℝ) + α))) * (r₀ ^ ((d : ℝ) - γ) * R ^ ((d : ℝ) - γ))
      = (C_pot * ((2 : ℝ) ^ m_pot * ((2 : ℝ) ^ m_pot * C_pou * (1 + C_cut)) * C_ff *
          (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) * (8 / c_pot) ^ m_pot) * r₀ ^ ((d : ℝ) - γ) * B) *
          T ^ (d : ℝ) * (R ^ (-((d : ℝ) + α)) * R ^ ((d : ℝ) - γ)) := by ring
    _ ≤ (C_pot * ((2 : ℝ) ^ m_pot * ((2 : ℝ) ^ m_pot * C_pou * (1 + C_cut)) * C_ff *
          (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) * (8 / c_pot) ^ m_pot) * r₀ ^ ((d : ℝ) - γ) * B) *
          T ^ (d : ℝ) * T ^ (-(α + γ)) := by
        rw [hR_comb]
        exact mul_le_mul_of_nonneg_left hR_le_T (by positivity)
    _ = C_pot * ((2 : ℝ) ^ m_pot * ((2 : ℝ) ^ m_pot * C_pou * (1 + C_cut)) * C_ff *
          (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) * (8 / c_pot) ^ m_pot) * r₀ ^ ((d : ℝ) - γ) * B *
          (T ^ (d : ℝ) * T ^ (-(α + γ))) := by ring
    _ = _ := by rw [hT_comb]

/-- Local §S10 smooth-count bound from `PotBound` for `1 ≤ T ≤ c_small * R`. -/
private lemma smooth_count_local_of_potBound {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (m_pot : ℕ) {c_pot C_pot γ : ℝ} (hcpot : 0 < c_pot) (hcpot_le : c_pot ≤ 1)
    (hCpot : 0 < C_pot) (hγ0 : 0 < γ) :
    ∃ (c_small C_loc : ℝ), 0 < c_small ∧ c_small ≤ 1 / 64 ∧ c_small ≤ c_pot / 32 ∧ 0 < C_loc ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d},
        PotBound d s N x m_pot c_pot C_pot γ →
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        ∀ (z : S d) {T B : ℝ}, 1 ≤ T → T ≤ c_small * R → 0 ≤ B →
          ∀ {ψ : Amb d → ℝ}, ContDiff ℝ ((m_pot + 1 : ℕ) : ℕ∞) ψ →
            (∀ y : S d, T * h0 d N < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0) →
            (∀ j ≤ m_pot + 1, ∀ v : Amb d, ‖v‖ ≤ 2 →
              ‖iteratedFDeriv ℝ j ψ v‖ ≤ B * (T * h0 d N) ^ (-(j : ℝ))) →
            |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤
              C_loc * B * T ^ (s - γ) := by
  let α : ℝ := (d : ℝ) - s
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hinv_pos : 0 < Part3aRieszInv.invConst d α := Part3aRieszInv.invConst_pos hd hα0 hα1
  let c_small : ℝ := min (c_pot / 32) (1 / 64)
  have hcsmall_pos : 0 < c_small := lt_min (by positivity) (by norm_num)
  let r₀ : ℝ := min (c_pot / 2) (1 / 4)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by norm_num)
  have hr₀_le : r₀ ≤ 1 / 4 := min_le_right _ _
  have hr₀_cpot : r₀ ≤ c_pot / 2 := min_le_left _ _
  obtain ⟨P, η, C_pou, hCpou, hη_cd, _, hη_supp, hη_sum, hη_der⟩ :=
    sphere_partition_of_unity hd hr₀_pos hr₀_le m_pot
  obtain ⟨C_nr, hCnr, hnr⟩ := nearField_contDiff_and_bounds hd hs_gt hsd m_pot
  obtain ⟨C_ff, hCff, hff⟩ := farFieldReg_contDiff_and_bounds hd hα0 m_pot
  obtain ⟨C_cut, hCcut, hcut⟩ := Part6bCapDiscrepancy.capCut_iteratedFDeriv_le d m_pot
  -- Geometric series constant for dyadic annuli
  have hq_lt1 : (2 : ℝ) ^ (-(α + γ)) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by linarith))
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(α + γ)) := sub_pos.mpr hq_lt1
  let C_near_t : ℝ := C_pot * C_nr * (8 : ℝ) ^ ((d : ℝ) - γ)
  let C_ann_step : ℝ := C_pot * ((2 : ℝ) ^ m_pot * (2 * C_cut) * C_ff * (4 : ℝ) ^ m_pot) *
    (4 : ℝ) ^ ((d : ℝ) - γ) * (4 : ℝ) ^ (-(α + γ))
  let C_ann_t : ℝ := C_ann_step * (1 - (2 : ℝ) ^ (-(α + γ)))⁻¹
  let C_mac_piece : ℝ := C_pot * ((2 : ℝ) ^ m_pot * ((2 : ℝ) ^ m_pot * C_pou * (1 + C_cut)) * C_ff *
    (8 / c_pot) ^ ((d : ℝ) + α + (m_pot : ℝ)) * (8 / c_pot) ^ m_pot) * r₀ ^ ((d : ℝ) - γ)
  let C_mac_t : ℝ := (P.card : ℝ) * C_mac_piece
  let C_loc : ℝ := (Part3aRieszInv.invConst d α)⁻¹ * (C_near_t + C_ann_t + C_mac_t)
  refine ⟨c_small, C_loc, hcsmall_pos, min_le_right _ _, min_le_left _ _, by positivity,
    fun {N} hN {x} hpot z {T B} hT1 hT_sm hB {ψ} hψ_cd hψ_supp hψ_der => ?_⟩
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let h : ℝ := h0 d N
  let U := tangentFrame z
  have hU := tangentFrame_ortho z
  have hR : 0 < R := Part4bClippedEnergy.scaleR_pos hN
  have hh : 0 < h := h0_pos (by omega)
  have hRh : R * h = 1 := Part4bClippedEnergy.scaleR_mul_inv hN
  have hT_pos : 0 < T := by linarith
  have hT_cpot : T ≤ (c_pot / 32) * R := hT_sm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
  have hT_64 : T ≤ (1 / 64) * R := hT_sm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
  have hTh : T * h ≤ 1 / 4 := by
    calc T * h ≤ ((1 / 64) * R) * h := mul_le_mul_of_nonneg_right hT_64 hh.le
      _ = (R * h) / 64 := by ring
      _ = 1 / 64 := by rw [hRh]
      _ ≤ 1 / 4 := by norm_num
  have hTR : T ≤ R := by linarith
  -- Step 1: Stereographic inversion identity
  have hinv := stereo_fracOp_inv_of_amb hd hs_gt hsd hN x z hT1 hTh
    (hψ_cd.of_le (by exact_mod_cast (by omega : 1 ≤ m_pot + 1))) hψ_supp
  dsimp only at hinv
  let φ : Ed d → ℝ := fun w => (stereoWeight h w) ^ (-s) * ψ (stereo z U h w)
  let χ₀ : Amb d → ℝ := Part6bCapDiscrepancy.capCut (R • (z : Amb d)) (4 * T) (8 * T)
  let Ψ_near : Amb d → ℝ := fun a =>
    χ₀ a * stereoWeightAmb d α z (R⁻¹ • a) *
      Part3aFracOp.fracOp d α φ (R • stereoInvAmb z U (R⁻¹ • a))
  let F_far : Amb d → ℝ := farFieldReg d α R T ψ
  have hψ_bd0 : ∀ y : S d, |ψ (y : Amb d)| ≤ B := fun y => by
    have h0 := hψ_der 0 (Nat.zero_le _) (y : Amb d) (by simp)
    simpa [norm_iteratedFDeriv_zero] using h0
  have hψ_supp_R : ∀ y : S d, T / R < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0 := fun y hy => by
    apply hψ_supp y
    rwa [show T * h = T / R by rw [show h = R⁻¹ from eq_inv_of_mul_eq_one_right hRh, div_eq_mul_inv]]
  obtain ⟨hΨnr_cd, hΨnr_supp, hΨnr_der⟩ :=
    hnr hN z hT1 (by linarith) hB hψ_cd hψ_supp hψ_der
  obtain ⟨hFfar_cd, hFfar_der⟩ :=
    hff z ψ hR hT_pos hTR hB hψ_cd.continuous hψ_supp_R hψ_bd0
  -- Step 2: Pull the Ed integral back to S d via stereo_change_of_var_integral
  have hF0_int := (F0_integrable_and_mean_zero hd hs0 hsd x).1
  have hmul_int : ∀ (g : Amb d → ℝ), Continuous g →
      Integrable (fun y : S d => F0 s x y * g (R • (y : Amb d))) (surfMeasure d) := fun g hg => by
    have hcg : Continuous (fun y : S d => g (R • (y : Amb d))) :=
      hg.comp ((continuous_const (y := R)).smul continuous_subtype_val)
    obtain ⟨y0, _, hy0⟩ := isCompact_univ.exists_isMaxOn ⟨z, Set.mem_univ z⟩ hcg.abs.continuousOn
    refine (hF0_int.norm.const_mul |g (R • (y0 : Amb d))|).mono'
      (hF0_int.aestronglyMeasurable.mul hcg.aestronglyMeasurable) (ae_of_all _ fun y => by
        rw [norm_mul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hy0 (Set.mem_univ y)) (abs_nonneg _))
  let G_tot : Amb d → ℝ := fun a => Ψ_near a + (1 - χ₀ a) * F_far a
  have hG_cont : Continuous G_tot :=
    hΨnr_cd.continuous.add ((continuous_const.sub (Part6bCapDiscrepancy.capCut_contDiff _ _ _).continuous).mul
      hFfar_cd.continuous)
  have hpt_split : ∀ u : Ed d,
      (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) * Part3aFracOp.fracOp d α φ u =
      (F0 s x (stereoS z U hU h u) * G_tot (R • stereo z U h u)) * (stereoWeight h u) ^ (-2 * (d : ℝ)) := by
    intro u
    let y : S d := stereoS z U hU h u
    have hbu : 0 < stereoWeight h u := stereoWeight_pos h u
    have hpow_b : (stereoWeight h u) ^ ((d : ℝ) + α) * (stereoWeight h u) ^ (-2 * (d : ℝ)) =
        (stereoWeight h u) ^ (-s) := by
      rw [← Real.rpow_add hbu]; congr 1; dsimp [α]; ring
    have hnear_eq : ‖R • (y : Amb d) - R • (z : Amb d)‖ ≤ 8 * T →
        Ψ_near (R • (y : Amb d)) = χ₀ (R • (y : Amb d)) *
          ((stereoWeight h u) ^ ((d : ℝ) + α) * Part3aFracOp.fracOp d α φ u) := fun hle => by
      have hy_le : ‖(y : Amb d) - (z : Amb d)‖ ≤ 1 / 2 := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le] at hle
        have : R * ‖(y : Amb d) - (z : Amb d)‖ ≤ R * (1 / 2) := by linarith
        exact le_of_mul_le_mul_left this hR
      have hcap := stereoInvAmb_and_weight_eq_on_cap α z U hU hh hy_le
      have hRinv : R⁻¹ • (R • (y : Amb d)) = (y : Amb d) := by rw [inv_smul_smul₀ hR.ne']
      have hRh_inv : R = h⁻¹ := eq_inv_of_mul_eq_one_left hRh
      have hst_inv : stereoInv z U h (y : Amb d) = u := stereoInv_stereo z U hU hh u
      dsimp only [Ψ_near]
      rw [hRinv, hcap.2, hst_inv, hRh_inv, hcap.1, hst_inv, mul_assoc]
    by_cases h1 : ‖R • (y : Amb d) - R • (z : Amb d)‖ ≤ 4 * T
    · have hχ1 : χ₀ (R • (y : Amb d)) = 1 :=
        Part6bCapDiscrepancy.capCut_eq_one _ (by positivity) (by linarith) h1
      have hnr' := hnear_eq (by linarith)
      dsimp only [G_tot, y, stereoS] at hnr' hχ1 ⊢
      rw [hχ1, sub_self, zero_mul, add_zero, hnr', hχ1, one_mul]
      calc (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) * Part3aFracOp.fracOp d α φ u
          = F0 s x (stereoS z U hU h u) * Part3aFracOp.fracOp d α φ u *
              ((stereoWeight h u) ^ ((d : ℝ) + α) * (stereoWeight h u) ^ (-2 * (d : ℝ))) := by
            rw [hpow_b]; ring
        _ = F0 s x (stereoS z U hU h u) * ((stereoWeight h u) ^ ((d : ℝ) + α) * Part3aFracOp.fracOp d α φ u) *
              (stereoWeight h u) ^ (-2 * (d : ℝ)) := by ring
    · push Not at h1
      have hfar' : (stereoWeight h u) ^ ((d : ℝ) + α) * Part3aFracOp.fracOp d α φ u =
          F_far (R • (y : Amb d)) :=
        stereo_farFieldReg_eq hd hs_gt hsd z U hU hN hT1 hTh hψ_cd.continuous hψ_supp h1.le
      by_cases h2 : ‖R • (y : Amb d) - R • (z : Amb d)‖ ≤ 8 * T
      · have hnr' := hnear_eq h2
        have hG_eq : G_tot (R • (y : Amb d)) =
            (stereoWeight h u) ^ ((d : ℝ) + α) * Part3aFracOp.fracOp d α φ u := by
          dsimp only [G_tot]; rw [hnr', ← hfar']; ring
        dsimp only [y, stereoS] at hG_eq
        rw [hG_eq]
        calc (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) * Part3aFracOp.fracOp d α φ u
            = F0 s x (stereoS z U hU h u) * Part3aFracOp.fracOp d α φ u *
                ((stereoWeight h u) ^ ((d : ℝ) + α) * (stereoWeight h u) ^ (-2 * (d : ℝ))) := by
              rw [hpow_b]; ring
          _ = F0 s x (stereoS z U hU h u) * ((stereoWeight h u) ^ ((d : ℝ) + α) * Part3aFracOp.fracOp d α φ u) *
                (stereoWeight h u) ^ (-2 * (d : ℝ)) := by ring
      · push Not at h2
        have hχ0 : χ₀ (R • (y : Amb d)) = 0 :=
          Part6bCapDiscrepancy.capCut_eq_zero _ (by positivity) (by linarith) h2.le
        have hG_eq : G_tot (R • (y : Amb d)) =
            (stereoWeight h u) ^ ((d : ℝ) + α) * Part3aFracOp.fracOp d α φ u := by
          dsimp only [G_tot, Ψ_near]; rw [hχ0]; simp [hfar']
        dsimp only [y, stereoS] at hG_eq
        rw [hG_eq]
        calc (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) * Part3aFracOp.fracOp d α φ u
            = F0 s x (stereoS z U hU h u) * Part3aFracOp.fracOp d α φ u *
                ((stereoWeight h u) ^ ((d : ℝ) + α) * (stereoWeight h u) ^ (-2 * (d : ℝ))) := by
              rw [hpow_b]; ring
          _ = F0 s x (stereoS z U hU h u) * ((stereoWeight h u) ^ ((d : ℝ) + α) * Part3aFracOp.fracOp d α φ u) *
                (stereoWeight h u) ^ (-2 * (d : ℝ)) := by ring
  have hF0_meas : Measurable (F0 s x) := by
    have hsum : Measurable (fun y : S d => ∑ i : Fin N, ‖(y : Amb d) - (x i : Amb d)‖ ^ (-s)) :=
      Finset.measurable_sum Finset.univ fun i _ =>
        ((continuous_subtype_val.sub continuous_const).norm.measurable).pow_const (-s)
    exact measurable_const.mul (hsum.sub measurable_const)
  have hcov_tot := stereo_change_of_var_integral hd z U hU hh
    (f := fun y : S d => F0 s x y * G_tot (R • (y : Amb d)))
    (hF0_meas.mul (hG_cont.comp ((continuous_const (y := R)).smul continuous_subtype_val)).measurable)
    (hmul_int G_tot hG_cont)
  have hR_pow_eq : R ^ d = h ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg hh.le, Real.rpow_natCast, ← inv_pow]
    congr 1; exact eq_inv_of_mul_eq_one_left hRh
  have hint_total : ∫ u : Ed d, (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
        Part3aFracOp.fracOp d α φ u =
      R ^ d * ∫ y : S d, F0 s x y * Ψ_near (R • (y : Amb d)) ∂(surfMeasure d) +
      R ^ d * ∫ y : S d, F0 s x y * ((1 - χ₀ (R • (y : Amb d))) * F_far (R • (y : Amb d))) ∂(surfMeasure d) := by
    rw [integral_congr_ae (ae_of_all _ hpt_split)]
    change (∫ u : Ed d, F0 s x (stereoS z U hU h u) * G_tot (R • (stereoS z U hU h u : Amb d)) *
        (stereoWeight h u) ^ (-2 * (d : ℝ))) = _
    rw [← hcov_tot.2, ← hR_pow_eq, ← mul_add,
      ← integral_add (hmul_int Ψ_near hΨnr_cd.continuous)
        (hmul_int (fun a => (1 - χ₀ a) * F_far a)
          ((continuous_const.sub (Part6bCapDiscrepancy.capCut_contDiff _ _ _).continuous).mul hFfar_cd.continuous))]
    refine congr_arg (R ^ d * ·) (integral_congr_ae (ae_of_all _ fun y => ?_))
    dsimp only [G_tot]; ring
  -- Step 3: Near-field bound via PotBound at scale 8 * T
  have hT_exp : T ^ (-α) * T ^ ((d : ℝ) - γ) = T ^ (s - γ) := by
    rw [← Real.rpow_add hT_pos]; congr 1; dsimp [α]; ring
  have hnear_bd : |R ^ d * ∫ y : S d, F0 s x y * Ψ_near (R • (y : Amb d)) ∂(surfMeasure d)| ≤
      C_near_t * B * T ^ (s - γ) := by
    have hb := hpot z (T := 8 * T) (B := C_nr * B * T ^ (-α)) Ψ_near
      (by linarith) (by linarith) (by positivity) hΨnr_cd hΨnr_supp hΨnr_der
    refine hb.trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hT_pos.le]
    dsimp only [C_near_t]
    calc C_pot * (C_nr * B * T ^ (-α)) * ((8 : ℝ) ^ ((d : ℝ) - γ) * T ^ ((d : ℝ) - γ))
        = C_pot * C_nr * (8 : ℝ) ^ ((d : ℝ) - γ) * B * (T ^ (-α) * T ^ ((d : ℝ) - γ)) := by ring
      _ = C_pot * C_nr * (8 : ℝ) ^ ((d : ℝ) - γ) * B * T ^ (s - γ) := by rw [hT_exp]
  -- Step 4: Dyadic annulus decomposition of (1 - χ₀) * F_far
  have hex_K : ∃ K : ℕ, (c_pot / 4) * R < (2 : ℝ) ^ (K + 1) * (4 * T) := by
    let n : ℕ := Nat.ceil ((c_pot / 4) * R / (4 * T))
    refine ⟨n, ?_⟩
    have hn1 : (c_pot / 4) * R / (4 * T) ≤ (n : ℝ) := Nat.le_ceil _
    have hn2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hn3 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    have hlt : (c_pot / 4) * R / (4 * T) < (2 : ℝ) ^ (n + 1) := lt_of_le_of_lt hn1 (lt_of_lt_of_le hn2 hn3)
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * T)).mp hlt
  let K : ℕ := Nat.find hex_K
  have hK_gt : (c_pot / 4) * R < (2 : ℝ) ^ (K + 1) * (4 * T) := Nat.find_spec hex_K
  have hK_pos : 1 ≤ K := by
    by_contra h0; push Not at h0
    have hK0 : K = 0 := by omega
    rw [hK0] at hK_gt; norm_num at hK_gt; linarith
  have hK_le : (2 : ℝ) ^ K * (4 * T) ≤ (c_pot / 4) * R := by
    have hlt : K - 1 < K := by omega
    have hnot := Nat.find_min hex_K hlt
    push Not at hnot
    rwa [show K - 1 + 1 = K by omega] at hnot
  let rSeq : ℕ → ℝ := fun k => (2 : ℝ) ^ k * (4 * T)
  let χSeq : ℕ → Amb d → ℝ := fun k =>
    Part6bCapDiscrepancy.capCut (R • (z : Amb d)) (rSeq k) (2 * rSeq k)
  have hχSeq0 : χSeq 0 = χ₀ := by
    ext a; dsimp only [χSeq, rSeq, χ₀]; congr 1 <;> ring
  have htelesc : ∀ a : Amb d, 1 - χ₀ a =
      (∑ k ∈ Finset.range K, (χSeq (k + 1) a - χSeq k a)) + (1 - χSeq K a) := fun a => by
    rw [Finset.sum_range_sub (fun k => χSeq k a) K, hχSeq0]; ring
  -- Bound each dyadic annulus k < K via dyadic_annulus_pot_bound
  have hann_bd : ∀ k ∈ Finset.range K,
      |R ^ d * ∫ y : S d, F0 s x y * ((χSeq (k + 1) (R • (y : Amb d)) - χSeq k (R • (y : Amb d))) *
          F_far (R • (y : Amb d))) ∂(surfMeasure d)| ≤
        C_ann_step * B * T ^ (s - γ) * ((2 : ℝ) ^ (-(α + γ))) ^ k := fun k hk => by
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hrk_ge4T : 4 * T ≤ rSeq k := by
      dsimp only [rSeq]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      calc 4 * T = 1 * (4 * T) := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ k * (4 * T) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4rk_le : 4 * rSeq k ≤ c_pot * R := by
      have hk1 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : 2 * rSeq k ≤ (2 : ℝ) ^ K * (4 * T) := by
        calc 2 * rSeq k = (2 : ℝ) ^ (k + 1) * (4 * T) := by dsimp only [rSeq]; rw [pow_succ']; ring
          _ ≤ (2 : ℝ) ^ K * (4 * T) := mul_le_mul_of_nonneg_right hk1 (by positivity)
      calc 4 * rSeq k = 2 * (2 * rSeq k) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ K * (4 * T)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 2 * ((c_pot / 4) * R) := mul_le_mul_of_nonneg_left hK_le (by norm_num)
        _ = (1 / 2) * (c_pot * R) := by ring
        _ ≤ 1 * (c_pot * R) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hcpot.le hR.le)
        _ = c_pot * R := one_mul _
    have hrk1 : rSeq (k + 1) = 2 * rSeq k := by dsimp [rSeq]; rw [pow_succ']; ring
    have hstep := dyadic_annulus_pot_bound z hCpot hCcut hCff hα0 hT1 hB hrk_ge4T h4rk_le
      hcut hFfar_cd hFfar_der hpot
    dsimp only [χSeq]
    rw [hrk1, show 2 * (2 * rSeq k) = 4 * rSeq k by ring]
    refine hstep.trans_eq ?_
    have hrk_expand : (rSeq k) ^ (-(α + γ)) = ((2 : ℝ) ^ (-(α + γ))) ^ k * (4 : ℝ) ^ (-(α + γ)) * T ^ (-(α + γ)) := by
      dsimp only [rSeq]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hT_pos.le,
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm (k : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      ring
    have hT_comb : T ^ (d : ℝ) * T ^ (-(α + γ)) = T ^ (s - γ) := by
      rw [← Real.rpow_add hT_pos]; congr 1; dsimp [α]; ring
    dsimp only [C_ann_step]
    rw [hrk_expand]
    calc C_pot * ((2 : ℝ) ^ m_pot * (2 * C_cut) * C_ff * (4 : ℝ) ^ m_pot) * (4 : ℝ) ^ ((d : ℝ) - γ) * B *
            T ^ (d : ℝ) * (((2 : ℝ) ^ (-(α + γ))) ^ k * (4 : ℝ) ^ (-(α + γ)) * T ^ (-(α + γ)))
        = C_pot * ((2 : ℝ) ^ m_pot * (2 * C_cut) * C_ff * (4 : ℝ) ^ m_pot) * (4 : ℝ) ^ ((d : ℝ) - γ) *
            (4 : ℝ) ^ (-(α + γ)) * B * (T ^ (d : ℝ) * T ^ (-(α + γ))) * ((2 : ℝ) ^ (-(α + γ))) ^ k := by ring
      _ = _ := by rw [hT_comb]
  -- Step 5: Large-scale remainder (1 - χSeq K) * F_far via large_scale_piece_pot_bound
  have hrK_gt : (c_pot / 8) * R < rSeq K := by
    have h1 : (2 : ℝ) ^ (K + 1) * (4 * T) = 2 * rSeq K := by dsimp [rSeq]; rw [pow_succ']; ring
    linarith
  have hrK_ge4T : 4 * T ≤ rSeq K := by
    dsimp only [rSeq]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    calc 4 * T = 1 * (4 * T) := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ K * (4 * T) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hr₀R_ge1 : 1 ≤ r₀ * R := by
    have h3 : min (c_pot / 32) (1 / 64) ≤ r₀ := by
      dsimp only [r₀]; exact min_le_min (by linarith) (by norm_num)
    have h4 : 1 ≤ min (c_pot / 32) (1 / 64) * R := hT1.trans hT_sm
    exact h4.trans (mul_le_mul_of_nonneg_right h3 hR.le)
  have hmac_piece_bd : ∀ p ∈ P,
      |R ^ d * ∫ y : S d, F0 s x y *
          (η p (R⁻¹ • (R • (y : Amb d))) * (1 - χSeq K (R • (y : Amb d))) *
            F_far (R • (y : Amb d))) ∂(surfMeasure d)| ≤
        C_mac_piece * B * T ^ (s - γ) := fun p hp =>
    large_scale_piece_pot_bound z p hN hcpot hcpot_le hCpot hγ0 hα0 hr₀_pos hr₀_le hr₀_cpot
      hCpou hCcut hCff hT1 hTR hB hrK_gt hrK_ge4T hr₀R_ge1
      (hη_cd p hp) (hη_supp p hp) (hη_der p hp) hcut hFfar_cd hFfar_der hpot
  -- Step 6: Combine near + dyadic annuli + large-scale remainder
  have hfar_split : R ^ d * ∫ y : S d, F0 s x y * ((1 - χ₀ (R • (y : Amb d))) * F_far (R • (y : Amb d)))
        ∂(surfMeasure d) =
      (∑ k ∈ Finset.range K, R ^ d * ∫ y : S d, F0 s x y *
        ((χSeq (k + 1) (R • (y : Amb d)) - χSeq k (R • (y : Amb d))) * F_far (R • (y : Amb d)))
        ∂(surfMeasure d)) +
      (∑ p ∈ P, R ^ d * ∫ y : S d, F0 s x y *
        (η p (R⁻¹ • (R • (y : Amb d))) * (1 - χSeq K (R • (y : Amb d))) * F_far (R • (y : Amb d)))
        ∂(surfMeasure d)) := by
    have hi_k : ∀ k ∈ Finset.range K, Integrable (fun y : S d => F0 s x y *
        ((χSeq (k + 1) (R • (y : Amb d)) - χSeq k (R • (y : Amb d))) * F_far (R • (y : Amb d))))
        (surfMeasure d) := fun k _ => hmul_int _ (((Part6bCapDiscrepancy.capCut_contDiff _ _ _).continuous.sub
      (Part6bCapDiscrepancy.capCut_contDiff _ _ _).continuous).mul hFfar_cd.continuous)
    have hi_p : ∀ p ∈ P, Integrable (fun y : S d => F0 s x y *
        (η p (R⁻¹ • (R • (y : Amb d))) * (1 - χSeq K (R • (y : Amb d))) * F_far (R • (y : Amb d))))
        (surfMeasure d) := fun p hp => hmul_int _ ((((hη_cd p hp).continuous.comp
      ((continuous_const (y := R⁻¹)).smul continuous_id)).mul
      (continuous_const.sub (Part6bCapDiscrepancy.capCut_contDiff _ _ _).continuous)).mul hFfar_cd.continuous)
    have hsum_int : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → S d → ℝ),
        (∀ i ∈ s, Integrable (f i) (surfMeasure d)) →
        Integrable (fun y : S d => ∑ i ∈ s, f i y) (surfMeasure d) := fun s f hf => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hI1 := hsum_int (Finset.range K)
      (fun k y => F0 s x y * ((χSeq (k + 1) (R • (y : Amb d)) - χSeq k (R • (y : Amb d))) *
        F_far (R • (y : Amb d)))) hi_k
    let _ : DecidableEq (S d) := Classical.decEq _
    have hI2 := hsum_int P
      (fun p y => F0 s x y * (η p (R⁻¹ • (R • (y : Amb d))) * (1 - χSeq K (R • (y : Amb d))) *
        F_far (R • (y : Amb d)))) hi_p
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add,
      ← integral_finsetSum (Finset.range K) hi_k, ← integral_finsetSum P hi_p,
      ← integral_add hI1 hI2]
    refine congr_arg (R ^ d * ·) (integral_congr_ae (ae_of_all _ fun y => ?_))
    dsimp only
    have hη_y : ∑ p ∈ P, η p (R⁻¹ • (R • (y : Amb d))) = 1 := by
      simp_rw [inv_smul_smul₀ hR.ne']; exact hη_sum y
    calc F0 s x y * ((1 - χ₀ (R • (y : Amb d))) * F_far (R • (y : Amb d)))
        = F0 s x y * (((∑ k ∈ Finset.range K, (χSeq (k + 1) (R • (y : Amb d)) - χSeq k (R • (y : Amb d)))) +
            (1 - χSeq K (R • (y : Amb d)))) * F_far (R • (y : Amb d))) := by rw [htelesc]
      _ = F0 s x y * ((∑ k ∈ Finset.range K, (χSeq (k + 1) (R • (y : Amb d)) - χSeq k (R • (y : Amb d)))) *
            F_far (R • (y : Amb d))) +
          F0 s x y * ((∑ p ∈ P, η p (R⁻¹ • (R • (y : Amb d)))) * (1 - χSeq K (R • (y : Amb d))) *
            F_far (R • (y : Amb d))) := by rw [hη_y, one_mul]; ring
      _ = (∑ k ∈ Finset.range K, F0 s x y * ((χSeq (k + 1) (R • (y : Amb d)) - χSeq k (R • (y : Amb d))) *
            F_far (R • (y : Amb d)))) +
          (∑ p ∈ P, F0 s x y * (η p (R⁻¹ • (R • (y : Amb d))) * (1 - χSeq K (R • (y : Amb d))) *
            F_far (R • (y : Amb d)))) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hgeom : ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-(α + γ))) ^ k ≤ (1 - (2 : ℝ) ^ (-(α + γ)))⁻¹ := by
    rw [geom_sum_eq hq_lt1.ne]
    have hnum : 0 ≤ ((2 : ℝ) ^ (-(α + γ))) ^ K := by positivity
    rw [show (((2 : ℝ) ^ (-(α + γ))) ^ K - 1) / ((2 : ℝ) ^ (-(α + γ)) - 1) =
        (1 - ((2 : ℝ) ^ (-(α + γ))) ^ K) / (1 - (2 : ℝ) ^ (-(α + γ))) by
      have : (2 : ℝ) ^ (-(α + γ)) - 1 = -(1 - (2 : ℝ) ^ (-(α + γ))) := by ring
      rw [this, div_neg, neg_div']; ring]
    rw [div_eq_mul_inv]
    calc (1 - ((2 : ℝ) ^ (-(α + γ))) ^ K) * (1 - (2 : ℝ) ^ (-(α + γ)))⁻¹
        ≤ 1 * (1 - (2 : ℝ) ^ (-(α + γ)))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hden_pos.le)
      _ = (1 - (2 : ℝ) ^ (-(α + γ)))⁻¹ := one_mul _
  have hann_sum_bd : |∑ k ∈ Finset.range K, R ^ d * ∫ y : S d, F0 s x y *
      ((χSeq (k + 1) (R • (y : Amb d)) - χSeq k (R • (y : Amb d))) * F_far (R • (y : Amb d)))
      ∂(surfMeasure d)| ≤ C_ann_t * B * T ^ (s - γ) := by
    calc |∑ k ∈ Finset.range K, _|
        ≤ ∑ k ∈ Finset.range K, |R ^ d * ∫ y : S d, F0 s x y *
            ((χSeq (k + 1) (R • (y : Amb d)) - χSeq k (R • (y : Amb d))) * F_far (R • (y : Amb d)))
            ∂(surfMeasure d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, C_ann_step * B * T ^ (s - γ) * ((2 : ℝ) ^ (-(α + γ))) ^ k :=
          Finset.sum_le_sum hann_bd
      _ = C_ann_step * B * T ^ (s - γ) * ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-(α + γ))) ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ C_ann_step * B * T ^ (s - γ) * (1 - (2 : ℝ) ^ (-(α + γ)))⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = C_ann_t * B * T ^ (s - γ) := by dsimp only [C_ann_t]; ring
  have hmac_sum_bd : |∑ p ∈ P, R ^ d * ∫ y : S d, F0 s x y *
      (η p (R⁻¹ • (R • (y : Amb d))) * (1 - χSeq K (R • (y : Amb d))) * F_far (R • (y : Amb d)))
      ∂(surfMeasure d)| ≤ C_mac_t * B * T ^ (s - γ) := by
    calc |∑ p ∈ P, _|
        ≤ ∑ p ∈ P, |R ^ d * ∫ y : S d, F0 s x y *
            (η p (R⁻¹ • (R • (y : Amb d))) * (1 - χSeq K (R • (y : Amb d))) * F_far (R • (y : Amb d)))
            ∂(surfMeasure d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P, C_mac_piece * B * T ^ (s - γ) := Finset.sum_le_sum hmac_piece_bd
      _ = C_mac_t * B * T ^ (s - γ) := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [C_mac_t]; ring
  rw [hinv.2, abs_mul, abs_of_pos (inv_pos.mpr hinv_pos), hint_total, hfar_split]
  have htri : |(R ^ d * ∫ y : S d, F0 s x y * Ψ_near (R • (y : Amb d)) ∂(surfMeasure d)) +
      ((∑ k ∈ Finset.range K, R ^ d * ∫ y : S d, F0 s x y *
          ((χSeq (k + 1) (R • (y : Amb d)) - χSeq k (R • (y : Amb d))) * F_far (R • (y : Amb d)))
          ∂(surfMeasure d)) +
        (∑ p ∈ P, R ^ d * ∫ y : S d, F0 s x y *
          (η p (R⁻¹ • (R • (y : Amb d))) * (1 - χSeq K (R • (y : Amb d))) * F_far (R • (y : Amb d)))
          ∂(surfMeasure d)))| ≤
      (C_near_t + C_ann_t + C_mac_t) * B * T ^ (s - γ) := by
    have h1 := abs_add_le
      (R ^ d * ∫ y : S d, F0 s x y * Ψ_near (R • (y : Amb d)) ∂(surfMeasure d))
      ((∑ k ∈ Finset.range K, R ^ d * ∫ y : S d, F0 s x y *
          ((χSeq (k + 1) (R • (y : Amb d)) - χSeq k (R • (y : Amb d))) * F_far (R • (y : Amb d)))
          ∂(surfMeasure d)) +
        (∑ p ∈ P, R ^ d * ∫ y : S d, F0 s x y *
          (η p (R⁻¹ • (R • (y : Amb d))) * (1 - χSeq K (R • (y : Amb d))) * F_far (R • (y : Amb d)))
          ∂(surfMeasure d)))
    have h2 := abs_add_le
      (∑ k ∈ Finset.range K, R ^ d * ∫ y : S d, F0 s x y *
          ((χSeq (k + 1) (R • (y : Amb d)) - χSeq k (R • (y : Amb d))) * F_far (R • (y : Amb d)))
          ∂(surfMeasure d))
      (∑ p ∈ P, R ^ d * ∫ y : S d, F0 s x y *
          (η p (R⁻¹ • (R • (y : Amb d))) * (1 - χSeq K (R • (y : Amb d))) * F_far (R • (y : Amb d)))
          ∂(surfMeasure d))
    linarith
  calc (Part3aRieszInv.invConst d α)⁻¹ * |_|
      ≤ (Part3aRieszInv.invConst d α)⁻¹ * ((C_near_t + C_ann_t + C_mac_t) * B * T ^ (s - γ)) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hinv_pos.le)
    _ = C_loc * B * T ^ (s - γ) := by dsimp only [C_loc]; ring

/-! ### 4. Global §S10 Inversion and `SmoothCountConfig` Exports -/

/-- Global §S10 smooth-count bound in unit-sphere form (for ALL `T ≥ 1`, `0 < γ ≤ 1`):
from `PotBound` at regularity `m_pot` and gain `γ`, deduce smooth count at regularity `m_pot + 1`
and exponent `s - γ = d - (α + γ)`. -/
theorem smooth_count_of_potBound {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (m_pot : ℕ) {c_pot C_pot γ : ℝ} (hcpot : 0 < c_pot) (hcpot_le : c_pot ≤ 1)
    (hCpot : 0 < C_pot) (hγ0 : 0 < γ) (hγ_le : γ ≤ 1) :
    ∃ C_glob : ℝ, 0 < C_glob ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d},
        PotBound d s N x m_pot c_pot C_pot γ →
        ∀ (z : S d) {T B : ℝ}, 1 ≤ T → 0 ≤ B →
          ∀ {ψ : Amb d → ℝ}, ContDiff ℝ ((m_pot + 1 : ℕ) : ℕ∞) ψ →
            (∀ y : S d, T * h0 d N < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0) →
            (∀ j ≤ m_pot + 1, ∀ v : Amb d, ‖v‖ ≤ 2 →
              ‖iteratedFDeriv ℝ j ψ v‖ ≤ B * (T * h0 d N) ^ (-(j : ℝ))) →
            |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤
              C_glob * B * T ^ (s - γ) := by
  have hs_sub_γ_pos : 0 < s - γ := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨c_small, C_loc, hcs_pos, hcs_64, _, hCloc, hloc⟩ :=
    smooth_count_local_of_potBound hd hs_gt hsd m_pot hcpot hcpot_le hCpot hγ0
  let r₀ : ℝ := c_small / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le : r₀ ≤ 1 / 4 := by dsimp [r₀]; linarith
  obtain ⟨P, η, C_pou, hCpou, hη_cd, _, hη_supp, hη_sum, hη_der⟩ :=
    sphere_partition_of_unity hd hr₀_pos hr₀_le (m_pot + 1)
  let M_scale : ℝ := (2 : ℝ) ^ (m_pot + 1) * C_pou * (c_small⁻¹) ^ (m_pot + 1)
  let C_glob : ℝ := C_loc + (P.card : ℝ) * C_loc * M_scale + 2 * (r₀⁻¹) ^ d
  refine ⟨C_glob, by positivity, fun {N} hN {x} hpot z {T B} hT1 hB {ψ} hψ_cd hψ_supp hψ_der => ?_⟩
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let h : ℝ := h0 d N
  have hR : 0 < R := Part4bClippedEnergy.scaleR_pos hN
  have hh : 0 < h := h0_pos (by omega)
  have hRh : R * h = 1 := Part4bClippedEnergy.scaleR_mul_inv hN
  by_cases hsmall : T ≤ c_small * R
  · have h1 := hloc hN hpot z hT1 hsmall hB hψ_cd hψ_supp hψ_der
    have hle : C_loc ≤ C_glob := by dsimp [C_glob]; linarith [show 0 ≤ (P.card : ℝ) * C_loc * M_scale + 2 * (r₀⁻¹) ^ d by positivity]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hB) (by positivity))
  · push Not at hsmall
    by_cases htiny : r₀ * R < 1
    · have hN_le : (N : ℝ) ≤ (r₀⁻¹) ^ d := by
        have hR_le : R ≤ r₀⁻¹ := by
          rw [← one_div, le_div_iff₀ hr₀_pos]; linarith [mul_comm r₀ R]
        rw [← Part4bClippedEnergy.scaleR_pow_d (d := d) (by omega) hN]
        exact pow_le_pow_left₀ hR.le hR_le d
      have hψ_bd : ∀ y : S d, |ψ (y : Amb d)| ≤ B := fun y => by
        have h0 := hψ_der 0 (Nat.zero_le _) (y : Amb d) (by simp)
        simpa [norm_iteratedFDeriv_zero] using h0
      have hsum_le : |∑ i : Fin N, ψ (x i : Amb d)| ≤ (N : ℝ) * B := by
        calc |∑ i : Fin N, ψ (x i : Amb d)| ≤ ∑ i : Fin N, |ψ (x i : Amb d)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin N, B := Finset.sum_le_sum fun i _ => hψ_bd (x i)
          _ = (N : ℝ) * B := by simp
      have hint_le : |∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤ B := by
        have hc : Continuous (fun y : S d => ψ (y : Amb d)) := hψ_cd.continuous.comp continuous_subtype_val
        calc |∫ y : S d, ψ (y : Amb d) ∂(sigma d)|
            ≤ ∫ y : S d, |ψ (y : Amb d)| ∂(sigma d) := abs_integral_le_integral_abs
          _ ≤ ∫ _y : S d, B ∂(sigma d) :=
              integral_mono (hc.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                (integrable_const B) hψ_bd
          _ = B := by rw [integral_const, smul_eq_mul, measureReal_def, measure_univ]; simp
      have hT_ge1 : 1 ≤ T ^ (s - γ) := Real.one_le_rpow hT1 hs_sub_γ_pos.le
      calc |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)|
          ≤ |∑ i : Fin N, ψ (x i : Amb d)| + (N : ℝ) * |∫ y : S d, ψ (y : Amb d) ∂(sigma d)| := by
            have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
            have := abs_sub (∑ i : Fin N, ψ (x i : Amb d)) ((N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d))
            rwa [abs_mul, hNabs] at this
        _ ≤ (N : ℝ) * B + (N : ℝ) * B := add_le_add hsum_le (mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg N))
        _ = 2 * (N : ℝ) * B := by ring
        _ ≤ 2 * (r₀⁻¹) ^ d * B := by gcongr
        _ ≤ (2 * (r₀⁻¹) ^ d * B) * T ^ (s - γ) := by
            calc 2 * (r₀⁻¹) ^ d * B = (2 * (r₀⁻¹) ^ d * B) * 1 := (mul_one _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_left hT_ge1 (by positivity)
        _ ≤ C_glob * B * T ^ (s - γ) := by
            have hle : 2 * (r₀⁻¹) ^ d ≤ C_glob := by
              dsimp [C_glob]; linarith [show 0 ≤ C_loc + (P.card : ℝ) * C_loc * M_scale by positivity]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hB) (by positivity)
    · push Not at htiny
      let T_loc : ℝ := r₀ * R
      have hTloc_ge1 : 1 ≤ T_loc := htiny
      have hTloc_sm : T_loc ≤ c_small * R := by
        dsimp [T_loc, r₀]; exact mul_le_mul_of_nonneg_right (by linarith) hR.le
      have hTloc_le_T : T_loc ≤ T := hTloc_sm.trans hsmall.le
      have hTloc_h : T_loc * h = r₀ := by
        dsimp only [T_loc]; rw [mul_assoc, hRh, mul_one]
      have hTh_gt : c_small < T * h := by
        calc c_small = (c_small * R) * h := by rw [mul_assoc, hRh, mul_one]
          _ < T * h := mul_lt_mul_of_pos_right hsmall hh
      have hdecomp_sum : (∑ i : Fin N, ψ (x i : Amb d)) =
          ∑ p ∈ P, ∑ i : Fin N, (η p (x i : Amb d) * ψ (x i : Amb d)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, hη_sum (x i), one_mul]
      have hdecomp_int : ∫ y : S d, ψ (y : Amb d) ∂(sigma d) =
          ∑ p ∈ P, ∫ y : S d, (η p (y : Amb d) * ψ (y : Amb d)) ∂(sigma d) := by
        have hint_p : ∀ p ∈ P, Integrable (fun y : S d => η p (y : Amb d) * ψ (y : Amb d)) (sigma d) :=
          fun p hp => (((hη_cd p hp).continuous.mul hψ_cd.continuous).comp continuous_subtype_val).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_finsetSum P hint_p]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only; rw [← Finset.sum_mul, hη_sum y, one_mul]
      have hpiece : ∀ p ∈ P,
          |(∑ i : Fin N, η p (x i : Amb d) * ψ (x i : Amb d)) -
            (N : ℝ) * ∫ y : S d, η p (y : Amb d) * ψ (y : Amb d) ∂(sigma d)| ≤
          C_loc * (M_scale * B) * T ^ (s - γ) := fun p hp => by
        have hcd_p : ContDiff ℝ ((m_pot + 1 : ℕ) : ℕ∞) (fun v : Amb d => η p v * ψ v) :=
          ((hη_cd p hp).of_le (by exact_mod_cast (le_top : ((m_pot + 1 : ℕ) : ℕ∞) ≤ ⊤))).mul hψ_cd
        have hsupp_p : ∀ y : S d, T_loc * h < ‖(y : Amb d) - (p : Amb d)‖ →
            η p (y : Amb d) * ψ (y : Amb d) = 0 := fun y hy => by
          rw [hTloc_h] at hy; rw [hη_supp p hp (y : Amb d) hy.le, zero_mul]
        have hder_p : ∀ j ≤ m_pot + 1, ∀ v : Amb d, ‖v‖ ≤ 2 →
            ‖iteratedFDeriv ℝ j (fun w : Amb d => η p w * ψ w) v‖ ≤
              (M_scale * B) * (T_loc * h) ^ (-(j : ℝ)) := fun j hj v hv => by
          have hleib := norm_iteratedFDeriv_mul_le
            ((hη_cd p hp).of_le (by exact_mod_cast (le_top : ((m_pot + 1 : ℕ) : ℕ∞) ≤ ⊤)))
            hψ_cd v (by exact_mod_cast hj)
          have hTloc_inv_ge1 : 1 ≤ (T_loc * h) ^ (-(j : ℝ)) := by
            rw [hTloc_h, Real.rpow_neg hr₀_pos.le, ← Real.inv_rpow hr₀_pos.le]
            exact Real.one_le_rpow ((one_le_inv₀ hr₀_pos).mpr (by linarith)) (Nat.cast_nonneg j)
          have hsum_c : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (m_pot + 1) := pow_le_pow_right₀ (by norm_num) hj
          have hcs_inv_ge1 : 1 ≤ c_small⁻¹ := (one_le_inv₀ hcs_pos).mpr (by linarith)
          calc ‖iteratedFDeriv ℝ j (fun w => η p w * ψ w) v‖
              ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                  ‖iteratedFDeriv ℝ i (η p) v‖ * ‖iteratedFDeriv ℝ (j - i) ψ v‖ := hleib
            _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C_pou * (B * (c_small⁻¹) ^ (m_pot + 1)) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have h1 := hη_der p hp i (by omega) v hv
                have h2 : ‖iteratedFDeriv ℝ (j - i) ψ v‖ ≤ B * (c_small⁻¹) ^ (m_pot + 1) := by
                  have ha := hψ_der (j - i) (by omega) v hv
                  have hpow : (T * h) ^ (-((j - i : ℕ) : ℝ)) ≤ (c_small⁻¹) ^ (m_pot + 1) := by
                    have hb := Real.rpow_le_rpow_of_nonpos hcs_pos hTh_gt.le
                      (neg_nonpos.mpr (Nat.cast_nonneg (j - i)))
                    rw [Real.rpow_neg hcs_pos.le, ← Real.inv_rpow hcs_pos.le, Real.rpow_natCast] at hb
                    exact hb.trans (pow_le_pow_right₀ hcs_inv_ge1 (by omega))
                  exact ha.trans (mul_le_mul_of_nonneg_left hpow hB)
                exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
            _ = (2 : ℝ) ^ j * (C_pou * (c_small⁻¹) ^ (m_pot + 1) * B) := by
                rw [← hsum_c, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ (2 : ℝ) ^ (m_pot + 1) * (C_pou * (c_small⁻¹) ^ (m_pot + 1) * B) :=
                mul_le_mul_of_nonneg_right h2j (by positivity)
            _ = (M_scale * B) * 1 := by dsimp only [M_scale]; ring
            _ ≤ (M_scale * B) * (T_loc * h) ^ (-(j : ℝ)) :=
                mul_le_mul_of_nonneg_left hTloc_inv_ge1 (by positivity)
        have hloc_p := hloc hN hpot p hTloc_ge1 hTloc_sm (by positivity) hcd_p hsupp_p hder_p
        have hpow_le : T_loc ^ (s - γ) ≤ T ^ (s - γ) :=
          Real.rpow_le_rpow (by positivity) hTloc_le_T hs_sub_γ_pos.le
        exact hloc_p.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      rw [hdecomp_sum, hdecomp_int, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ p ∈ P, _|
          ≤ ∑ p ∈ P, |(∑ i : Fin N, η p (x i : Amb d) * ψ (x i : Amb d)) -
              (N : ℝ) * ∫ y : S d, η p (y : Amb d) * ψ (y : Amb d) ∂(sigma d)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ P, C_loc * (M_scale * B) * T ^ (s - γ) := Finset.sum_le_sum hpiece
        _ = (P.card : ℝ) * C_loc * M_scale * B * T ^ (s - γ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ C_glob * B * T ^ (s - γ) := by
            have : (P.card : ℝ) * C_loc * M_scale ≤ C_glob := by
              dsimp [C_glob]; linarith [show 0 ≤ C_loc + 2 * (r₀⁻¹) ^ d by positivity]
            gcongr

/-- Convert any unit-sphere smooth-count bound at exponent `s_exp = d - p` into
`Part4bClippedEnergy.SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x`. -/
theorem smoothCountConfig_of_unit_smooth_count {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (m_ord : ℕ) {C_sc : ℝ} (hCsc : 0 < C_sc) :
    ∃ c_sep C_cov : ℝ, 0 < c_sep ∧ 0 < C_cov ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d}, IsMinimizer d s N x →
        (∀ (z : S d) {T B : ℝ}, 1 ≤ T → 0 ≤ B →
          ∀ {ψ : Amb d → ℝ}, ContDiff ℝ (m_ord : ℕ) ψ →
            (∀ y : S d, T * h0 d N < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0) →
            (∀ j ≤ m_ord, ∀ v : Amb d, ‖v‖ ≤ 2 →
              ‖iteratedFDeriv ℝ j ψ v‖ ≤ B * (T * h0 d N) ^ (-(j : ℝ))) →
            |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤
              C_sc * B * T ^ ((d : ℝ) - p)) →
        Part4bClippedEnergy.SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x := by
  obtain ⟨c_sep, C_cov, hc_sep, hC_cov, hsc⟩ := minimizer_separation_and_covering hd hs_gt hsd
  refine ⟨c_sep, C_cov, hc_sep, hC_cov, fun {N} hN {x} hmin hunit => ?_⟩
  obtain ⟨hsep, hcov⟩ := hsc N hN x hmin
  refine ⟨hN, hmin, hc_sep, hC_cov, hCsc, ?_, ?_, ?_⟩
  · intro i j hij
    simpa [h0, neg_div] using hsep i j hij
  · intro z
    simpa [h0, neg_div] using hcov z
  · intro R x₀ t B ψ hx₀ ht1 _ht3R hB hψ_cd hψ_supp hψ_der
    have hR : 0 < R := Part4bClippedEnergy.scaleR_pos hN
    have hh : 0 < h0 d N := h0_pos (by omega)
    have hRh : R * h0 d N = 1 := Part4bClippedEnergy.scaleR_mul_inv hN
    let z : S d := ⟨R⁻¹ • x₀, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
        hx₀, inv_mul_cancel₀ hR.ne']⟩
    have hRz : R • (z : Amb d) = x₀ := by
      change R • (R⁻¹ • x₀) = x₀
      rw [smul_inv_smul₀ hR.ne']
    let ψ_u : Amb d → ℝ := fun v => ψ (R • v)
    have hψu_cd : ContDiff ℝ (m_ord : ℕ) ψ_u := hψ_cd.comp (contDiff_id.const_smul R)
    have hψu_supp : ∀ y : S d, t * h0 d N < ‖(y : Amb d) - (z : Amb d)‖ → ψ_u (y : Amb d) = 0 :=
      fun y hy => by
        apply hψ_supp
        rw [← hRz, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
        have h1 := mul_lt_mul_of_pos_left hy hR
        calc t = R * (t * h0 d N) := by rw [← mul_assoc, mul_comm R t, mul_assoc, hRh, mul_one]
          _ < R * ‖(y : Amb d) - (z : Amb d)‖ := h1
    have hψu_der : ∀ j ≤ m_ord, ∀ v : Amb d, ‖v‖ ≤ 2 →
        ‖iteratedFDeriv ℝ j ψ_u v‖ ≤ B * (t * h0 d N) ^ (-(j : ℝ)) := fun j hj v _ => by
      have h1 := norm_iteratedFDeriv_comp_smul_le hψ_cd hR hj v
      have h2 := hψ_der j hj (R • v)
      have hpow : R ^ j * t ^ (-(j : ℝ)) = (t * h0 d N) ^ (-(j : ℝ)) := by
        rw [Real.mul_rpow (by linarith) hh.le, Real.rpow_neg hh.le, Real.rpow_natCast,
          ← inv_pow, show (h0 d N)⁻¹ = R from (eq_inv_of_mul_eq_one_left hRh).symm]
        ring
      calc ‖iteratedFDeriv ℝ j ψ_u v‖
          ≤ R ^ j * ‖iteratedFDeriv ℝ j ψ (R • v)‖ := h1
        _ ≤ R ^ j * (B * t ^ (-(j : ℝ))) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hR.le j)
        _ = B * (R ^ j * t ^ (-(j : ℝ))) := by ring
        _ = B * (t * h0 d N) ^ (-(j : ℝ)) := by rw [hpow]
    have hres := hunit z ht1 hB hψu_cd hψu_supp hψu_der
    dsimp only [ψ_u] at hres
    exact hres

/-- Initial `SmoothCountConfig` at exponent `p = α = d - s` and regularity `m_ord = 2`
directly from `Part3eInitialCount.initial_smooth_count`. -/
theorem initial_smoothCountConfig {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) :
    ∃ (c_sep C_cov C_sc : ℝ), 0 < c_sep ∧ 0 < C_cov ∧ 0 < C_sc ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d}, IsMinimizer d s N x →
        Part4bClippedEnergy.SmoothCountConfig d N s ((d : ℝ) - s) 2 c_sep C_cov C_sc x := by
  obtain ⟨C_sc, hCsc, hinit⟩ := initial_smooth_count hd hs_gt hsd
  obtain ⟨c_sep, C_cov, hc_sep, hC_cov, hcfg⟩ :=
    smoothCountConfig_of_unit_smooth_count (p := (d : ℝ) - s) hd hs_gt hsd 2 hCsc
  refine ⟨c_sep, C_cov, C_sc, hc_sep, hC_cov, hCsc, fun {N} hN {x} hmin => ?_⟩
  apply hcfg hN hmin
  intro z T B hT hB ψ hψ_cd hψ_supp hψ_der
  have hexp : (d : ℝ) - ((d : ℝ) - s) = s := by ring
  rw [hexp]
  exact hinit N hN x hmin z hT hB hψ_cd hψ_supp hψ_der

/-- Upgraded `SmoothCountConfig` at exponent `p = α + γ` and regularity `m_pot + 1`
from `PotBound` at regularity `m_pot` and gain `γ ∈ (0, 1]`. -/
theorem smoothCountConfig_of_potBound {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (m_pot : ℕ) {c_pot C_pot γ : ℝ} (hcpot : 0 < c_pot) (hcpot_le : c_pot ≤ 1)
    (hCpot : 0 < C_pot) (hγ0 : 0 < γ) (hγ_le : γ ≤ 1) :
    ∃ (c_sep C_cov C_sc : ℝ), 0 < c_sep ∧ 0 < C_cov ∧ 0 < C_sc ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d}, IsMinimizer d s N x →
        PotBound d s N x m_pot c_pot C_pot γ →
        Part4bClippedEnergy.SmoothCountConfig d N s (((d : ℝ) - s) + γ) (m_pot + 1)
          c_sep C_cov C_sc x := by
  obtain ⟨C_sc, hCsc, hglob⟩ :=
    smooth_count_of_potBound hd hs_gt hsd m_pot hcpot hcpot_le hCpot hγ0 hγ_le
  obtain ⟨c_sep, C_cov, hc_sep, hC_cov, hcfg⟩ :=
    smoothCountConfig_of_unit_smooth_count (p := ((d : ℝ) - s) + γ) hd hs_gt hsd (m_pot + 1) hCsc
  refine ⟨c_sep, C_cov, C_sc, hc_sep, hC_cov, hCsc, fun {N} hN {x} hmin hpot => ?_⟩
  apply hcfg hN hmin
  intro z T B hT hB ψ hψ_cd hψ_supp hψ_der
  have hexp : (d : ℝ) - (((d : ℝ) - s) + γ) = s - γ := by ring
  rw [hexp]
  exact hglob hN hpot z hT hB hψ_cd hψ_supp hψ_der

/-- Direct bridge to `Part6bCapDiscrepancy.SmoothCountHalfPower d s` from a uniform
`PotBound` at gain `γ = 1/2`. -/
theorem smoothCountHalfPower_of_potBound_half {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (m_pot : ℕ) {c_pot C_pot : ℝ} (hcpot : 0 < c_pot) (hcpot_le : c_pot ≤ 1)
    (hCpot : 0 < C_pot)
    (hpot : ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d}, IsMinimizer d s N x →
      PotBound d s N x m_pot c_pot C_pot (1 / 2)) :
    Part6bCapDiscrepancy.SmoothCountHalfPower d s := by
  obtain ⟨c_sep, _, hc_sep, _, hsc⟩ := minimizer_separation_and_covering hd hs_gt hsd
  obtain ⟨C_glob, hCglob, hglob⟩ :=
    smooth_count_of_potBound (γ := 1 / 2) hd hs_gt hsd m_pot hcpot hcpot_le hCpot (by norm_num) (by norm_num)
  refine ⟨⟨c_sep, hc_sep, fun N hN x hmin => (hsc N hN x hmin).1⟩,
    ⟨m_pot + 1, C_glob, hCglob, fun N hN x hmin z T B hT hB ψ hψ_cd hψ_supp hψ_der =>
      hglob hN (hpot hN hmin) z hT hB hψ_cd hψ_supp hψ_der⟩⟩

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aCountUpgrade
