import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5aStressOps

/-!
# Stress Constant Bound, Mixed-Derivative Product Rule, and Tangential Linearization Error

This module completes the auxiliary operator estimates for §S8–§S10:
- Section 1: Smooth cutoff `tanIdCut`, uniform bound `|stressConst d N x s| ≤ C`, and cutoff
  difference `|stressOp R (tanId R) - stressOp W (tanId R)| ≤ C * N * W ^ (-a_exp)`.
- Section 2: `ptsDoubleOn_swap_vars` and the mixed-derivative bilinear product rule
  `mixed_iteratedFDeriv_bilin_rescaled`.
- Section 3: Support-localized mixed-derivative shell bound `ptsDoubleOn_mixed_shell_supp_bound`
  and the unified tangential linearization error double-integral bound `tanLinErr_double_bound`
  used by both (S9) and §S10 `first_var_bound`.
-/

noncomputable section

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion

/-! ## Section 1: Smooth Cutoff `tanId`, Uniform Bound on `c_*`, and `tanId` Cutoff Difference -/

/-- Globally compactly supported cutoff of `Part4bGeomOps.tanId R`, agreeing with `tanId R` on `S_R^d`. -/
noncomputable def tanIdCut {d : ℕ} (R : ℝ) (y : Amb d) : Amb d →L[ℝ] Amb d :=
  stressChi (‖y‖ / (2 * R)) • Part4bGeomOps.tanId R y

lemma tanIdCut_eq_on_sphere {d : ℕ} {R : ℝ} (hR : 0 < R) {y : Amb d} (hy : ‖y‖ = R) :
    tanIdCut R y = Part4bGeomOps.tanId R y := by
  dsimp only [tanIdCut]
  have h1 : stressChi (‖y‖ / (2 * R)) = 1 :=
    stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (by rw [hy]; linarith))
  rw [h1, one_smul]

lemma tanIdCut_bounds {d : ℕ} (k : ℕ) :
    ∃ C_tc : ℝ, 1 ≤ C_tc ∧
      ∀ {R : ℝ}, 0 < R →
        ContDiff ℝ (k : ℕ) (tanIdCut (d := d) R) ∧
        (∀ j ≤ k, ∀ y : Amb d, ‖iteratedFDeriv ℝ j (tanIdCut (d := d) R) y‖ ≤ C_tc * R ^ (-(j : ℝ))) := by
  obtain ⟨C_tid, hC_tid, htid⟩ := Part4bGeomOps.tanId_iteratedFDeriv_bound_mul (d := d) 4 (by norm_num) k
  obtain ⟨C_rad, hC_rad, hrad⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) k
  set C_tc : ℝ := max 1 ((2 ^ k : ℝ) * C_rad * C_tid)
  refine ⟨C_tc, le_max_left _ _, fun {R} hR => ?_⟩
  have hchi_cd : ContDiff ℝ ∞ (fun y : Amb d => stressChi (‖y‖ / (2 * R))) := by
    have heq : (fun y : Amb d => stressChi (‖y‖ / (2 * R))) =
        fun y => stressChi (‖y - (0 : Amb d)‖ / (2 * R)) := funext fun y => by simp
    rw [heq]; exact radial_cutoff_contDiff (0 : Amb d) (2 * R)
  have hcd : ContDiff ℝ ∞ (tanIdCut (d := d) R) := hchi_cd.smul (Part4bGeomOps.tanId_contDiff R)
  refine ⟨hcd.of_le (by simp), fun j hj y => ?_⟩
  by_cases hy : 4 * R < ‖y‖
  · have hopen : IsOpen {z : Amb d | 4 * R < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hev : tanIdCut (d := d) R =ᶠ[𝓝 y] fun _ => (0 : Amb d →L[ℝ] Amb d) :=
      Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz => by
        dsimp only [tanIdCut]
        rw [stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith [show 4 * R < ‖z‖ from hz])]
        exact zero_smul ℝ (Part4bGeomOps.tanId (d := d) R z)
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    cases j with
    | zero => simp; positivity
    | succ j' => rw [iteratedFDeriv_const_zero_of_pos (Nat.succ_pos _), norm_zero]; positivity
  · push Not at hy
    have hchi_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun z : Amb d => stressChi (‖z‖ / (2 * R))) y‖ ≤
        C_rad * R ^ (-(i : ℝ)) := fun i hi => by
      have h1 := hrad 0 (2 * R) (by positivity) i hi y
      have heq : (fun z : Amb d => stressChi (‖z - (0 : Amb d)‖ / (2 * R))) =
          fun z => stressChi (‖z‖ / (2 * R)) := funext fun z => by simp
      rw [heq] at h1
      have hpow : (2 * R) ^ (-(i : ℝ)) ≤ R ^ (-(i : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hR (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg i))
      exact h1.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
    have htid_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (Part4bGeomOps.tanId (d := d) R) y‖ ≤ C_tid * R ^ (-(i : ℝ)) :=
      fun i hi => htid hR hy i hi
    have hsm := norm_iteratedFDeriv_smul_le
      (hchi_cd.of_le (WithTop.coe_le_coe.mpr (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤)))
      ((Part4bGeomOps.tanId_contDiff R).of_le (WithTop.coe_le_coe.mpr (le_top : ((k : ℕ) : ℕ∞) ≤ ⊤)))
      y (n := j) (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hj))
    have hsum_le : ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z : Amb d => stressChi (‖z‖ / (2 * R))) y‖ *
          ‖iteratedFDeriv ℝ (j - i) (Part4bGeomOps.tanId (d := d) R) y‖ ≤
        ((2 ^ k : ℝ) * C_rad * C_tid) * R ^ (-(j : ℝ)) := by
      have hterm : ∀ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z : Amb d => stressChi (‖z‖ / (2 * R))) y‖ *
            ‖iteratedFDeriv ℝ (j - i) (Part4bGeomOps.tanId (d := d) R) y‖ ≤
          (j.choose i : ℝ) * (C_rad * C_tid * R ^ (-(j : ℝ))) := fun i hi => by
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : R ^ (-(i : ℝ)) * R ^ (-((j - i : ℕ) : ℝ)) = R ^ (-(j : ℝ)) := by
          rw [← Real.rpow_add hR]; congr 1
          have hsub : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hij
          linarith
        calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z : Amb d => stressChi (‖z‖ / (2 * R))) y‖ *
                ‖iteratedFDeriv ℝ (j - i) (Part4bGeomOps.tanId (d := d) R) y‖
            ≤ (j.choose i : ℝ) * (C_rad * R ^ (-(i : ℝ))) * (C_tid * R ^ (-((j - i : ℕ) : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hchi_bd i (by omega)) (Nat.cast_nonneg _))
                (htid_bd (j - i) (by omega)) (norm_nonneg _) (by positivity)
          _ = (j.choose i : ℝ) * (C_rad * C_tid * (R ^ (-(i : ℝ)) * R ^ (-((j - i : ℕ) : ℝ)))) := by ring
          _ = (j.choose i : ℝ) * (C_rad * C_tid * R ^ (-(j : ℝ))) := by rw [hpow]
      have h2j : (2 ^ j : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hj
      calc ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z : Amb d => stressChi (‖z‖ / (2 * R))) y‖ *
                ‖iteratedFDeriv ℝ (j - i) (Part4bGeomOps.tanId (d := d) R) y‖
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C_rad * C_tid * R ^ (-(j : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (C_rad * C_tid * R ^ (-(j : ℝ))) :=
            (Finset.sum_mul _ _ _).symm
        _ = (2 ^ j : ℝ) * (C_rad * C_tid * R ^ (-(j : ℝ))) := by
            rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl
        _ ≤ (2 ^ k : ℝ) * (C_rad * C_tid * R ^ (-(j : ℝ))) := mul_le_mul_of_nonneg_right h2j (by positivity)
        _ = ((2 ^ k : ℝ) * C_rad * C_tid) * R ^ (-(j : ℝ)) := by ring
    exact hsm.trans (hsum_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Uniform bound on `|stressConst d N x s|` depending only on `d, s, p, m_ord, c_sep, C_sc`. -/
theorem stressConst_abs_le {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_cstar : ℝ, 0 < C_cstar ∧
      ∀ {N : ℕ} {x : Fin N → S d}, SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x →
        |stressConst d N x s| ≤ C_cstar := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨C_sh_dom, hC_sh_dom, hsh_dom⟩ := ptsDoubleOn_short_dominated_bound hd hs_pos hsd hc_sep
  obtain ⟨C_cut, hC_cut, hcut⟩ := stressOp_cutoff_diff_bound hd hs_gt hsd hp_lo m_ord hc_sep hC_sc 1 le_rfl
  obtain ⟨C_tc, hC_tc, htc⟩ := tanIdCut_bounds (d := d) (2 * m_ord)
  set C_cstar : ℝ := (C_sh_dom * C_tc * 3 + C_cut * C_tc * (3 : ℝ) ^ d) / (d : ℝ) + 1
  refine ⟨C_cstar, by positivity, fun {N x} hcfg => ?_⟩
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hR_ge1 : 1 ≤ R := scaleR_ge_one hcfg.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by have := hcfg.hN; omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨htc_cd, htc_bd⟩ := htc hR_pos
  have htc_norm : ∀ y : Amb d, ‖tanIdCut R y‖ ≤ C_tc := fun y => by
    have := htc_bd 0 (Nat.zero_le _) y; simpa [norm_iteratedFDeriv_zero] using this
  have hceq : stressOp d N x s R (Part4bGeomOps.tanId R) = stressOp d N x s R (tanIdCut R) :=
    stressOp_congr_on_sphere fun y => by
      have hyn : ‖R • (y : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y.2, mul_one]
      exact (tanIdCut_eq_on_sphere hR_pos hyn).symm
  have hS1_bd : |stressOp d N x s 1 (tanIdCut R)| ≤ C_sh_dom * C_tc * (3 * (N : ℝ)) := by
    rw [stressOp_eq_ptsDoubleOn]
    have hdom : ∀ y₁ y₂ : S d, R • (y₁ : Amb d) ∈ Set.univ → R • (y₂ : Amb d) ∈ Set.univ → y₁ ≠ y₂ →
        |stressKernel s 1 (tanIdCut R) (R • (y₁ : Amb d)) (R • (y₂ : Amb d))| ≤
          C_tc * shortRieszK s (R • (y₁ : Amb d) - R • (y₂ : Amb d)) := fun y₁ y₂ _ _ hne => by
      have hab : R • (y₁ : Amb d) ≠ R • (y₂ : Amb d) := fun h => hne (Subtype.ext (smul_right_injective (Amb d) hR_pos.ne' h))
      have hpos : 0 < ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      have hinn : |⟪tanIdCut R (R • (y₁ : Amb d)) (R • (y₁ : Amb d) - R • (y₂ : Amb d)),
          R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫_ℝ| ≤ C_tc * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2 := by
        calc _ ≤ ‖tanIdCut R (R • (y₁ : Amb d)) (R • (y₁ : Amb d) - R • (y₂ : Amb d))‖ * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (C_tc * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖) * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ :=
              mul_le_mul_of_nonneg_right (((tanIdCut R _).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (htc_norm _) (norm_nonneg _))) (norm_nonneg _)
          _ = C_tc * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2 := by ring
      have hpow : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s - 2) * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2 =
          ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
      dsimp only [stressKernel, shortRieszK]; rw [div_one, abs_mul, abs_mul, abs_of_nonneg (stressChi_nonneg _),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc stressChi ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s - 2) *
              |⟪tanIdCut R (R • (y₁ : Amb d)) (R • (y₁ : Amb d) - R • (y₂ : Amb d)), R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫_ℝ|
          ≤ stressChi ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s - 2) *
              (C_tc * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hinn (mul_nonneg (stressChi_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
        _ = C_tc * (stressChi ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ *
              (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s - 2) * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2)) := by ring
        _ = C_tc * (stressChi ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s)) := by rw [hpow]
    have hbd := hsh_dom hcfg.hN MeasurableSet.univ MeasurableSet.univ (M₁ := (N : ℝ)) (M₂ := (N : ℝ)) (V₁ := (N : ℝ))
      (M_sh := C_tc) (Nat.cast_nonneg N) (Nat.cast_nonneg N) (Nat.cast_nonneg N) (by linarith) hdom
      (fun i j hij _ _ => sep_rescaled hcfg hij) (fun i j hij _ _ => sep_rescaled hcfg hij)
      (fun i j hne _ _ => sep_rescaled hcfg (fun h => hne (congrArg x h)))
      (by simp) (by simp)
      (by simp [Measure.real, measure_univ])
    linarith only [hbd]
  let x₀ : Amb d := R • Part4aEqualAreaAndDiv.z0 d
  have hx₀ : ‖x₀‖ = R := by
    dsimp only [x₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
      Part4aEqualAreaAndDiv.z0_norm d, mul_one]
  have hcg_le1 : Part4bGeomOps.c_geom d ≤ 1 := by
    unfold Part4bGeomOps.c_geom; linarith [Part4bGeomOps.c_ea'_le_eighth d hd]
  have hdiff_bd := hcut hcfg hx₀ le_rfl hR_ge1 (by linarith) hR_ge1 (by linarith)
    (by linarith : 1 ≤ 3 * R) le_rfl (by linarith : 1 ≤ 3 * R) (by linarith)
    (Or.inr (by nlinarith [hcg_le1, hR_pos]))
    htc_cd (fun y hy => by
      exfalso
      have hle2 : ‖R • (y : Amb d) - x₀‖ ≤ 2 * R := by
        calc ‖R • (y : Amb d) - x₀‖ ≤ ‖R • (y : Amb d)‖ + ‖x₀‖ := norm_sub_le _ _
          _ = R + R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y.2, mul_one, hx₀]
          _ = 2 * R := by ring
      linarith) htc_bd
  dsimp only at hdiff_bd
  rw [Real.one_rpow, mul_one, mul_pow, scaleR_pow_d (by omega) hcfg.hN] at hdiff_bd
  have hSR_bd : |stressOp d N x s R (tanIdCut R)| ≤ (C_sh_dom * C_tc * 3 + C_cut * C_tc * (3 : ℝ) ^ d) * (N : ℝ) := by
    have htr : stressOp d N x s R (tanIdCut R) =
        stressOp d N x s 1 (tanIdCut R) + (stressOp d N x s R (tanIdCut R) - stressOp d N x s 1 (tanIdCut R)) := by ring
    rw [htr]
    calc |stressOp d N x s 1 (tanIdCut R) + (stressOp d N x s R (tanIdCut R) - stressOp d N x s 1 (tanIdCut R))|
        ≤ |stressOp d N x s 1 (tanIdCut R)| + |stressOp d N x s R (tanIdCut R) - stressOp d N x s 1 (tanIdCut R)| := abs_add_le _ _
      _ ≤ C_sh_dom * C_tc * (3 * (N : ℝ)) + C_cut * C_tc * ((3 : ℝ) ^ d * (N : ℝ)) := add_le_add hS1_bd hdiff_bd
      _ = (C_sh_dom * C_tc * 3 + C_cut * C_tc * (3 : ℝ) ^ d) * (N : ℝ) := by ring
  unfold stressConst; dsimp only; rw [hceq, abs_div, abs_of_pos (mul_pos hd_pos hN_pos), div_eq_inv_mul]
  calc ((d : ℝ) * (N : ℝ))⁻¹ * |stressOp d N x s R (tanIdCut R)|
      ≤ ((d : ℝ) * (N : ℝ))⁻¹ * ((C_sh_dom * C_tc * 3 + C_cut * C_tc * (3 : ℝ) ^ d) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hSR_bd (by positivity)
    _ = (C_sh_dom * C_tc * 3 + C_cut * C_tc * (3 : ℝ) ^ d) / (d : ℝ) := by field_simp [hd_pos.ne', hN_pos.ne']
    _ ≤ C_cstar := by dsimp only [C_cstar]; linarith

/-- Cutoff difference for `tanId R` from scale `W` to `R`: `|S_R(I^T) - S_W(I^T)| ≤ C * N * W ^ (-a_exp)`. -/
theorem stressOp_tanId_diff_bound {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_td : ℝ, 0 < C_td ∧
      ∀ {N : ℕ} {x : Fin N → S d}, SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x →
        ∀ {W : ℝ}, 1 ≤ W → W ≤ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) →
          let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
          let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
          |stressOp d N x s R (Part4bGeomOps.tanId R) - stressOp d N x s W (Part4bGeomOps.tanId R)| ≤
            C_td * (N : ℝ) * W ^ (-a_exp) := by
  obtain ⟨C_cut, hC_cut, hcut⟩ := stressOp_cutoff_diff_bound hd hs_gt hsd hp_lo m_ord hc_sep hC_sc 1 le_rfl
  obtain ⟨C_tc, hC_tc, htc⟩ := tanIdCut_bounds (d := d) (2 * m_ord)
  refine ⟨C_cut * C_tc * (3 : ℝ) ^ d, by positivity, fun {N x} hcfg {W} hW1 hWR => ?_⟩
  intro R a_exp
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hR_ge1 : 1 ≤ R := scaleR_ge_one hcfg.hN
  obtain ⟨htc_cd, htc_bd⟩ := htc hR_pos
  have hceq : ∀ T' : ℝ, stressOp d N x s T' (Part4bGeomOps.tanId R) = stressOp d N x s T' (tanIdCut R) := fun T' =>
    stressOp_congr_on_sphere fun y => by
      have hyn : ‖R • (y : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y.2, mul_one]
      exact (tanIdCut_eq_on_sphere hR_pos hyn).symm
  rw [hceq R, hceq W]
  let x₀ : Amb d := R • Part4aEqualAreaAndDiv.z0 d
  have hx₀ : ‖x₀‖ = R := by
    dsimp only [x₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, Part4aEqualAreaAndDiv.z0_norm d, mul_one]
  have hcg_le1 : Part4bGeomOps.c_geom d ≤ 1 := by
    unfold Part4bGeomOps.c_geom; linarith [Part4bGeomOps.c_ea'_le_eighth d hd]
  have hdiff := hcut hcfg hx₀ hW1 hWR (by linarith) hR_ge1 (by linarith)
    (by linarith : 1 ≤ 3 * R) le_rfl (by linarith) (by linarith)
    (Or.inr (by nlinarith [hcg_le1, hR_pos]))
    htc_cd (fun y hy => by
      exfalso
      have hle2 : ‖R • (y : Amb d) - x₀‖ ≤ 2 * R := by
        calc ‖R • (y : Amb d) - x₀‖ ≤ ‖R • (y : Amb d)‖ + ‖x₀‖ := norm_sub_le _ _
          _ = R + R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y.2, mul_one, hx₀]
          _ = 2 * R := by ring
      linarith) htc_bd
  dsimp only at hdiff
  rw [mul_pow, scaleR_pow_d (by omega) hcfg.hN] at hdiff
  exact hdiff.trans_eq (by ring)

/-! ## Section 2: Mixed-Derivative Bilinear Product Rule -/

private noncomputable def evalCMM {d k : ℕ} (v : Fin k → Amb d) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Amb d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun T => T v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ r : Fin k, ‖v r‖) (fun T => by rw [mul_comm]; exact T.le_opNorm v)

private lemma evalCMM_norm_le {d k : ℕ} (v : Fin k → Amb d) :
    ‖evalCMM v‖ ≤ ∏ r : Fin k, ‖v r‖ :=
  LinearMap.mkContinuous_norm_le _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) _

private noncomputable def basisCMM (d j : ℕ) (σ : Fin j → Fin (d + 1)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j => Amb d) ℝ :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin j) (1 : ℝ)).compContinuousLinearMap
    (fun k => EuclideanSpace.proj (σ k))

private lemma cmm_eq_basis_sum {d j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => Amb d) ℝ) :
    M = ∑ σ : Fin j → Fin (d + 1),
      M (fun k => EuclideanSpace.single (σ k) (1 : ℝ)) • basisCMM d j σ := by
  ext v
  have hv_sum : ∀ k : Fin j, v k = ∑ r : Fin (d + 1), (v k).ofLp r • EuclideanSpace.single r (1 : ℝ) := fun k => by
    ext i; simp [Pi.single_apply]
  conv_lhs => rw [show v = fun k => ∑ r ∈ Finset.univ, (v k).ofLp r • EuclideanSpace.single r (1 : ℝ) from funext hv_sum]
  rw [M.map_sum_finset, Fintype.piFinset_univ]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    basisCMM, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, mul_one]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [M.map_smul_univ]; simp [EuclideanSpace.proj, mul_comm]

/-- Leibniz decomposition of `iteratedFDeriv ℝ j (u * v) b m` into `2^j` products of lower derivatives. -/
private lemma exists_iteratedFDeriv_mul_leibniz (d j : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (p q : ι → ℕ)
      (π₁ : ∀ α, Fin (p α) → Fin j) (π₂ : ∀ α, Fin (q α) → Fin j),
      Fintype.card ι = 2 ^ j ∧
      (∀ α, p α + q α = j) ∧
      (∀ α (w : Fin j → ℝ),
        (∏ k : Fin (p α), w (π₁ α k)) * (∏ k : Fin (q α), w (π₂ α k)) = ∏ k : Fin j, w k) ∧
      (∀ {u v : Amb d → ℝ}, ContDiff ℝ ((j : ℕ) : ℕ∞) u → ContDiff ℝ ((j : ℕ) : ℕ∞) v →
        ∀ (b : Amb d) (m : Fin j → Amb d),
          iteratedFDeriv ℝ j (fun y => u y * v y) b m =
            ∑ α : ι, iteratedFDeriv ℝ (p α) u b (m ∘ π₁ α) *
                     iteratedFDeriv ℝ (q α) v b (m ∘ π₂ α)) := by
  induction j with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, fun _ => Fin.elim0, fun _ => Fin.elim0,
      by simp, fun _ => rfl, fun _ _ => by simp, fun _ _ b m => by simp [iteratedFDeriv_zero_apply]⟩
  | succ j ih =>
    obtain ⟨ι, hfin, p, q, π₁, π₂, hcard, hpq, hprod, hleib⟩ := ih
    let _ : Fintype ι := hfin
    let p' : ι ⊕ ι → ℕ := fun β => match β with | Sum.inl α => p α + 1 | Sum.inr α => p α
    let q' : ι ⊕ ι → ℕ := fun β => match β with | Sum.inl α => q α | Sum.inr α => q α + 1
    let π₁' : ∀ β : ι ⊕ ι, Fin (p' β) → Fin (j + 1) := fun β => match β with
      | Sum.inl α => Fin.cons 0 (Fin.succ ∘ π₁ α)
      | Sum.inr α => Fin.succ ∘ π₁ α
    let π₂' : ∀ β : ι ⊕ ι, Fin (q' β) → Fin (j + 1) := fun β => match β with
      | Sum.inl α => Fin.succ ∘ π₂ α
      | Sum.inr α => Fin.cons 0 (Fin.succ ∘ π₂ α)
    refine ⟨ι ⊕ ι, inferInstance, p', q', π₁', π₂',
      by rw [Fintype.card_sum, hcard, pow_succ]; ring,
      fun β => by rcases β with α | α <;> dsimp only [p', q'] <;> have := hpq α <;> omega,
      fun β w => by
        rcases β with α | α
        · dsimp only [p', q', π₁', π₂']
          rw [Fin.prod_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, Function.comp_apply]
          rw [mul_assoc, hprod α (fun k => w k.succ), ← Fin.prod_univ_succ]
        · dsimp only [p', q', π₁', π₂']
          rw [Fin.prod_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, Function.comp_apply]
          rw [mul_left_comm, hprod α (fun k => w k.succ), ← Fin.prod_univ_succ],
      fun {u v} hu hv b m => ?_⟩
    have heval_fd : ∀ {k : ℕ} {h : Amb d → ℝ} (_ : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) h)
        (w : Fin k → Amb d),
        ∃ L : Amb d →L[ℝ] ℝ,
          HasFDerivAt (fun y => iteratedFDeriv ℝ k h y w) L b ∧
          ∀ v₀ : Amb d, L v₀ = iteratedFDeriv ℝ (k + 1) h b (Fin.cons v₀ w) := by
      intro k h hh w
      have hcd_k : ContDiff ℝ ((1 : ℕ) : ℕ∞) (iteratedFDeriv ℝ k h) :=
        contDiffOn_univ.mp (Part4bGeomOps.contDiffOn_iteratedFDeriv_of_isOpen isOpen_univ k
          (by simpa [Nat.add_comm] using hh.contDiffOn))
      have hfd : HasFDerivAt (iteratedFDeriv ℝ k h) (fderiv ℝ (iteratedFDeriv ℝ k h) b) b :=
        (hcd_k.differentiable (by simp) b).hasFDerivAt
      refine ⟨(evalCMM w).comp (fderiv ℝ (iteratedFDeriv ℝ k h) b),
        (evalCMM w).hasFDerivAt.comp b hfd, fun v₀ => ?_⟩
      change (fderiv ℝ (iteratedFDeriv ℝ k h) b v₀) w = _
      rw [iteratedFDeriv_succ_apply_left]; simp
    obtain ⟨L_uv, hL_uv, hL_uv_eq⟩ := heval_fd (hu.mul hv) (Fin.tail m)
    have hterm_fd : ∀ α : ι, ∃ L : Amb d →L[ℝ] ℝ,
        HasFDerivAt (fun y => iteratedFDeriv ℝ (p α) u y (Fin.tail m ∘ π₁ α) *
          iteratedFDeriv ℝ (q α) v y (Fin.tail m ∘ π₂ α)) L b ∧
        L (m 0) = iteratedFDeriv ℝ (p α + 1) u b (m ∘ Fin.cons 0 (Fin.succ ∘ π₁ α)) *
            iteratedFDeriv ℝ (q α) v b (m ∘ (Fin.succ ∘ π₂ α)) +
          iteratedFDeriv ℝ (p α) u b (m ∘ (Fin.succ ∘ π₁ α)) *
            iteratedFDeriv ℝ (q α + 1) v b (m ∘ Fin.cons 0 (Fin.succ ∘ π₂ α)) := fun α => by
      have hp_le : p α + 1 ≤ j + 1 := by have := hpq α; omega
      have hq_le : q α + 1 ≤ j + 1 := by have := hpq α; omega
      obtain ⟨Lu, hLu, hLu_eq⟩ := heval_fd (hu.of_le (by exact_mod_cast hp_le)) (Fin.tail m ∘ π₁ α)
      obtain ⟨Lv, hLv, hLv_eq⟩ := heval_fd (hv.of_le (by exact_mod_cast hq_le)) (Fin.tail m ∘ π₂ α)
      refine ⟨_, hLu.mul hLv, ?_⟩
      simp only [add_apply, smul_apply, smul_eq_mul, hLu_eq, hLv_eq]
      have hc1 : Fin.cons (m 0) (Fin.tail m ∘ π₁ α) = m ∘ Fin.cons 0 (Fin.succ ∘ π₁ α) := by
        ext k; refine Fin.cases ?_ ?_ k <;> simp [Fin.tail]
      have hc2 : Fin.cons (m 0) (Fin.tail m ∘ π₂ α) = m ∘ Fin.cons 0 (Fin.succ ∘ π₂ α) := by
        ext k; refine Fin.cases ?_ ?_ k <;> simp [Fin.tail]
      have ht1 : Fin.tail m ∘ π₁ α = m ∘ (Fin.succ ∘ π₁ α) := rfl
      have ht2 : Fin.tail m ∘ π₂ α = m ∘ (Fin.succ ∘ π₂ α) := rfl
      rw [hc1, hc2, ht1, ht2]; ring
    choose L_t hL_t hL_t_eq using hterm_fd
    have hsum_fd : HasFDerivAt (fun y => ∑ α : ι,
        iteratedFDeriv ℝ (p α) u y (Fin.tail m ∘ π₁ α) *
        iteratedFDeriv ℝ (q α) v y (Fin.tail m ∘ π₂ α)) (∑ α : ι, L_t α) b :=
      HasFDerivAt.fun_sum fun α _ => hL_t α
    have hfn_eq : (fun y => iteratedFDeriv ℝ j (fun z => u z * v z) y (Fin.tail m)) =
        fun y => ∑ α : ι, iteratedFDeriv ℝ (p α) u y (Fin.tail m ∘ π₁ α) *
          iteratedFDeriv ℝ (q α) v y (Fin.tail m ∘ π₂ α) :=
      funext fun y => hleib (hu.of_le (by exact_mod_cast Nat.le_succ j))
        (hv.of_le (by exact_mod_cast Nat.le_succ j)) y (Fin.tail m)
    rw [hfn_eq] at hL_uv
    have hLeq : L_uv = ∑ α : ι, L_t α := hL_uv.unique hsum_fd
    have hlhs : iteratedFDeriv ℝ (j + 1) (fun y => u y * v y) b m = L_uv (m 0) := by
      rw [hL_uv_eq, Fin.cons_self_tail]
    rw [hlhs, hLeq, sum_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => hL_t_eq α

/-- Mixed-derivative product rule for scalar multiplication `f a b * g a b` on `Amb d × Amb d`. -/
lemma mixed_iteratedFDeriv_mul_rescaled {d : ℕ} (m : ℕ)
    {f g : Amb d → Amb d → ℝ} {t Mf Mg : ℝ} (ht : 0 < t) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf_b : ∀ a' : Amb d, ContDiff ℝ ((m : ℕ) : ℕ∞) (f a'))
    (hg_b : ∀ a' : Amb d, ContDiff ℝ ((m : ℕ) : ℕ∞) (g a'))
    (hf_a : ∀ b' : Amb d, ∀ j ≤ m, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (f a') b'))
    (hg_a : ∀ b' : Amb d, ∀ j ≤ m, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (g a') b'))
    {a b : Amb d}
    (hf_bd : ∀ i ≤ m, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (f a') b) a‖ ≤ Mf * t ^ (-(i : ℝ) - (j : ℝ)))
    (hg_bd : ∀ i ≤ m, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (g a') b) a‖ ≤ Mg * t ^ (-(i : ℝ) - (j : ℝ))) :
    (∀ a' : Amb d, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun b' => f a' b' * g a' b')) ∧
    (∀ b' : Amb d, ∀ j ≤ m, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (fun y => f a' y * g a' y) b')) ∧
    (∀ i ≤ m, ∀ j ≤ m, ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => f a' y * g a' y) b) a‖ ≤
      ((2 ^ m : ℝ) ^ 2 * Mf * Mg) * t ^ (-(i : ℝ) - (j : ℝ))) := by
  have hcd_b : ∀ a' : Amb d, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun b' => f a' b' * g a' b') := fun a' =>
    (hf_b a').mul (hg_b a')
  have hcd_a : ∀ b' : Amb d, ∀ j ≤ m,
      ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (fun y => f a' y * g a' y) b') := by
    intro b' j hj
    obtain ⟨ι, hfin, p, q, π₁, π₂, _, hpq, _, hleib⟩ := exists_iteratedFDeriv_mul_leibniz d j
    let _ : Fintype ι := hfin
    have hcoeff_cd : ∀ v : Fin j → Amb d,
        ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (fun y => f a' y * g a' y) b' v) := fun v => by
      have heq : (fun a' => iteratedFDeriv ℝ j (fun y => f a' y * g a' y) b' v) =
          fun a' => ∑ α : ι, (evalCMM (v ∘ π₁ α) (iteratedFDeriv ℝ (p α) (f a') b')) *
            (evalCMM (v ∘ π₂ α) (iteratedFDeriv ℝ (q α) (g a') b')) := funext fun a' =>
        hleib ((hf_b a').of_le (by exact_mod_cast hj)) ((hg_b a').of_le (by exact_mod_cast hj)) b' v
      rw [heq]
      refine ContDiff.sum fun α _ => ?_
      have hp_le : p α ≤ m := by have := hpq α; omega
      have hq_le : q α ≤ m := by have := hpq α; omega
      exact ((evalCMM (v ∘ π₁ α)).contDiff.comp (hf_a b' (p α) hp_le)).mul
        ((evalCMM (v ∘ π₂ α)).contDiff.comp (hg_a b' (q α) hq_le))
    have hbasis : (fun a' => iteratedFDeriv ℝ j (fun y => f a' y * g a' y) b') =
        fun a' => ∑ σ : Fin j → Fin (d + 1),
          (iteratedFDeriv ℝ j (fun y => f a' y * g a' y) b' (fun k => EuclideanSpace.single (σ k) (1 : ℝ))) •
            basisCMM d j σ := funext fun a' => cmm_eq_basis_sum _
    rw [hbasis]
    exact ContDiff.sum fun σ _ => (hcoeff_cd _).smul contDiff_const
  refine ⟨hcd_b, hcd_a, fun i hi j hj => ?_⟩
  obtain ⟨ι, hfin, p, q, π₁, π₂, hcard, hpq, hprod, hleib⟩ := exists_iteratedFDeriv_mul_leibniz d j
  let _ : Fintype ι := hfin
  have hm1 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg u)) fun v => by
      rw [one_mul]; simp [Real.norm_eq_abs]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u => ?_
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have heval_eq : (iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => f a' y * g a' y) b) a u) v =
      iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => f a' y * g a' y) b v) a u := by
    have hcomp := (evalCMM v).iteratedFDeriv_comp_left ((hcd_a b j hj).contDiffAt (x := a)) (i := i)
      (by exact_mod_cast hi)
    have h1 := congrArg (fun M => M u) hcomp
    exact h1.symm
  rw [heval_eq]
  have hfn_sum : (fun a' => iteratedFDeriv ℝ j (fun y => f a' y * g a' y) b v) =
      fun a' => ∑ α : ι, (evalCMM (v ∘ π₁ α) (iteratedFDeriv ℝ (p α) (f a') b)) *
        (evalCMM (v ∘ π₂ α) (iteratedFDeriv ℝ (q α) (g a') b)) := funext fun a' =>
    hleib ((hf_b a').of_le (by exact_mod_cast hj)) ((hg_b a').of_le (by exact_mod_cast hj)) b v
  have hF_cd : ∀ α : ι, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => evalCMM (v ∘ π₁ α) (iteratedFDeriv ℝ (p α) (f a') b)) :=
    fun α => (evalCMM (v ∘ π₁ α)).contDiff.comp (hf_a b (p α) (by have := hpq α; omega))
  have hG_cd : ∀ α : ι, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => evalCMM (v ∘ π₂ α) (iteratedFDeriv ℝ (q α) (g a') b)) :=
    fun α => (evalCMM (v ∘ π₂ α)).contDiff.comp (hg_a b (q α) (by have := hpq α; omega))
  have hsum_iter : iteratedFDeriv ℝ i (fun a' => ∑ α : ι,
      evalCMM (v ∘ π₁ α) (iteratedFDeriv ℝ (p α) (f a') b) *
      evalCMM (v ∘ π₂ α) (iteratedFDeriv ℝ (q α) (g a') b)) a =
      ∑ α : ι, iteratedFDeriv ℝ i (fun a' =>
        evalCMM (v ∘ π₁ α) (iteratedFDeriv ℝ (p α) (f a') b) *
        evalCMM (v ∘ π₂ α) (iteratedFDeriv ℝ (q α) (g a') b)) a := by
    have haux : ∀ (s : Finset ι),
        iteratedFDeriv ℝ i (fun a' => ∑ α ∈ s,
          evalCMM (v ∘ π₁ α) (iteratedFDeriv ℝ (p α) (f a') b) *
          evalCMM (v ∘ π₂ α) (iteratedFDeriv ℝ (q α) (g a') b)) a =
        ∑ α ∈ s, iteratedFDeriv ℝ i (fun a' =>
          evalCMM (v ∘ π₁ α) (iteratedFDeriv ℝ (p α) (f a') b) *
          evalCMM (v ∘ π₂ α) (iteratedFDeriv ℝ (q α) (g a') b)) a := fun s => by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        cases i with
        | zero => ext x; simp
        | succ i' => exact iteratedFDeriv_const_zero_of_pos (Nat.succ_pos i') (0 : ℝ) a
      | @insert α s hα ihs =>
        simp only [Finset.sum_insert hα]
        have h1 : ContDiffAt ℝ ((i : ℕ) : ℕ∞) (fun a' =>
            evalCMM (v ∘ π₁ α) (iteratedFDeriv ℝ (p α) (f a') b) *
            evalCMM (v ∘ π₂ α) (iteratedFDeriv ℝ (q α) (g a') b)) a :=
          (((hF_cd α).mul (hG_cd α)).of_le (by exact_mod_cast hi)).contDiffAt
        have h2 : ContDiffAt ℝ ((i : ℕ) : ℕ∞) (fun a' => ∑ β ∈ s,
            evalCMM (v ∘ π₁ β) (iteratedFDeriv ℝ (p β) (f a') b) *
            evalCMM (v ∘ π₂ β) (iteratedFDeriv ℝ (q β) (g a') b)) a :=
          ((ContDiff.sum fun β _ => (hF_cd β).mul (hG_cd β)).of_le (by exact_mod_cast hi)).contDiffAt
        rw [show (fun a' => evalCMM (v ∘ π₁ α) (iteratedFDeriv ℝ (p α) (f a') b) *
            evalCMM (v ∘ π₂ α) (iteratedFDeriv ℝ (q α) (g a') b) +
            ∑ β ∈ s, evalCMM (v ∘ π₁ β) (iteratedFDeriv ℝ (p β) (f a') b) *
            evalCMM (v ∘ π₂ β) (iteratedFDeriv ℝ (q β) (g a') b)) =
          (fun a' => evalCMM (v ∘ π₁ α) (iteratedFDeriv ℝ (p α) (f a') b) *
            evalCMM (v ∘ π₂ α) (iteratedFDeriv ℝ (q α) (g a') b)) +
          (fun a' => ∑ β ∈ s, evalCMM (v ∘ π₁ β) (iteratedFDeriv ℝ (p β) (f a') b) *
            evalCMM (v ∘ π₂ β) (iteratedFDeriv ℝ (q β) (g a') b)) from rfl,
          iteratedFDeriv_add_apply h1 h2, ihs]
    exact haux Finset.univ
  have hterm_bd : ∀ α : ι,
      ‖iteratedFDeriv ℝ i (fun a' =>
        evalCMM (v ∘ π₁ α) (iteratedFDeriv ℝ (p α) (f a') b) *
        evalCMM (v ∘ π₂ α) (iteratedFDeriv ℝ (q α) (g a') b)) a‖ ≤
      ((2 ^ m : ℝ) * Mf * Mg * t ^ (-(i : ℝ) - (j : ℝ))) * ∏ k : Fin j, ‖v k‖ := fun α => by
    have hp_le : p α ≤ m := by have := hpq α; omega
    have hq_le : q α ≤ m := by have := hpq α; omega
    let P₁ : ℝ := ∏ k : Fin (p α), ‖v (π₁ α k)‖
    let P₂ : ℝ := ∏ k : Fin (q α), ‖v (π₂ α k)‖
    have hP1 : 0 ≤ P₁ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hP2 : 0 ≤ P₂ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hF_bd : ∀ r ≤ m, ‖iteratedFDeriv ℝ r (fun a' => evalCMM (v ∘ π₁ α) (iteratedFDeriv ℝ (p α) (f a') b)) a‖ ≤
        (P₁ * Mf * t ^ (-(p α : ℝ))) * t ^ (-(r : ℝ)) := fun r hr => by
      have hclm := (evalCMM (v ∘ π₁ α)).norm_iteratedFDeriv_comp_left
        ((hf_a b (p α) hp_le).contDiffAt (x := a)) (n := r) (by exact_mod_cast hr)
      have hpow : t ^ (-(r : ℝ) - (p α : ℝ)) = t ^ (-(p α : ℝ)) * t ^ (-(r : ℝ)) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      refine hclm.trans ?_
      calc ‖evalCMM (v ∘ π₁ α)‖ * ‖iteratedFDeriv ℝ r (fun a' => iteratedFDeriv ℝ (p α) (f a') b) a‖
          ≤ P₁ * (Mf * t ^ (-(r : ℝ) - (p α : ℝ))) :=
            mul_le_mul (evalCMM_norm_le _) (hf_bd r hr (p α) hp_le) (norm_nonneg _) hP1
        _ = (P₁ * Mf * t ^ (-(p α : ℝ))) * t ^ (-(r : ℝ)) := by rw [hpow]; ring
    have hG_bd : ∀ r ≤ m, ‖iteratedFDeriv ℝ r (fun a' => evalCMM (v ∘ π₂ α) (iteratedFDeriv ℝ (q α) (g a') b)) a‖ ≤
        (P₂ * Mg * t ^ (-(q α : ℝ))) * t ^ (-(r : ℝ)) := fun r hr => by
      have hclm := (evalCMM (v ∘ π₂ α)).norm_iteratedFDeriv_comp_left
        ((hg_a b (q α) hq_le).contDiffAt (x := a)) (n := r) (by exact_mod_cast hr)
      have hpow : t ^ (-(r : ℝ) - (q α : ℝ)) = t ^ (-(q α : ℝ)) * t ^ (-(r : ℝ)) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      refine hclm.trans ?_
      calc ‖evalCMM (v ∘ π₂ α)‖ * ‖iteratedFDeriv ℝ r (fun a' => iteratedFDeriv ℝ (q α) (g a') b) a‖
          ≤ P₂ * (Mg * t ^ (-(r : ℝ) - (q α : ℝ))) :=
            mul_le_mul (evalCMM_norm_le _) (hg_bd r hr (q α) hq_le) (norm_nonneg _) hP2
        _ = (P₂ * Mg * t ^ (-(q α : ℝ))) * t ^ (-(r : ℝ)) := by rw [hpow]; ring
    have hbil := Part4bGeomOps.norm_iteratedFDerivWithin_bilin_rescaled (ContinuousLinearMap.mul ℝ ℝ)
      isOpen_univ (Set.mem_univ a) ht (by positivity) (by positivity)
      (hF_cd α).contDiffOn (hG_cd α).contDiffOn hF_bd hG_bd hi
    have hpow_pq : t ^ (-(p α : ℝ)) * t ^ (-(q α : ℝ)) * t ^ (-(i : ℝ)) = t ^ (-(i : ℝ) - (j : ℝ)) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1
      have : ((p α : ℝ) + (q α : ℝ)) = (j : ℝ) := by exact_mod_cast hpq α
      linarith
    have hP12 : P₁ * P₂ = ∏ k : Fin j, ‖v k‖ := hprod α (fun k => ‖v k‖)
    refine hbil.trans ?_
    calc ‖ContinuousLinearMap.mul ℝ ℝ‖ * (2 ^ m : ℝ) * (P₁ * Mf * t ^ (-(p α : ℝ))) *
            (P₂ * Mg * t ^ (-(q α : ℝ))) * t ^ (-(i : ℝ))
        = ‖ContinuousLinearMap.mul ℝ ℝ‖ * ((2 ^ m : ℝ) * Mf * Mg *
            (t ^ (-(p α : ℝ)) * t ^ (-(q α : ℝ)) * t ^ (-(i : ℝ))) * (P₁ * P₂)) := by ring
      _ = ‖ContinuousLinearMap.mul ℝ ℝ‖ * (((2 ^ m : ℝ) * Mf * Mg * t ^ (-(i : ℝ) - (j : ℝ))) * ∏ k : Fin j, ‖v k‖) := by
          rw [hpow_pq, hP12]
      _ ≤ 1 * (((2 ^ m : ℝ) * Mf * Mg * t ^ (-(i : ℝ) - (j : ℝ))) * ∏ k : Fin j, ‖v k‖) :=
          mul_le_mul_of_nonneg_right hm1 (by positivity)
      _ = ((2 ^ m : ℝ) * Mf * Mg * t ^ (-(i : ℝ) - (j : ℝ))) * ∏ k : Fin j, ‖v k‖ := one_mul _
  have hnorm_sum : ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => f a' y * g a' y) b v) a‖ ≤
      ((2 ^ m : ℝ) ^ 2 * Mf * Mg * t ^ (-(i : ℝ) - (j : ℝ))) * ∏ k : Fin j, ‖v k‖ := by
    rw [hfn_sum, hsum_iter]
    have h2j : (2 ^ j : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hj
    calc ‖∑ α : ι, iteratedFDeriv ℝ i (fun a' =>
            evalCMM (v ∘ π₁ α) (iteratedFDeriv ℝ (p α) (f a') b) *
            evalCMM (v ∘ π₂ α) (iteratedFDeriv ℝ (q α) (g a') b)) a‖
        ≤ ∑ α : ι, ‖iteratedFDeriv ℝ i (fun a' =>
            evalCMM (v ∘ π₁ α) (iteratedFDeriv ℝ (p α) (f a') b) *
            evalCMM (v ∘ π₂ α) (iteratedFDeriv ℝ (q α) (g a') b)) a‖ := norm_sum_le _ _
      _ ≤ ∑ _α : ι, ((2 ^ m : ℝ) * Mf * Mg * t ^ (-(i : ℝ) - (j : ℝ))) * ∏ k : Fin j, ‖v k‖ :=
          Finset.sum_le_sum fun α _ => hterm_bd α
      _ = (Fintype.card ι : ℝ) * (((2 ^ m : ℝ) * Mf * Mg * t ^ (-(i : ℝ) - (j : ℝ))) * ∏ k : Fin j, ‖v k‖) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (2 ^ j : ℝ) * (((2 ^ m : ℝ) * Mf * Mg * t ^ (-(i : ℝ) - (j : ℝ))) * ∏ k : Fin j, ‖v k‖) := by
          rw [hcard]; push_cast; rfl
      _ ≤ (2 ^ m : ℝ) * (((2 ^ m : ℝ) * Mf * Mg * t ^ (-(i : ℝ) - (j : ℝ))) * ∏ k : Fin j, ‖v k‖) :=
          mul_le_mul_of_nonneg_right h2j (by positivity)
      _ = ((2 ^ m : ℝ) ^ 2 * Mf * Mg * t ^ (-(i : ℝ) - (j : ℝ))) * ∏ k : Fin j, ‖v k‖ := by ring
  calc ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => f a' y * g a' y) b v) a u‖
      ≤ ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => f a' y * g a' y) b v) a‖ * ∏ r : Fin i, ‖u r‖ :=
        ContinuousMultilinearMap.le_opNorm _ u
    _ ≤ (((2 ^ m : ℝ) ^ 2 * Mf * Mg * t ^ (-(i : ℝ) - (j : ℝ))) * ∏ k : Fin j, ‖v k‖) * ∏ r : Fin i, ‖u r‖ :=
        mul_le_mul_of_nonneg_right hnorm_sum (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = ((2 ^ m : ℝ) ^ 2 * Mf * Mg) * t ^ (-(i : ℝ) - (j : ℝ)) * (∏ r : Fin i, ‖u r‖) * ∏ k : Fin j, ‖v k‖ := by ring

/-- Helper: multiplying a mixed-smooth kernel `H` by `φ(a) * ψ(b)` and bounding `ptsDoubleOn` via `ptsDoubleOn_smooth_pair_bound`. -/
lemma ptsDoubleOn_mixed_pair_bound {d N n₁ n₂ m : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {p C₁ C₂ : ℝ} {E₁ E₂ : Set (Amb d)}
    (hE₁ : HasClippedCount d N n₁ pts₁ p m C₁ E₁)
    (hE₂ : HasClippedCount d N n₂ pts₂ p m C₂ E₂)
    {x₁ x₂ : Amb d} {t_a t M_φ M_ψ M_H : ℝ}
    (hx₁ : ‖x₁‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hx₂ : ‖x₂‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (ht1 : 1 ≤ t) (ht3 : t ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hta_nn : 0 ≤ t_a) (hta_le : t_a ≤ t)
    (hMφ : 0 ≤ M_φ) (hMψ : 0 ≤ M_ψ) (hMH : 0 ≤ M_H)
    {φ ψ : Amb d → ℝ} {H : Amb d → Amb d → ℝ}
    (hφ_cd : ContDiff ℝ ((m : ℕ) : ℕ∞) φ) (hψ_cd : ContDiff ℝ ((m : ℕ) : ℕ∞) ψ)
    (hφ_supp : ∀ a : Amb d, t_a < ‖a - x₁‖ → φ a = 0)
    (hψ_supp : ∀ b : Amb d, t < ‖b - x₂‖ → ψ b = 0)
    (hφ_bd : ∀ i ≤ m, ∀ a : Amb d, ‖iteratedFDeriv ℝ i φ a‖ ≤ M_φ * t ^ (-(i : ℝ)))
    (hψ_bd : ∀ j ≤ m, ∀ b : Amb d, ‖iteratedFDeriv ℝ j ψ b‖ ≤ M_ψ * t ^ (-(j : ℝ)))
    (hH_cont : Continuous (Function.uncurry H))
    (hH_diag : ∀ a : Amb d, H a a = 0)
    (hH_b : ∀ a' : Amb d, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun b' => H a' b'))
    (hH_a : ∀ b' : Amb d, ∀ j ≤ m, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (fun y => H a' y) b'))
    (hH_bd : ∀ i ≤ m, ∀ j ≤ m, ∀ a b : Amb d, ‖a - x₁‖ ≤ t_a → ‖b - x₂‖ ≤ t →
      ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => H a' y) b) a‖ ≤
        M_H * t ^ (-(i : ℝ) - (j : ℝ))) :
    |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => φ a * ψ b * H a b)| ≤
      (2 ^ m : ℝ) ^ 2 * C₁ * C₂ * M_φ * M_ψ * M_H * t ^ (2 * ((d : ℝ) - p)) := by
  have ht_pos : 0 < t := by linarith
  let K : Amb d → Amb d → ℝ := fun a b => φ a * ψ b * H a b
  have hK_cont : Continuous (Function.uncurry K) :=
    ((hφ_cd.continuous.comp continuous_fst).mul (hψ_cd.continuous.comp continuous_snd)).mul hH_cont
  have hP_b : ∀ a' : Amb d, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun b' => φ a' * ψ b') := fun a' =>
    contDiff_const.mul hψ_cd
  have hP_a : ∀ b' : Amb d, ∀ j ≤ m,
      ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (fun y => φ a' * ψ y) b') := fun b' j hj => by
    have heq : (fun a' => iteratedFDeriv ℝ j (fun y => φ a' * ψ y) b') =
        fun a' => φ a' • iteratedFDeriv ℝ j ψ b' := funext fun a' =>
      iteratedFDeriv_const_smul_apply' (a := φ a') ((hψ_cd.of_le (by exact_mod_cast hj)).contDiffAt)
    rw [heq]; exact hφ_cd.smul contDiff_const
  have hP_bd : ∀ a b : Amb d, ∀ i ≤ m, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => φ a' * ψ y) b) a‖ ≤
        (M_φ * M_ψ) * t ^ (-(i : ℝ) - (j : ℝ)) := fun a b i hi j hj => by
    have heq : (fun a' => iteratedFDeriv ℝ j (fun y => φ a' * ψ y) b) =
        fun a' => φ a' • iteratedFDeriv ℝ j ψ b := funext fun a' =>
      iteratedFDeriv_const_smul_apply' (a := φ a') ((hψ_cd.of_le (by exact_mod_cast hj)).contDiffAt)
    rw [heq]
    let L_sm : ℝ →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j => Amb d) ℝ :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (iteratedFDeriv ℝ j ψ b)
    have hL_n : ‖L_sm‖ ≤ ‖iteratedFDeriv ℝ j ψ b‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c => by
        simp [L_sm, norm_smul, mul_comm]
    have hcomp := L_sm.iteratedFDeriv_comp_left (hφ_cd.contDiffAt (x := a)) (i := i) (by exact_mod_cast hi)
    change ‖iteratedFDeriv ℝ i (⇑L_sm ∘ φ) a‖ ≤ _
    rw [hcomp]
    have hpow : t ^ (-(i : ℝ)) * t ^ (-(j : ℝ)) = t ^ (-(i : ℝ) - (j : ℝ)) := by
      rw [← Real.rpow_add ht_pos, sub_eq_add_neg]
    calc ‖L_sm.compContinuousMultilinearMap (iteratedFDeriv ℝ i φ a)‖
        ≤ ‖L_sm‖ * ‖iteratedFDeriv ℝ i φ a‖ := L_sm.norm_compContinuousMultilinearMap_le _
      _ ≤ (M_ψ * t ^ (-(j : ℝ))) * (M_φ * t ^ (-(i : ℝ))) :=
          mul_le_mul (hL_n.trans (hψ_bd j hj b)) (hφ_bd i hi a) (norm_nonneg _) (by positivity)
      _ = (M_φ * M_ψ) * (t ^ (-(i : ℝ)) * t ^ (-(j : ℝ))) := by ring
      _ = (M_φ * M_ψ) * t ^ (-(i : ℝ) - (j : ℝ)) := by rw [hpow]
  have hK_b : ∀ a' : Amb d, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun b' => K a' b') := fun a' =>
    (hP_b a').mul (hH_b a')
  have hK_a : ∀ b' : Amb d, ∀ j ≤ m,
      ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (fun y => K a' y) b') := fun b' j hj =>
    (mixed_iteratedFDeriv_mul_rescaled m ht_pos (mul_nonneg hMφ hMψ) hMH hP_b hH_b hP_a hH_a
      (a := x₁) (b := x₂) (hP_bd x₁ x₂) (fun i hi q hq => hH_bd i hi q hq x₁ x₂ (by simp [hta_nn]) (by simp; linarith))).2.1 b' j hj
  have hK_bd : ∀ i ≤ m, ∀ j ≤ m, ∀ a b : Amb d,
      ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => K a' y) b) a‖ ≤
        ((2 ^ m : ℝ) ^ 2 * M_φ * M_ψ * M_H) * t ^ (-(i : ℝ) - (j : ℝ)) := fun i hi j hj a b => by
    by_cases hfar : t_a < ‖a - x₁‖ ∨ t < ‖b - x₂‖
    · rcases hfar with ha | hb
      · have hev : (fun a' => iteratedFDeriv ℝ j (fun y => K a' y) b) =ᶠ[𝓝 a] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).mem_nhds ha] with a' ha'
          have h0 : (fun y => K a' y) = fun _ => (0 : ℝ) := funext fun y => by
            dsimp only [K]; rw [hφ_supp a' ha', zero_mul, zero_mul]
          rw [h0]
          cases j with
          | zero => ext v; simp
          | succ j' => exact iteratedFDeriv_const_zero_of_pos (Nat.succ_pos j') (0 : ℝ) b
        rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
        cases i with
        | zero => simp; positivity
        | succ i' =>
            rw [iteratedFDeriv_const_zero_of_pos (Nat.succ_pos i')
              (0 : ContinuousMultilinearMap ℝ (fun _ : Fin j => Amb d) ℝ) a, norm_zero]
            positivity
      · have hev : (fun a' => iteratedFDeriv ℝ j (fun y => K a' y) b) = fun _ => 0 := funext fun a' => by
          have hev_b : (fun y => K a' y) =ᶠ[𝓝 b] fun _ => (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).mem_nhds hb] with b' hb'
            dsimp only [K]; rw [hψ_supp b' hb', mul_zero, zero_mul]
          rw [(hev_b.iteratedFDeriv ℝ j).eq_of_nhds]
          cases j with
          | zero => ext v; simp
          | succ j' => exact iteratedFDeriv_const_zero_of_pos (Nat.succ_pos j') (0 : ℝ) b
        rw [hev]
        cases i with
        | zero => simp; positivity
        | succ i' =>
            rw [iteratedFDeriv_const_zero_of_pos (Nat.succ_pos i')
              (0 : ContinuousMultilinearMap ℝ (fun _ : Fin j => Amb d) ℝ) a, norm_zero]
            positivity
    · push Not at hfar
      have hmul := (mixed_iteratedFDeriv_mul_rescaled m ht_pos (mul_nonneg hMφ hMψ) hMH hP_b hH_b hP_a hH_a
        (a := a) (b := b) (hP_bd a b) (fun r hr q hq => hH_bd r hr q hq a b hfar.1 hfar.2)).2.2 i hi j hj
      exact hmul.trans_eq (by ring)
  rw [ptsDoubleOn_swap_vars (integrable_cont_prod_sigma (N := N) hE₁.1 hE₂.1 hK_cont).2.2]
  have hsp := ptsDoubleOn_smooth_pair_bound (K := fun b a => K a b)
    (M_K := (2 ^ m : ℝ) ^ 2 * M_φ * M_ψ * M_H)
    hE₂ hE₁ hx₂ hx₁ ht1 ht3 (by positivity)
    (hK_cont.comp continuous_swap) (fun b => by dsimp only [K]; rw [hH_diag b, mul_zero])
    hK_b (fun b j hj => (hK_a b j hj).continuous) hK_a
    (fun b a hab => by
      dsimp only [K]
      rcases hab with hb | ha
      · rw [hψ_supp b hb, mul_zero, zero_mul]
      · rw [hφ_supp a (lt_of_le_of_lt hta_le ha), zero_mul, zero_mul])
    (fun j hj i hi b a => by
      have := hK_bd i hi j hj a b
      rwa [show -(j : ℝ) - (i : ℝ) = -(i : ℝ) - (j : ℝ) by ring])
  exact hsp.trans_eq (by ring)

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion
