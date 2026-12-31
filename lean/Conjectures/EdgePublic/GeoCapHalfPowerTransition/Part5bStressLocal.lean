import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5aLinErr

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion

/-! ## Section 1: Right-Set Union Splitting, Tangent Identity Form, and Cross-Boundary Bound -/

/-- Disjoint union additivity in the second set `E₂ = A ∪ B` for `ptsDoubleOn`. -/
lemma ptsDoubleOn_disjoint_union_right {d N n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {E₁ A B : Set (Amb d)} (hdisj : Disjoint A B) {K : Amb d → Amb d → ℝ}
    (h1a : ∀ a : S d, Integrable (fun b : S d => A.indicator (K ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (a : Amb d)))
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (b : Amb d))) (sigma d))
    (h1b : ∀ a : S d, Integrable (fun b : S d => B.indicator (K ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (a : Amb d)))
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (b : Amb d))) (sigma d))
    (hpA : Integrable (fun p : S d × S d => E₁.indicator (fun a => A.indicator (K a)
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.1 : Amb d)))
      ((sigma d).prod (sigma d)))
    (hpB : Integrable (fun p : S d × S d => E₁.indicator (fun a => B.indicator (K a)
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.1 : Amb d)))
      ((sigma d).prod (sigma d))) :
    ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ (A ∪ B) K =
      ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ A K + ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ B K := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hpAB : Integrable (fun p : S d × S d => E₁.indicator (fun a => (A ∪ B).indicator (K a)
      (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) := by
    refine (hpA.add hpB).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply]
    by_cases h1 : R • (p.1 : Amb d) ∈ E₁
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1, Set.indicator_of_mem h1]
      exact (congr_fun (Set.indicator_union_of_disjoint hdisj _) _).symm
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, add_zero]
  rw [ptsDoubleOn_swap_vars hpAB, ptsDoubleOn_swap_vars hpA, ptsDoubleOn_swap_vars hpB]
  have hpull : ∀ {S_0 : Set (Amb d)},
      Integrable (fun p : S d × S d => E₁.indicator (fun a => S_0.indicator (K a) (R • (p.2 : Amb d)))
        (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) →
      Integrable (fun y₁ : S d => S_0.indicator (fun b => ∫ y₂ : S d, E₁.indicator (fun a => K a b)
        (R • (y₂ : Amb d)) ∂(sigma d)) (R • (y₁ : Amb d))) (sigma d) := fun {S_0} hp => by
    refine hp.swap.integral_prod_left.congr (Eventually.of_forall fun y₁ => ?_)
    simp only [Function.comp_apply, Prod.swap]
    by_cases h1 : R • (y₁ : Amb d) ∈ S_0
    · rw [Set.indicator_of_mem h1]
      refine integral_congr_ae (Eventually.of_forall fun y₂ => ?_)
      dsimp only
      by_cases h2 : R • (y₂ : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2, Set.indicator_of_mem h1]
      · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2]
    · rw [Set.indicator_of_notMem h1]
      have hz : (fun y₂ : S d => E₁.indicator (fun a => S_0.indicator (K a) (R • (y₁ : Amb d)))
          (R • (y₂ : Amb d))) = fun _ => 0 := funext fun y₂ => by
        by_cases h2 : R • (y₂ : Amb d) ∈ E₁
        · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
        · rw [Set.indicator_of_notMem h2]
      rw [hz, integral_zero]
  exact ptsDoubleOn_disjoint_union_left hdisj h1a h1b (hpull hpA) (hpull hpB) rfl

/-- On `S_R^d`, `‖a - b‖ ^ (-s - 2) * ⟪tanId R a (a - b), a - b⟫ = ‖a - b‖ ^ (-s) - (4 R^2)⁻¹ ‖a - b‖ ^ (2 - s)`. -/
lemma eaBall_tanId_quad_form {d : ℕ} {s R : ℝ} (hR : 0 < R)
    {a b : Amb d} (ha : ‖a‖ = R) (hb : ‖b‖ = R) (hab : a ≠ b) :
    ‖a - b‖ ^ (-s - 2) * ⟪Part4bGeomOps.tanId R a (a - b), a - b⟫_ℝ =
      ‖a - b‖ ^ (-s) - (4 * R ^ 2)⁻¹ * ‖a - b‖ ^ (2 - s) := by
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hinner_a : ⟪a, a - b⟫_ℝ = ‖a - b‖ ^ 2 / 2 := by
    have hsq : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_sub_sq_real a b
    have h1 : ⟪a, a - b⟫_ℝ = ‖a‖ ^ 2 - ⟪a, b⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    rw [ha, hb] at hsq
    rw [ha] at h1
    linarith only [hsq, h1]
  have hquad : ⟪Part4bGeomOps.tanId R a (a - b), a - b⟫_ℝ =
      ‖a - b‖ ^ 2 - (4 * R ^ 2)⁻¹ * ‖a - b‖ ^ 4 := by
    rw [Part4bGeomOps.tanId_apply, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_smul_left, hinner_a]
    have hzpow : R ^ (-2 : ℤ) = (R ^ 2)⁻¹ := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    rw [hzpow]; field_simp [hR.ne']; ring
  have hp1 : ‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2 = ‖a - b‖ ^ (-s) := by
    rw [← Real.rpow_natCast ‖a - b‖ 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
  have hp2 : ‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 4 = ‖a - b‖ ^ (2 - s) := by
    rw [← Real.rpow_natCast ‖a - b‖ 4, ← Real.rpow_add hpos]; congr 1; push_cast; ring
  rw [hquad, mul_sub, hp1]
  calc ‖a - b‖ ^ (-s) - ‖a - b‖ ^ (-s - 2) * ((4 * R ^ 2)⁻¹ * ‖a - b‖ ^ 4)
      = ‖a - b‖ ^ (-s) - (4 * R ^ 2)⁻¹ * (‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 4) := by ring
    _ = ‖a - b‖ ^ (-s) - (4 * R ^ 2)⁻¹ * ‖a - b‖ ^ (2 - s) := by rw [hp2]

/-- Cross-boundary collar membership for `y₁ ∈ eaBall z U R W` within `2 * r` (`r ≤ 4 * W`) of `y₂ ∈ Dᶜ`. -/
private lemma eaBall_cross_collar_mem {d : ℕ} (hd : 2 ≤ d)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {R W r : ℝ} (hR_pos : 0 < R) (_hW_pos : 0 < W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R)
    (_hr_pos : 0 < r) (hr4W : r ≤ 4 * W)
    {y₁ y₂ : S d} (h1 : R • (y₁ : Amb d) ∈ eaBall d z U R W)
    (h2 : R • (y₂ : Amb d) ∈ (eaBall d z U R W)ᶜ)
    (hdist : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * r) :
    ‖Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y₁ : Amb d))‖ ≤ W ∧
    |‖Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y₁ : Amb d))‖ ^ 2 - W ^ 2| ≤ 64 * W * r := by
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith only [hWR, hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := h1
  have hu₁W : ‖u₁‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₁
  have hinv₁ : Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y₁ : Amb d)) = u₁ := by
    rw [← hu₁_eq]
    exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos
      (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hu₁W, hW_le_cea])
  rw [hinv₁]
  refine ⟨hu₁W, ?_⟩
  have hy2_norm : ‖R • (y₂ : Amb d)‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₂.2, mul_one]
  have hd1 : ‖R • (y₁ : Amb d) - R • z‖ ≤ 2 * W :=
    eaBall_dist_le hd hz hUz hR_pos hW_le_cea ⟨u₁, hu₁, hu₁_eq⟩
  have hy2_close : ‖R • (y₂ : Amb d) - R • z‖ < Part4aEqualAreaAndDiv.c_ea' d * R := by
    have htri := norm_add_le (R • (y₂ : Amb d) - R • (y₁ : Amb d)) (R • (y₁ : Amb d) - R • z)
    rw [sub_add_sub_cancel, norm_sub_rev (R • (y₂ : Amb d)) (R • (y₁ : Amb d))] at htri
    have hcR : 0 < Part4aEqualAreaAndDiv.c_ea' d * R := mul_pos (Part4aEqualAreaAndDiv.c_ea'_pos d hd) hR_pos
    have hWR' : 32 * W ≤ Part4aEqualAreaAndDiv.c_ea' d * R := by
      calc 32 * W ≤ 32 * ((Part4aEqualAreaAndDiv.c_ea' d / 32) * R) := by linarith only [hWR]
        _ = Part4aEqualAreaAndDiv.c_ea' d * R := by ring
    linarith only [htri, hdist, hr4W, hd1, hWR', hcR]
  have hinv₂ := Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR_pos hy2_norm hy2_close
  set u₂ : Ed d := Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y₂ : Amb d))
  have hu₂_gt : W < ‖u₂‖ := by
    by_contra hle; push Not at hle
    exact h2 ⟨u₂, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, hinv₂.1⟩
  have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos (u := u₁) (v := u₂)
    (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hu₁W, hW_le_cea])
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact hinv₂.2.le)).1
  rw [hu₁_eq, hinv₂.1] at hbil
  have hdiff_u : ‖u₂‖ - ‖u₁‖ ≤ 4 * r := by
    have htri : ‖u₂‖ ≤ ‖u₁‖ + ‖u₁ - u₂‖ := by
      have := norm_add_le u₁ (u₂ - u₁); rw [add_sub_cancel, norm_sub_rev] at this; linarith only [this]
    linarith only [htri, hbil, hdist]
  have hW_u1 : W - ‖u₁‖ ≤ 4 * r := by linarith only [hu₂_gt, hdiff_u]
  rw [abs_of_nonpos (by nlinarith only [hu₁W, norm_nonneg u₁])]
  nlinarith only [hu₁W, hW_u1, norm_nonneg u₁]

/-- Cross-boundary stress bound across `D × Dᶜ` for any smooth `W`-scale tensor field `A`. -/
theorem stressOp_eaBall_cross_bound {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hp_hi : p < 1) (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_cr : ℝ, 0 < C_cr ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W B : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (_ : 0 ≤ B) {A : Amb d → (Amb d →L[ℝ] Amb d)}
        (_ : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) A)
        (_ : ∀ j ≤ 2 * m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j A y‖ ≤ B * W ^ (-(j : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let D : Set (Amb d) := eaBall d z U R W
        let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
        |ptsDoubleOn d N N N x x D Dᶜ (stressKernel s W A)| ≤
          C_cr * B * energyErr d a_exp W := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hp_pos : 0 < p := by linarith
  set a_exp : ℝ := 2 * p - ((d : ℝ) - s)
  have ha_pos : 0 < a_exp := by dsimp only [a_exp]; linarith
  obtain ⟨C_ball, hC_ball, hball_cc⟩ := clipped_count_eaBall hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_short, hC_short, hshort_bd⟩ := ptsDoubleOn_short_dominated_bound hd hs_pos hsd hc_sep
  obtain ⟨C_col_v, hC_col_v, hcol_v⟩ := ellipsoid_collar_volume_le hd 0 80 (by norm_num)
  obtain ⟨C_ell, hC_ell, hell⟩ := ellipsoid_shell_packing_le hd
  obtain ⟨C_bp, hC_bp, hbp⟩ := eaBall_packing_le hd
  obtain ⟨C_bsh, hC_bsh, hbsh⟩ := ptsDoubleOn_biv_shell_bound hd m_ord
  obtain ⟨C_biv, hC_biv, hbiv⟩ := stressShell_biv_deriv_bound (d := d) s m_ord 4 (by norm_num)
  obtain ⟨C_rad, hC_rad, hrad_bd⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) (2 * m_ord)
  set r0 : ℝ := min (c_sep / 2) 1
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  have hr0_le1 : r0 ≤ 1 := min_le_right _ _
  set C_pk1 : ℝ := C_ell * (1 + 80 / r0) * (8 / r0) ^ (d - 1)
  set C_net : ℝ := max (C_ell * (1 + 128 : ℝ) * (2 : ℝ) ^ (d - 1)) (C_bp * (4 : ℝ) ^ (d - 1))
  set C_sh_tot : ℝ := C_short * (2 * C_pk1 + C_col_v)
  set M_φ : ℝ := C_rad * (4 : ℝ) ^ (2 * m_ord)
  set C_shell_each : ℝ := C_bsh * C_ball * (C_sc + C_ball) * (C_biv * M_φ) * C_net * (2 : ℝ) ^ (1 - a_exp)
  set C_cr : ℝ := C_sh_tot + C_shell_each + 1
  refine ⟨C_cr, by positivity, fun {N x} hcfg {z} hz {U} hUz {W B} hW1 hWR hB {A} hA_cd hA_bd => ?_⟩
  intro R D a_exp'
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith only [hWR, hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
  have h8W_le_cea : 8 * W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith only [hWR, hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
  have hD_cc : HasClippedCount d N N x p m_ord C_ball D := hball_cc hcfg hz hUz hW1 hWR
  have hDc_cc : HasClippedCount d N N x p m_ord (C_sc + C_ball) Dᶜ :=
    hasClippedCount_compl (hasClippedCount_univ hcfg) hD_cc
  have hD_meas : MeasurableSet D := hD_cc.1
  have hDc_meas : MeasurableSet Dᶜ := hDc_cc.1
  have hD_dist : ∀ y ∈ D, ‖y - R • z‖ ≤ 2 * W := fun y hy => eaBall_dist_le hd hz hUz hR_pos hW_le_cea hy
  have hA0 : ∀ y : Amb d, ‖A y‖ ≤ B := fun y => by
    have h0 := hA_bd 0 (Nat.zero_le _) y; simpa [norm_iteratedFDeriv_zero] using h0
  have hsep_all : ∀ i j : Fin N, i ≠ j → c_sep ≤ ‖R • (x i : Amb d) - R • (x j : Amb d)‖ := fun i j hij =>
    sep_rescaled hcfg hij
  have hinj_x : Function.Injective x := fun i j hij => by
    by_contra hne; have hs := hsep_all i j hne; rw [hij, sub_self, norm_zero] at hs; linarith only [hs, hc_sep]
  set K_dy : ℕ := dyadicN W
  let K_sh : Amb d → Amb d → ℝ := fun a b => stressChi ‖a - b‖ * stressKernel s W A a b
  let H_k : ℕ → Amb d → Amb d → ℝ := fun k a b =>
    stressChi (‖a - b‖ / W) * rieszShellK (s + 2) ((2 : ℝ) ^ (k + 1)) (a - b) * ⟪A a (a - b), a - b⟫_ℝ
  have hK_sh_dom : ∀ a b : Amb d, |K_sh a b| ≤ B * shortRieszK s (a - b) := fun a b => by
    dsimp only [K_sh, shortRieszK]
    rw [abs_mul, abs_of_nonneg (stressChi_nonneg _)]
    calc stressChi ‖a - b‖ * |stressKernel s W A a b|
        ≤ stressChi ‖a - b‖ * (B * ‖a - b‖ ^ (-s)) :=
          mul_le_mul_of_nonneg_left (stressKernel_abs_le hB hA0 a b) (stressChi_nonneg _)
      _ = B * (stressChi ‖a - b‖ * ‖a - b‖ ^ (-s)) := by ring
  have hHk_cont : ∀ k : ℕ, Continuous (Function.uncurry (H_k k)) := fun k => by
    have hrk_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hdiff : Continuous (fun q : Amb d × Amb d => q.1 - q.2) := continuous_fst.sub continuous_snd
    have hchi : Continuous (fun q : Amb d × Amb d => stressChi (‖q.1 - q.2‖ / W)) :=
      stressChi_contDiff.continuous.comp ((continuous_norm.comp hdiff).div_const W)
    have hrsh : Continuous (fun q : Amb d × Amb d => rieszShellK (s + 2) ((2 : ℝ) ^ (k + 1)) (q.1 - q.2)) :=
      (rieszShellK_contDiff hrk_pos).continuous.comp hdiff
    have happ : Continuous (fun q : Amb d × Amb d => A q.1 (q.1 - q.2)) :=
      isBoundedBilinearMap_apply.continuous.comp ((hA_cd.continuous.comp continuous_fst).prodMk hdiff)
    exact (hchi.mul hrsh).mul (happ.inner hdiff)
  have hsplit : ptsDoubleOn d N N N x x D Dᶜ (stressKernel s W A) =
      ptsDoubleOn d N N N x x D Dᶜ K_sh +
      ∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x D Dᶜ (H_k k) := by
    have hpt : ∀ a b : Amb d, stressKernel s W A a b = K_sh a b + ∑ k ∈ Finset.range K_dy, H_k k a b := fun a b => by
      by_cases h2W : 2 * W ≤ ‖a - b‖
      · have h0W : stressChi (‖a - b‖ / W) = 0 :=
          stressChi_zero_of_two_le (by rw [le_div_iff₀ hW_pos]; exact h2W)
        have hsum0 : ∑ k ∈ Finset.range K_dy, H_k k a b = 0 :=
          Finset.sum_eq_zero fun k _ => by dsimp only [H_k]; rw [h0W, zero_mul, zero_mul]
        dsimp only [K_sh, stressKernel]; rw [h0W, hsum0, zero_mul, zero_mul, mul_zero, add_zero]
      · push Not at h2W
        have htel := shellBump_telescoping ‖a - b‖ K_dy
        have h1M : stressChi (‖a - b‖ / (2 : ℝ) ^ K_dy) = 1 :=
          stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (by linarith [dyadicN_ge hW1]))
        have hsum_eq : ∑ k ∈ Finset.range K_dy, H_k k a b =
            (∑ k ∈ Finset.range K_dy, shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1))) * stressKernel s W A a b := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [H_k, rieszShellK, stressKernel]
          have hexp : -(s + 2) = -s - 2 := by ring
          rw [hexp]; ring
        rw [hsum_eq]; dsimp only [K_sh]
        rw [← add_mul, ← htel, h1M, one_mul]
    have hK_sh_meas : Measurable (Function.uncurry K_sh) :=
      (stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
        (stressKernel_measurable s W hA_cd.continuous.measurable)
    have hi_sh := integrable_riesz_prod_sigma (N := N) (K := K_sh) (M := B) hd hcfg.hN hsd hD_meas hDc_meas hK_sh_meas hB
      (fun a b => (hK_sh_dom a b).trans (mul_le_mul_of_nonneg_left (shortRieszK_le s (a - b)) hB))
    have hsum_cont : Continuous (Function.uncurry fun a b => ∑ k ∈ Finset.range K_dy, H_k k a b) := by
      have heq : (Function.uncurry fun a b => ∑ k ∈ Finset.range K_dy, H_k k a b) =
          fun q => ∑ k ∈ Finset.range K_dy, Function.uncurry (H_k k) q := rfl
      rw [heq]; exact continuous_finsetSum _ fun k _ => hHk_cont k
    have hi_sum := integrable_cont_prod_sigma (N := N) hD_meas hDc_meas hsum_cont
    dsimp only at hi_sh hi_sum
    rw [ptsDoubleOn_congr (K₂ := fun a b => K_sh a b + ∑ k ∈ Finset.range K_dy, H_k k a b)
        (fun y₁ y₂ _ _ _ => hpt _ _) hd,
      ptsDoubleOn_add (K₁ := K_sh) (K₂ := fun a b => ∑ k ∈ Finset.range K_dy, H_k k a b)
        (fun i => hi_sh.1 (x i)) (fun i => hi_sum.1 (x i))
        (fun j => hi_sh.2.1 (x j)) (fun j => hi_sum.2.1 (x j)) hi_sh.2.2 hi_sum.2.2,
      ptsDoubleOn_finset_sum_cont hD_meas hDc_meas (Finset.range K_dy) H_k (fun k _ => hHk_cont k)]
  -- Bound 1: Short-range term `K_sh` on `D × Dᶜ`
  have hshort_bd_val : |ptsDoubleOn d N N N x x D Dᶜ K_sh| ≤ C_sh_tot * B * energyErr d a_exp W := by
    let U_col80 : Set (Ed d) := {u : Ed d | |‖u‖ ^ 2 - W ^ 2| ≤ 80 * W} ∩ Metric.closedBall (0 : Ed d) (8 * W)
    let S_col : Set (Amb d) := (Part4aEqualAreaAndDiv.eaChart d z U R '' U_col80) ∩ {y : Amb d | ‖y - R • z‖ ≤ 4 * W}
    have hS_col_m : MeasurableSet S_col := by
      have hU_closed : IsClosed {u : Ed d | |‖u‖ ^ 2 - W ^ 2| ≤ 80 * W} :=
        isClosed_le ((continuous_norm.pow 2).sub continuous_const).abs continuous_const
      have hK_cpt : IsCompact U_col80 :=
        (isCompact_closedBall (0 : Ed d) (8 * W)).of_isClosed_subset
          (hU_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
      obtain ⟨_, _, hchart_cd⟩ := Part4aEqualAreaAndDiv.eaChart_contDiff_bounds d hd 0
      have hchart_cont : ContinuousOn (Part4aEqualAreaAndDiv.eaChart d z U R) U_col80 := fun u hu =>
        (hchart_cd hz hUz hR_pos (by
          have hu8 : ‖u‖ ≤ 8 * W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
          simp only [Metric.mem_closedBall, dist_zero_right]; linarith only [hu8, h8W_le_cea])).1.continuousAt.continuousWithinAt
      have hball4 : MeasurableSet {y : Amb d | ‖y - R • z‖ ≤ 4 * W} :=
        (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
      exact (hK_cpt.image_of_continuousOn hchart_cont).isClosed.measurableSet.inter hball4
    have hS_col_prop : ∀ y ∈ S_col, ‖y - R • z‖ ≤ 4 * W ∧
        ‖Part4aEqualAreaAndDiv.eaChartInv d z U R y‖ ≤ 8 * W ∧
        |‖Part4aEqualAreaAndDiv.eaChartInv d z U R y‖ ^ 2 - W ^ 2| ≤ 80 * W ∧
        Part4aEqualAreaAndDiv.eaChart d z U R (Part4aEqualAreaAndDiv.eaChartInv d z U R y) = y := by
      rintro y ⟨⟨u, hu, hu_eq⟩, h4⟩
      have hu8 : ‖u‖ ≤ 8 * W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
      have hinv : Part4aEqualAreaAndDiv.eaChartInv d z U R y = u := by
        rw [← hu_eq]
        exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos
          (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hu8, h8W_le_cea])
      exact ⟨h4, hinv ▸ hu8, hinv ▸ hu.1, hinv ▸ hu_eq⟩
    set E₁' : Set (Amb d) := D ∩ S_col
    set E₂' : Set (Amb d) := Dᶜ ∩ S_col
    have hE1'_m : MeasurableSet E₁' := hD_meas.inter hS_col_m
    have hE2'_m : MeasurableSet E₂' := hDc_meas.inter hS_col_m
    have hcongr_col : ptsDoubleOn d N N N x x D Dᶜ K_sh = ptsDoubleOn d N N N x x E₁' E₂' K_sh := by
      refine ptsDoubleOn_congr_sets hd Set.inter_subset_left Set.inter_subset_left fun y₁ y₂ h1 h2 _ hK => ?_
      have hd2 : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 := by
        by_contra hgt; push Not at hgt; apply hK
        dsimp only [K_sh]; rw [stressChi_zero_of_two_le hgt.le, zero_mul]
      have hc1 := eaBall_cross_collar_mem hd hz hUz hR_pos hW_pos hWR one_pos (by linarith only [hW1]) h1 h2 (by linarith only [hd2])
      have h1_4W : ‖R • (y₁ : Amb d) - R • z‖ ≤ 4 * W := by linarith only [hD_dist _ h1, hW_pos]
      have h2_4W : ‖R • (y₂ : Amb d) - R • z‖ ≤ 4 * W := by
        have htri := norm_add_le (R • (y₂ : Amb d) - R • (y₁ : Amb d)) (R • (y₁ : Amb d) - R • z)
        rw [sub_add_sub_cancel, norm_sub_rev (R • (y₂ : Amb d)) (R • (y₁ : Amb d))] at htri
        linarith only [htri, hd2, hD_dist _ h1, hW1]
      have hy1_n : ‖R • (y₁ : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₁.2, mul_one]
      have hy2_n : ‖R • (y₂ : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₂.2, mul_one]
      have hcR : 0 < Part4aEqualAreaAndDiv.c_ea' d * R := mul_pos (Part4aEqualAreaAndDiv.c_ea'_pos d hd) hR_pos
      have hWR' : 32 * W ≤ Part4aEqualAreaAndDiv.c_ea' d * R := by
        have h0 : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R := hWR
        calc 32 * W ≤ 32 * ((Part4aEqualAreaAndDiv.c_ea' d / 32) * R) := by linarith only [h0]
          _ = Part4aEqualAreaAndDiv.c_ea' d * R := by ring
      have hinv₁ := Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR_pos hy1_n
        (by linarith only [h1_4W, hWR', hcR])
      have hinv₂ := Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR_pos hy2_n
        (by linarith only [h2_4W, hWR', hcR])
      set u₁ := Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y₁ : Amb d))
      set u₂ := Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y₂ : Amb d))
      have hc1_1 : ‖u₁‖ ≤ W := hc1.1
      have hc1_2 : |‖u₁‖ ^ 2 - W ^ 2| ≤ 64 * W * 1 := hc1.2
      have hu₂_gt : W < ‖u₂‖ := by
        by_contra hle; push Not at hle
        exact h2 ⟨u₂, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, hinv₂.1⟩
      have h0_cb : (0 : Ed d) ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) :=
        Metric.mem_closedBall_self (by have := Part4aEqualAreaAndDiv.c_ea_pos d hd; positivity)
      have hbil0 := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos (u := u₂) (v := 0)
        (by rw [Metric.mem_closedBall, dist_zero_right]; exact hinv₂.2.le) h0_cb).1
      rw [hinv₂.1, Part4aEqualAreaAndDiv.eaChart_zero d hd z U R, sub_zero] at hbil0
      have hu₂_le8W : ‖u₂‖ ≤ 8 * W := by linarith only [hbil0, h2_4W]
      have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos (u := u₁) (v := u₂)
        (by rw [Metric.mem_closedBall, dist_zero_right]; exact hinv₁.2.le)
        (by rw [Metric.mem_closedBall, dist_zero_right]; exact hinv₂.2.le)).1
      rw [hinv₁.1, hinv₂.1] at hbil
      have hu2_u1 : ‖u₂‖ ≤ ‖u₁‖ + 4 := by
        have htri := norm_add_le u₁ (u₂ - u₁); rw [add_sub_cancel, norm_sub_rev] at htri; linarith only [htri, hbil, hd2]
      have hc2 : |‖u₂‖ ^ 2 - W ^ 2| ≤ 80 * W := by
        rw [abs_of_nonneg (by nlinarith only [hu₂_gt, hW_pos])]
        nlinarith only [hu2_u1, hc1_1, hW1, norm_nonneg u₁, norm_nonneg u₂]
      refine ⟨⟨h1, ⟨⟨u₁, ⟨show |‖u₁‖ ^ 2 - W ^ 2| ≤ 80 * W by linarith only [hc1_2, hW_pos],
          by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hc1_1, hW_pos]⟩, hinv₁.1⟩, h1_4W⟩⟩,
        ⟨h2, ⟨⟨u₂, ⟨hc2, by rw [Metric.mem_closedBall, dist_zero_right]; exact hu₂_le8W⟩, hinv₂.1⟩, h2_4W⟩⟩⟩
    rw [hcongr_col]
    have hvol_E1' : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ E₁'} ≤ C_col_v * W ^ ((d : ℝ) - 1) := by
      have hsub_col : {y : S d | R • (y : Amb d) ∈ E₁'} ⊆
          {y : S d | ‖R • (y : Amb d) - R • z‖ ≤ 4 * W ∧
            ∃ q : Fin (0 + 1), |‖extEllipsoids Fin.elim0 q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ^ 2 - W ^ 2| ≤ 80 * W} := by
        intro y hy
        have hp := hS_col_prop _ hy.2
        exact ⟨hp.1, ⟨0, Nat.zero_lt_one⟩, by simp only [extEllipsoids]; exact hp.2.2.1⟩
      have hm := measureReal_mono hsub_col (measure_ne_top (sigma d) _)
      have hv := hcol_v hcfg.hN hz hUz hW1 hWR Fin.elim0 (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
      exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)).trans hv
    have hcard_col : ∀ {E_sub : Set (Amb d)}, E_sub ⊆ S_col →
        ((Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ E_sub)).card : ℝ) ≤ C_pk1 * W ^ ((d : ℝ) - 1) := by
      intro E_sub hE_sub
      let I_f := Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ E_sub)
      let uOf : Fin N → Ed d := fun i => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (x i : Amb d))
      let F_u : Finset (Ed d) := I_f.image uOf
      have hIu : ∀ i ∈ I_f, ‖uOf i‖ ≤ 8 * W ∧ |‖uOf i‖ ^ 2 - W ^ 2| ≤ 80 * W ∧
          Part4aEqualAreaAndDiv.eaChart d z U R (uOf i) = R • (x i : Amb d) := fun i hi => by
        have hp := hS_col_prop _ (hE_sub (Finset.mem_filter.mp hi).2)
        exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
      have hinj_on : Set.InjOn uOf I_f := fun i hi j hj hij => by
        have h1 := (hIu i hi).2.2; have h2 := (hIu j hj).2.2
        exact hinj_x (Subtype.ext (smul_right_injective (Amb d) hR_pos.ne' (by change R • (x i : Amb d) = R • (x j : Amb d); rw [← h1, hij, h2])))
      rw [show I_f.card = F_u.card from (Finset.card_image_of_injOn hinj_on).symm]
      have hsep_F : ∀ a ∈ F_u, ∀ b ∈ F_u, a ≠ b → r0 ≤ ‖a - b‖ := fun a ha b hb hab => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos (u := uOf i) (v := uOf j)
          (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [(hIu i hi).1, h8W_le_cea])
          (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [(hIu j hj).1, h8W_le_cea])).2
        rw [(hIu i hi).2.2, (hIu j hj).2.2] at hbil
        have hs := hsep_all i j (fun h => hab (by rw [h])); have hr0c : r0 ≤ c_sep / 2 := min_le_left _ _
        linarith only [hbil, hs, hr0c]
      have hpk := hell (ContinuousLinearEquiv.refl ℝ (Ed d))
        (by change |LinearMap.det (LinearMap.id : Ed d →ₗ[ℝ] Ed d)| = 1; simp)
        (fun u => by simp only [ContinuousLinearEquiv.refl_apply]; exact ⟨by linarith [norm_nonneg u], by linarith [norm_nonneg u]⟩)
        0 W (8 * W) r0 (80 / r0) F_u hW_pos (by positivity) hr0_pos (by linarith only [hW1, hr0_le1]) (by positivity)
        (fun u hu => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
          refine ⟨by simpa using (hIu i hi).1, ?_⟩
          have hcan : (80 / r0) * W * r0 = 80 * W := by field_simp [hr0_pos.ne']
          simpa [hcan] using (hIu i hi).2.1) hsep_F
      have hd1_c : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine hpk.trans_eq ?_
      rw [show (8 * W) / r0 = (8 / r0) * W by ring, mul_pow, ← Real.rpow_natCast W (d - 1), hd1_c]
      dsimp only [C_pk1]; ring
    have hs := hshort_bd hcfg.hN hE1'_m hE2'_m
      (M₁ := C_pk1 * W ^ ((d : ℝ) - 1)) (M₂ := C_pk1 * W ^ ((d : ℝ) - 1)) (V₁ := C_col_v * W ^ ((d : ℝ) - 1)) (M_sh := B)
      (by positivity) (by positivity) (by positivity) hB (K_sh := K_sh)
      (fun y₁ y₂ _ _ _ => hK_sh_dom _ _)
      (fun i j hij _ _ => hsep_all i j hij) (fun i j hij _ _ => hsep_all i j hij)
      (fun i j hne _ _ => hsep_all i j (fun h => hne (by rw [h])))
      (hcard_col Set.inter_subset_right) (hcard_col Set.inter_subset_right) hvol_E1'
    have hWd1_err : W ^ ((d : ℝ) - 1) ≤ energyErr d a_exp W := by
      unfold energyErr; exact le_mul_of_one_le_right (by positivity) (dyadicJ_ge_one a_exp W)
    calc |ptsDoubleOn d N N N x x E₁' E₂' K_sh|
        ≤ C_short * B * (C_pk1 * W ^ ((d : ℝ) - 1) + C_pk1 * W ^ ((d : ℝ) - 1) + C_col_v * W ^ ((d : ℝ) - 1)) := hs
      _ = C_sh_tot * B * W ^ ((d : ℝ) - 1) := by dsimp only [C_sh_tot]; ring
      _ ≤ C_sh_tot * B * energyErr d a_exp W := mul_le_mul_of_nonneg_left hWd1_err (by positivity)
  -- Bound 2: Dyadic shells `k < K_dy` on `D × Dᶜ`
  have hshell_each : ∀ k ∈ Finset.range K_dy,
      |ptsDoubleOn d N N N x x D Dᶜ (H_k k)| ≤
        C_shell_each * B * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp) := fun k _ => by
    set rk : ℝ := (2 : ℝ) ^ (k + 1)
    have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
    have hrk_pos : 0 < rk := by positivity
    by_cases hrk4W : 4 * W ≤ rk
    · have h0 : ptsDoubleOn d N N N x x D Dᶜ (H_k k) = 0 := by
        rw [ptsDoubleOn_congr (K₂ := fun _ _ => 0) (fun y₁ y₂ _ _ _ => ?_) hd]
        · simp [ptsDoubleOn]
        · by_cases hd2 : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ rk / 2
          · dsimp only [H_k]; rw [rieszShellK_supp hrk_pos (Or.inl hd2), mul_zero, zero_mul]
          · push Not at hd2
            dsimp only [H_k]
            rw [stressChi_zero_of_two_le (by rw [le_div_iff₀ hW_pos]; linarith only [hd2, hrk4W]), zero_mul, zero_mul]
      rw [h0, abs_zero]; positivity
    · push Not at hrk4W
      have h8rk : 8 * rk ≤ 3 * R := by nlinarith only [hrk4W, hWR, hc'_le8, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
      have hφ_cd : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) (fun w : Amb d => stressChi (‖w‖ / W)) := by
        have heq : (fun w : Amb d => stressChi (‖w‖ / W)) = fun w => stressChi (‖w - (0 : Amb d)‖ / W) := funext fun w => by simp
        rw [heq]; exact (radial_cutoff_contDiff (0 : Amb d) W).of_le (WithTop.coe_le_coe.mpr le_top)
      have hφ_bd : ∀ l ≤ 2 * m_ord, ∀ w : Amb d,
          ‖iteratedFDeriv ℝ l (fun v : Amb d => stressChi (‖v‖ / W)) w‖ ≤ M_φ * rk ^ (-(l : ℝ)) := fun l hl w => by
        have heq : (fun v : Amb d => stressChi (‖v‖ / W)) = fun v => stressChi (‖v - (0 : Amb d)‖ / W) := funext fun v => by simp
        rw [heq]
        have h1 := hrad_bd (0 : Amb d) W hW_pos l hl w
        have h4' : W ^ (-(l : ℝ)) ≤ (rk / 4) ^ (-(l : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hrk4W]) (neg_nonpos.mpr (Nat.cast_nonneg l))
        have hdiv : (rk / 4) ^ (-(l : ℝ)) = (4 : ℝ) ^ l * rk ^ (-(l : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow hrk_pos.le (by positivity),
            show (4⁻¹ : ℝ) ^ (-(l : ℝ)) = (4 : ℝ) ^ l by
              rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv, Real.rpow_natCast], mul_comm]
        have h4le : (4 : ℝ) ^ l ≤ (4 : ℝ) ^ (2 * m_ord) := pow_le_pow_right₀ (by norm_num) hl
        calc ‖iteratedFDeriv ℝ l (fun v : Amb d => stressChi (‖v - (0 : Amb d)‖ / W)) w‖
            ≤ C_rad * W ^ (-(l : ℝ)) := h1
          _ ≤ C_rad * ((4 : ℝ) ^ (2 * m_ord) * rk ^ (-(l : ℝ))) :=
              mul_le_mul_of_nonneg_left (h4'.trans (hdiv.le.trans (mul_le_mul_of_nonneg_right h4le (by positivity)))) (by linarith only [hC_rad])
          _ = M_φ * rk ^ (-(l : ℝ)) := by dsimp only [M_φ]; ring
      have hbiv_k := hbiv hrk_pos hW_pos hrk4W.le hB (by positivity) hφ_cd hφ_bd hA_cd hA_bd
      have hnet : ∀ A_f : Finset (S d),
          (∀ a ∈ A_f, a ∈ {y : S d | R • (y : Amb d) ∈ D ∧ ∃ y₂ : S d, R • (y₂ : Amb d) ∈ Dᶜ ∧
            ‖R • (y : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * rk}) →
          (∀ a ∈ A_f, ∀ b ∈ A_f, a ≠ b → rk / R ≤ ‖(a : Amb d) - (b : Amb d)‖) →
          (A_f.card : ℝ) ≤ C_net * (W / rk) ^ (d - 1) := fun A_f hAf hsepA => by
        have hsepR : ∀ a ∈ A_f, ∀ b ∈ A_f, a ≠ b → rk ≤ ‖R • (a : Amb d) - R • (b : Amb d)‖ := fun a ha b hb hab => by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
          have := (div_le_iff₀ hR_pos).mp (hsepA a ha b hb hab)
          linarith only [this]
        by_cases hrkW : rk ≤ W
        · let uOf : S d → Ed d := fun a => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (a : Amb d))
          let F_u : Finset (Ed d) := A_f.image uOf
          have hAu : ∀ a ∈ A_f, ‖uOf a‖ ≤ W ∧ |‖uOf a‖ ^ 2 - W ^ 2| ≤ 64 * W * rk ∧
              Part4aEqualAreaAndDiv.eaChart d z U R (uOf a) = R • (a : Amb d) := fun a ha => by
            obtain ⟨h1, y₂, h2, hd2⟩ := hAf a ha
            have hc := eaBall_cross_collar_mem hd hz hUz hR_pos hW_pos hWR hrk_pos hrk4W.le h1 h2 hd2
            obtain ⟨u, hu, hu_eq⟩ := h1
            have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
            have hinv : uOf a = u := by
              dsimp only [uOf]; rw [← hu_eq]
              exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [huW, hW_le_cea])
            exact ⟨hc.1, hc.2, hinv ▸ hu_eq⟩
          have hinj_A : Set.InjOn uOf A_f := fun a ha b hb hab => by
            have h1 := (hAu a ha).2.2; have h2 := (hAu b hb).2.2
            exact Subtype.ext (smul_right_injective (Amb d) hR_pos.ne' (by change R • (a : Amb d) = R • (b : Amb d); rw [← h1, hab, h2]))
          rw [show A_f.card = F_u.card from (Finset.card_image_of_injOn hinj_A).symm]
          have hsep_F : ∀ u ∈ F_u, ∀ v ∈ F_u, u ≠ v → rk / 2 ≤ ‖u - v‖ := fun u hu v hv huv => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
            have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos (u := uOf a) (v := uOf b)
              (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [(hAu a ha).1, hW_le_cea])
              (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [(hAu b hb).1, hW_le_cea])).2
            rw [(hAu a ha).2.2, (hAu b hb).2.2] at hbil
            linarith only [hbil, hsepR a ha b hb (fun h => huv (by rw [h]))]
          have hpk := hell (ContinuousLinearEquiv.refl ℝ (Ed d))
            (by change |LinearMap.det (LinearMap.id : Ed d →ₗ[ℝ] Ed d)| = 1; simp)
            (fun u => by simp only [ContinuousLinearEquiv.refl_apply]; exact ⟨by linarith [norm_nonneg u], by linarith [norm_nonneg u]⟩)
            0 W W (rk / 2) 128 F_u hW_pos hW_pos (by positivity) (by linarith only [hrkW, hW_pos]) (by norm_num)
            (fun u hu => by
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
              refine ⟨by simpa using (hAu a ha).1, ?_⟩
              have h128 : (128 : ℝ) * W * (rk / 2) = 64 * W * rk := by ring
              simpa [h128] using (hAu a ha).2.1) hsep_F
          have hpow : (W / (rk / 2)) ^ (d - 1) = (2 : ℝ) ^ (d - 1) * (W / rk) ^ (d - 1) := by
            rw [show W / (rk / 2) = 2 * (W / rk) by ring, mul_pow]
          rw [hpow] at hpk
          calc (F_u.card : ℝ) ≤ (C_ell * (1 + 128 : ℝ) * (2 : ℝ) ^ (d - 1)) * (W / rk) ^ (d - 1) := hpk.trans_eq (by ring)
            _ ≤ C_net * (W / rk) ^ (d - 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        · push Not at hrkW
          have h1 := hbp hz hUz hR_pos hW_pos hW_le_cea hW_pos (by linarith only [hW_pos]) A_f
            (fun a ha => (hAf a ha).1) (fun a ha b hb hab => hrkW.le.trans (hsepR a ha b hb hab))
          rw [div_self hW_pos.ne', one_pow, mul_one] at h1
          have h4W : (1 : ℝ) ≤ (4 * (W / rk)) ^ (d - 1) :=
            one_le_pow₀ (by rw [← mul_div_assoc, one_le_div hrk_pos]; linarith only [hrk4W])
          rw [mul_pow] at h4W
          calc (A_f.card : ℝ) ≤ C_bp := h1
            _ ≤ C_bp * ((4 : ℝ) ^ (d - 1) * (W / rk) ^ (d - 1)) := by
                simpa [mul_one] using mul_le_mul_of_nonneg_left h4W hC_bp.le
            _ = (C_bp * (4 : ℝ) ^ (d - 1)) * (W / rk) ^ (d - 1) := by ring
            _ ≤ C_net * (W / rk) ^ (d - 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have hb := hbsh hcfg.hN hp_pos.le hD_cc hDc_cc hrk1 h8rk
        (M_H := C_biv * B * M_φ * rk ^ (-s)) (N_net := C_net * (W / rk) ^ (d - 1))
        (by positivity) (by positivity) hbiv_k.1 hbiv_k.2.1 hbiv_k.2.2.1
        (fun l hl q => by
          have h1 := hbiv_k.2.2.2 l hl q
          refine h1.trans_eq ?_; ring) hnet
      have hd1_c : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hexp : rk ^ (-s) * (W / rk) ^ (d - 1) * rk ^ (2 * ((d : ℝ) - p)) = W ^ ((d : ℝ) - 1) * rk ^ (1 - a_exp) := by
        rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast W (d - 1), ← Real.rpow_natCast rk (d - 1),
          ← Real.rpow_neg hrk_pos.le, hd1_c]
        calc rk ^ (-s) * (W ^ ((d : ℝ) - 1) * rk ^ (-((d : ℝ) - 1))) * rk ^ (2 * ((d : ℝ) - p))
            = W ^ ((d : ℝ) - 1) * (rk ^ (-s) * rk ^ (-((d : ℝ) - 1)) * rk ^ (2 * ((d : ℝ) - p))) := by ring
          _ = W ^ ((d : ℝ) - 1) * rk ^ (-s + -((d : ℝ) - 1) + 2 * ((d : ℝ) - p)) := by rw [← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]
          _ = W ^ ((d : ℝ) - 1) * rk ^ (1 - a_exp) := by congr 2; dsimp only [a_exp]; ring
      have hrk_1a : rk ^ (1 - a_exp) = (2 : ℝ) ^ (1 - a_exp) * ((2 : ℝ) ^ k) ^ (1 - a_exp) := by
        dsimp only [rk]; rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]
      calc |ptsDoubleOn d N N N x x D Dᶜ (H_k k)|
          ≤ C_bsh * C_ball * (C_sc + C_ball) * (C_biv * B * M_φ * rk ^ (-s)) * (C_net * (W / rk) ^ (d - 1)) *
              rk ^ (2 * ((d : ℝ) - p)) := hb
        _ = (C_bsh * C_ball * (C_sc + C_ball) * (C_biv * M_φ) * C_net * B) *
              (rk ^ (-s) * (W / rk) ^ (d - 1) * rk ^ (2 * ((d : ℝ) - p))) := by ring
        _ = (C_bsh * C_ball * (C_sc + C_ball) * (C_biv * M_φ) * C_net * B) *
              (W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ (1 - a_exp) * ((2 : ℝ) ^ k) ^ (1 - a_exp))) := by rw [hexp, hrk_1a]
        _ = C_shell_each * B * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp) := by dsimp only [C_shell_each]; ring
  have hsum_dy : |∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x D Dᶜ (H_k k)| ≤
      C_shell_each * B * energyErr d a_exp W := by
    calc |∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x D Dᶜ (H_k k)|
        ≤ ∑ k ∈ Finset.range K_dy, |ptsDoubleOn d N N N x x D Dᶜ (H_k k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K_dy, C_shell_each * B * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp) :=
          Finset.sum_le_sum hshell_each
      _ = C_shell_each * B * (W ^ ((d : ℝ) - 1) * ∑ k ∈ Finset.range K_dy, ((2 : ℝ) ^ k) ^ (1 - a_exp)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ C_shell_each * B * energyErr d a_exp W := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          unfold energyErr dyadicJ
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [hsplit]
  have hErr_nn : 0 ≤ energyErr d a_exp W := by unfold energyErr; have := dyadicJ_ge_one a_exp W; positivity
  calc |ptsDoubleOn d N N N x x D Dᶜ K_sh + ∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x D Dᶜ (H_k k)|
      ≤ |ptsDoubleOn d N N N x x D Dᶜ K_sh| + |∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x D Dᶜ (H_k k)| :=
        abs_add_le _ _
    _ ≤ (C_sh_tot + C_shell_each) * B * energyErr d a_exp W := by linarith only [hshort_bd_val, hsum_dy]
    _ ≤ C_cr * B * energyErr d a_exp W := by
        dsimp only [C_cr]; nlinarith only [hB, hErr_nn]

/-! ## Section 2: Tangent Identity Stress vs. Local Energy and Trace Part of `(S9)` -/

/-- Comparison between `stressOp W (1_D • tanId R)` and `localEnergy D`. -/
private lemma eaBall_tanId_stress_diff_localEnergy {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hp_hi : p < 1) (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_tl : ℝ, 0 < C_tl ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let D : Set (Amb d) := eaBall d z U R W
        let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
        |stressOp d N x s W (D.indicator (Part4bGeomOps.tanId R)) - localEnergy d N N x D s| ≤
          C_tl * energyErr d a_exp W := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hp_pos : 0 < p := by linarith
  set a_exp : ℝ := 2 * p - ((d : ℝ) - s)
  have ha_pos : 0 < a_exp := by dsimp only [a_exp]; linarith
  obtain ⟨C_ball, hC_ball, hball_cc⟩ := clipped_count_eaBall hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_cr, hC_cr, hcr⟩ := stressOp_eaBall_cross_bound hd hs_gt hsd hp_lo hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_tc, hC_tc, htc⟩ := tanIdCut_bounds (d := d) (2 * m_ord)
  obtain ⟨C_csh, hC_csh, hcsh⟩ := ptsDoubleOn_conv_shell_bound hd m_ord
  obtain ⟨C_rs, hC_rs, hrs⟩ := rieszShellK_iteratedFDeriv_bound (d := d) s (2 * m_ord)
  obtain ⟨C_rs2, hC_rs2, hrs2⟩ := rieszShellK_iteratedFDeriv_bound (d := d) (s - 2) (2 * m_ord)
  obtain ⟨C_rad, hC_rad, hrad⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) (2 * m_ord)
  obtain ⟨C_short, hC_short, hshort_bd⟩ := ptsDoubleOn_short_dominated_bound hd hs_pos hsd hc_sep
  obtain ⟨C_bp, hC_bp, hbp⟩ := eaBall_packing_le hd
  set r0 : ℝ := min (c_sep / 2) 1
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  have hr0_le1 : r0 ≤ 1 := min_le_right _ _
  set vol1 : ℝ := volume.real (Metric.closedBall (0 : Ed d) 1)
  have hvol1 : 0 < vol1 := volume_real_unit_closedBall_ed_pos d
  set C_vol : ℝ := (sphereArea d)⁻¹ * vol1
  set C_card : ℝ := C_bp * (1 / r0) ^ d
  set C_cut_dd : ℝ := C_csh * C_ball * C_ball * C_rs * C_bp * ((2 : ℝ) ^ (-a_exp) + (4 : ℝ) ^ (-a_exp))
  set C_curv_sh : ℝ := C_short * (2 * C_card + C_vol)
  set C_curv_dy : ℝ := C_csh * C_ball * C_ball * ((2 ^ (2 * m_ord) : ℝ) * (C_rad * (4 : ℝ) ^ (2 * m_ord)) * C_rs2) *
    C_bp * (2 : ℝ) ^ (1 - a_exp)
  set C_tl : ℝ := C_cr * C_tc + C_cut_dd + C_curv_sh + C_curv_dy + 1
  refine ⟨C_tl, by have := sphereArea_pos d; positivity,
    fun {N x} hcfg {z} hz {U} hUz {W} hW1 hWR => ?_⟩
  intro R D a_exp'
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith only [hWR, hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
  have hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith only [hWR, hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
  have hW_le_R : W ≤ R := by nlinarith only [hWR, hc'_le8, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
  have hD_cc : HasClippedCount d N N x p m_ord C_ball D := hball_cc hcfg hz hUz hW1 hWR
  have hD_meas : MeasurableSet D := hD_cc.1
  have hD_dist : ∀ y ∈ D, ‖y - R • z‖ ≤ 2 * W := fun y hy => eaBall_dist_le hd hz hUz hR_pos hW_le_cea hy
  have htc_R := htc hR_pos
  have hC_tc_nn : 0 ≤ C_tc := by linarith only [hC_tc]
  have htc_W : ∀ j ≤ 2 * m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j (tanIdCut R) y‖ ≤ C_tc * W ^ (-(j : ℝ)) := fun j hj y =>
    (htc_R.2 j hj y).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hW_pos hW_le_R (neg_nonpos.mpr (Nat.cast_nonneg j))) hC_tc_nn)
  -- Step 1: Split `stressOp W (1_D • tanId R)` into `D × D` + `D × Dᶜ`
  have hA_eq : stressOp d N x s W (D.indicator (Part4bGeomOps.tanId R)) =
      ptsDoubleOn d N N N x x D D (stressKernel s W (tanIdCut R)) +
      ptsDoubleOn d N N N x x D Dᶜ (stressKernel s W (tanIdCut R)) := by
    rw [stressOp_eq_ptsDoubleOn]
    have h1 : ptsDoubleOn d N N N x x Set.univ Set.univ (stressKernel s W (D.indicator (Part4bGeomOps.tanId R))) =
        ptsDoubleOn d N N N x x D Set.univ (stressKernel s W (D.indicator (Part4bGeomOps.tanId R))) := by
      refine ptsDoubleOn_congr_sets hd (Set.subset_univ D) subset_rfl fun y₁ y₂ _ _ _ hK => ?_
      refine ⟨?_, Set.mem_univ _⟩
      by_contra hnot; apply hK
      dsimp only [stressKernel]; rw [Set.indicator_of_notMem hnot, zero_apply, inner_zero_left, mul_zero]
    have h2 : ptsDoubleOn d N N N x x D Set.univ (stressKernel s W (D.indicator (Part4bGeomOps.tanId R))) =
        ptsDoubleOn d N N N x x D Set.univ (stressKernel s W (tanIdCut R)) := by
      refine ptsDoubleOn_congr (fun y₁ y₂ h1' _ _ => ?_) hd
      dsimp only [stressKernel]
      have hy1_n : ‖R • (y₁ : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₁.2, mul_one]
      rw [Set.indicator_of_mem h1', ← tanIdCut_eq_on_sphere hR_pos hy1_n]
    have htc0 : ∀ y : Amb d, ‖tanIdCut R y‖ ≤ C_tc := fun y => by
      have h0 := htc_R.2 0 (Nat.zero_le _) y; simpa [norm_iteratedFDeriv_zero] using h0
    have hi_D := integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hD_meas hD_meas (M := C_tc)
      (stressKernel_measurable s W htc_R.1.continuous.measurable) hC_tc_nn (stressKernel_abs_le hC_tc_nn htc0)
    have hi_Dc := integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hD_meas hD_meas.compl (M := C_tc)
      (stressKernel_measurable s W htc_R.1.continuous.measurable) hC_tc_nn (stressKernel_abs_le hC_tc_nn htc0)
    dsimp only at hi_D hi_Dc
    rw [h1, h2, ← Set.union_compl_self D]
    exact ptsDoubleOn_disjoint_union_right disjoint_compl_right hi_D.1 hi_Dc.1 hi_D.2.2 hi_Dc.2.2
  have hcross_bd : |ptsDoubleOn d N N N x x D Dᶜ (stressKernel s W (tanIdCut R))| ≤
      (C_cr * C_tc) * energyErr d a_exp W := by
    have := hcr hcfg hz hUz hW1 hWR hC_tc_nn htc_R.1 htc_W
    exact this
  -- Step 2: Decompose `stressKernel s W (tanIdCut R) - ‖a - b‖ ^ (-s)` on `D × D`
  let K_r2 : Amb d → Amb d → ℝ := fun a b => rieszShellK s (2 * W) (a - b)
  let K_r4 : Amb d → Amb d → ℝ := fun a b => rieszShellK s (4 * W) (a - b)
  let K_curv_sh : Amb d → Amb d → ℝ := fun a b =>
    (4 * R ^ 2)⁻¹ * stressChi ‖a - b‖ * stressChi (‖a - b‖ / W) * (‖a - b‖ ^ 2 * ‖a - b‖ ^ (-s))
  let K_curv_k : ℕ → Amb d → Amb d → ℝ := fun k a b =>
    (4 * R ^ 2)⁻¹ * stressChi (‖a - b‖ / W) * rieszShellK (s - 2) ((2 : ℝ) ^ (k + 1)) (a - b)
  set K_dy : ℕ := dyadicN W
  have hK_sh_dom : ∀ a b : Amb d, |K_curv_sh a b| ≤ R ^ (-2 : ℝ) * shortRieszK s (a - b) := fun a b => by
    dsimp only [K_curv_sh]
    by_cases hd2 : 2 ≤ ‖a - b‖
    · rw [stressChi_zero_of_two_le hd2, mul_zero, zero_mul, zero_mul, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg hR_pos.le _) (shortRieszK_nonneg s (a - b))
    · push Not at hd2
      dsimp only [shortRieszK]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (stressChi_nonneg _),
        abs_of_nonneg (stressChi_nonneg _), abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hle4 : ‖a - b‖ ^ 2 ≤ 4 := by nlinarith only [hd2, norm_nonneg (a - b)]
      have hR2 : R ^ (-2 : ℝ) = (R ^ 2)⁻¹ := by
        rw [Real.rpow_neg hR_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hR2]
      calc (4 * R ^ 2)⁻¹ * stressChi ‖a - b‖ * stressChi (‖a - b‖ / W) * (‖a - b‖ ^ 2 * ‖a - b‖ ^ (-s))
          ≤ (4 * R ^ 2)⁻¹ * stressChi ‖a - b‖ * 1 * (4 * ‖a - b‖ ^ (-s)) := by
            have h1 := stressChi_le_one (‖a - b‖ / W)
            have h2 : ‖a - b‖ ^ 2 * ‖a - b‖ ^ (-s) ≤ 4 * ‖a - b‖ ^ (-s) :=
              mul_le_mul_of_nonneg_right hle4 (Real.rpow_nonneg (norm_nonneg _) _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) (stressChi_nonneg _)))
              h2 (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
              (mul_nonneg (mul_nonneg (by positivity) (stressChi_nonneg _)) zero_le_one)
        _ = (R ^ 2)⁻¹ * (stressChi ‖a - b‖ * ‖a - b‖ ^ (-s)) := by field_simp [hR_pos.ne']
  have hdd_eq : ptsDoubleOn d N N N x x D D (stressKernel s W (tanIdCut R)) - localEnergy d N N x D s =
      -(ptsDoubleOn d N N N x x D D K_r2 + ptsDoubleOn d N N N x x D D K_r4 +
        ptsDoubleOn d N N N x x D D K_curv_sh +
        ∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x D D (K_curv_k k)) := by
    have htc0 : ∀ y : Amb d, ‖tanIdCut R y‖ ≤ C_tc := fun y => by
      have h0 := htc_R.2 0 (Nat.zero_le _) y; simpa [norm_iteratedFDeriv_zero] using h0
    have hi_st := integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hD_meas hD_meas (M := C_tc)
      (stressKernel_measurable s W htc_R.1.continuous.measurable) hC_tc_nn (stressKernel_abs_le hC_tc_nn htc0)
    have hi_rz := integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hD_meas hD_meas
      (K := fun a b : Amb d => ‖a - b‖ ^ (-s)) (M := 1)
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)) zero_le_one
      (fun a b => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])
    dsimp only at hi_st hi_rz
    rw [localEnergy, ← ptsDoubleOn_sub (K₁ := stressKernel s W (tanIdCut R)) (K₂ := fun a b => ‖a - b‖ ^ (-s))
      (fun i => hi_st.1 (x i)) (fun i => hi_rz.1 (x i))
      (fun j => hi_st.2.1 (x j)) (fun j => hi_rz.2.1 (x j)) hi_st.2.2 hi_rz.2.2]
    have hK_r2_c : Continuous (Function.uncurry K_r2) :=
      (rieszShellK_contDiff (by positivity)).continuous.comp (continuous_fst.sub continuous_snd)
    have hK_r4_c : Continuous (Function.uncurry K_r4) :=
      (rieszShellK_contDiff (by positivity)).continuous.comp (continuous_fst.sub continuous_snd)
    have hK_ck_c : ∀ k ∈ Finset.range K_dy, Continuous (Function.uncurry (K_curv_k k)) := fun k _ => by
      have hdiff : Continuous (fun q : Amb d × Amb d => q.1 - q.2) := continuous_fst.sub continuous_snd
      exact (continuous_const.mul (stressChi_contDiff.continuous.comp ((continuous_norm.comp hdiff).div_const W))).mul
        ((rieszShellK_contDiff (by positivity)).continuous.comp hdiff)
    have hK_sh_meas : Measurable (Function.uncurry K_curv_sh) := by
      have hdiff : Measurable (fun q : Amb d × Amb d => q.1 - q.2) := (continuous_fst.sub continuous_snd).measurable
      have hn : Measurable (fun q : Amb d × Amb d => ‖q.1 - q.2‖) := continuous_norm.measurable.comp hdiff
      exact ((measurable_const.mul (stressChi_contDiff.continuous.measurable.comp hn)).mul
        (stressChi_contDiff.continuous.measurable.comp (hn.div_const W))).mul
        ((hn.pow_const 2).mul (hn.pow_const (-s)))
    have hi_r2 := integrable_cont_prod_sigma (N := N) hD_meas hD_meas hK_r2_c
    have hi_r4 := integrable_cont_prod_sigma (N := N) hD_meas hD_meas hK_r4_c
    have hi_sh := integrable_riesz_prod_sigma (N := N) (K := K_curv_sh) (M := R ^ (-2 : ℝ)) hd hcfg.hN hsd hD_meas hD_meas
      hK_sh_meas (by positivity)
      (fun a b => (hK_sh_dom a b).trans (mul_le_mul_of_nonneg_left (shortRieszK_le s (a - b)) (by positivity)))
    have hsum_c : Continuous (Function.uncurry fun a b => ∑ k ∈ Finset.range K_dy, K_curv_k k a b) := by
      have heq : (Function.uncurry fun a b => ∑ k ∈ Finset.range K_dy, K_curv_k k a b) =
          fun q => ∑ k ∈ Finset.range K_dy, Function.uncurry (K_curv_k k) q := rfl
      rw [heq]; exact continuous_finsetSum _ hK_ck_c
    have hi_sum := integrable_cont_prod_sigma (N := N) hD_meas hD_meas hsum_c
    dsimp only at hi_r2 hi_r4 hi_sh hi_sum
    have hcongr_dd : ptsDoubleOn d N N N x x D D (fun a b => stressKernel s W (tanIdCut R) a b - ‖a - b‖ ^ (-s)) =
        ptsDoubleOn d N N N x x D D (fun a b => (-1 : ℝ) * (((K_r2 a b + K_r4 a b) + K_curv_sh a b) +
          ∑ k ∈ Finset.range K_dy, K_curv_k k a b)) := by
      refine ptsDoubleOn_congr (fun y₁ y₂ hy₁ hy₂ hne => ?_) hd
      have h1n : ‖R • (y₁ : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₁.2, mul_one]
      have h2n : ‖R • (y₂ : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₂.2, mul_one]
      have hab : R • (y₁ : Amb d) ≠ R • (y₂ : Amb d) := fun h => hne (Subtype.ext (smul_right_injective (Amb d) hR_pos.ne' h))
      have hpos : 0 < ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      have h4W : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 4 * W := by
        have htri := norm_add_le (R • (y₁ : Amb d) - R • z) (R • z - R • (y₂ : Amb d))
        rw [norm_sub_rev (R • z)] at htri; simp only [sub_add_sub_cancel] at htri
        linarith only [htri, hD_dist _ hy₁, hD_dist _ hy₂]
      have h1_4W : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (4 * W)) = 1 :=
        stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr h4W)
      have hsb_eq : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W) - 1 =
          -(shellBump (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 * W)) +
            shellBump (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (4 * W))) := by
        rw [← h1_4W]; dsimp only [shellBump]
        have h2a : 2 * (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 * W)) = ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W := by
          field_simp [hW_pos.ne']
        have h2b : 2 * (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (4 * W)) = ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 * W) := by
          field_simp [hW_pos.ne']; ring
        rw [h2a, h2b]; ring
      have htel : stressChi ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ +
          ∑ k ∈ Finset.range K_dy, shellBump (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 : ℝ) ^ (k + 1)) = 1 := by
        have h1' := shellBump_telescoping ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ K_dy
        have h2' : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 : ℝ) ^ K_dy) = 1 :=
          stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (h4W.trans (dyadicN_ge hW1)))
        linarith only [h1', h2']
      have hpow2 : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2 * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s) =
          ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (2 - s) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hpos]; simp [sub_eq_add_neg]
      have hquad := eaBall_tanId_quad_form (s := s) hR_pos h1n h2n hab
      dsimp only [stressKernel, K_r2, K_r4, K_curv_sh, K_curv_k, rieszShellK]
      rw [tanIdCut_eq_on_sphere hR_pos h1n, mul_assoc, hquad, hpow2]
      have hneg_exp : -(s - 2) = 2 - s := by ring
      simp_rw [hneg_exp]
      have hcurv_sum : (4 * R ^ 2)⁻¹ * stressChi ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ *
            stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W) * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (2 - s) +
          ∑ k ∈ Finset.range K_dy, (4 * R ^ 2)⁻¹ * stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W) *
            (shellBump (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 : ℝ) ^ (k + 1)) * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (2 - s)) =
          stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W) * ((4 * R ^ 2)⁻¹ * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (2 - s)) := by
        have hfact : ∀ k : ℕ, (4 * R ^ 2)⁻¹ * stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W) *
              (shellBump (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 : ℝ) ^ (k + 1)) * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (2 - s)) =
            shellBump (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 : ℝ) ^ (k + 1)) *
              (stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W) * ((4 * R ^ 2)⁻¹ * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (2 - s))) :=
          fun _ => by ring
        simp_rw [hfact]; rw [← Finset.sum_mul]
        calc _ = (stressChi ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ +
              ∑ k ∈ Finset.range K_dy, shellBump (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 : ℝ) ^ (k + 1))) *
              (stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W) * ((4 * R ^ 2)⁻¹ * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (2 - s))) := by ring
          _ = _ := by rw [htel, one_mul]
      have hcut_eq : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W) * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s) -
            ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s) =
          -(shellBump (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 * W)) * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s) +
            shellBump (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (4 * W)) * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s)) := by
        calc _ = (stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W) - 1) * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s) := by ring
          _ = _ := by rw [hsb_eq]; ring
      linarith only [hcurv_sum, hcut_eq]
    rw [hcongr_dd, ptsDoubleOn_smul (-1 : ℝ)]
    have hi_r24_1 : ∀ i : Fin N, Integrable (fun y : S d => D.indicator (fun b => K_r2 (R • (x i : Amb d)) b + K_r4 (R • (x i : Amb d)) b) (R • (y : Amb d))) (sigma d) :=
      fun i => ((hi_r2.1 (x i)).add (hi_r4.1 (x i))).congr (Eventually.of_forall fun y => by
        simp only [Pi.add_apply]; change D.indicator (K_r2 (R • (x i : Amb d))) (R • (y : Amb d)) + D.indicator (K_r4 (R • (x i : Amb d))) (R • (y : Amb d)) = _
        by_cases hy : R • (y : Amb d) ∈ D <;> simp [hy])
    have hi_r24_2 : ∀ j : Fin N, Integrable (fun y : S d => D.indicator (fun a => K_r2 a (R • (x j : Amb d)) + K_r4 a (R • (x j : Amb d))) (R • (y : Amb d))) (sigma d) :=
      fun j => ((hi_r2.2.1 (x j)).add (hi_r4.2.1 (x j))).congr (Eventually.of_forall fun y => by
        simp only [Pi.add_apply]; change D.indicator (fun a => K_r2 a (R • (x j : Amb d))) (R • (y : Amb d)) + D.indicator (fun a => K_r4 a (R • (x j : Amb d))) (R • (y : Amb d)) = _
        by_cases hy : R • (y : Amb d) ∈ D <;> simp [hy])
    have hi_r24_p : Integrable (fun p : S d × S d => D.indicator (fun a => D.indicator (fun b => K_r2 a b + K_r4 a b) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) :=
      (hi_r2.2.2.add hi_r4.2.2).congr (Eventually.of_forall fun p => by
        simp only [Pi.add_apply]; change D.indicator (fun a => D.indicator (K_r2 a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)) + D.indicator (fun a => D.indicator (K_r4 a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)) = _
        by_cases h1 : R • (p.1 : Amb d) ∈ D <;> by_cases h2 : R • (p.2 : Amb d) ∈ D <;> simp [h1, h2])
    have hi_r24s_1 : ∀ i : Fin N, Integrable (fun y : S d => D.indicator (fun b => (K_r2 (R • (x i : Amb d)) b + K_r4 (R • (x i : Amb d)) b) + K_curv_sh (R • (x i : Amb d)) b) (R • (y : Amb d))) (sigma d) :=
      fun i => ((hi_r24_1 i).add (hi_sh.1 (x i))).congr (Eventually.of_forall fun y => by
        simp only [Pi.add_apply]; change D.indicator (fun b => K_r2 (R • (x i : Amb d)) b + K_r4 (R • (x i : Amb d)) b) (R • (y : Amb d)) + D.indicator (K_curv_sh (R • (x i : Amb d))) (R • (y : Amb d)) = _
        by_cases hy : R • (y : Amb d) ∈ D <;> simp [hy])
    have hi_r24s_2 : ∀ j : Fin N, Integrable (fun y : S d => D.indicator (fun a => (K_r2 a (R • (x j : Amb d)) + K_r4 a (R • (x j : Amb d))) + K_curv_sh a (R • (x j : Amb d))) (R • (y : Amb d))) (sigma d) :=
      fun j => ((hi_r24_2 j).add (hi_sh.2.1 (x j))).congr (Eventually.of_forall fun y => by
        simp only [Pi.add_apply]; change D.indicator (fun a => K_r2 a (R • (x j : Amb d)) + K_r4 a (R • (x j : Amb d))) (R • (y : Amb d)) + D.indicator (fun a => K_curv_sh a (R • (x j : Amb d))) (R • (y : Amb d)) = _
        by_cases hy : R • (y : Amb d) ∈ D <;> simp [hy])
    have hi_r24s_p : Integrable (fun p : S d × S d => D.indicator (fun a => D.indicator (fun b => (K_r2 a b + K_r4 a b) + K_curv_sh a b) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) :=
      (hi_r24_p.add hi_sh.2.2).congr (Eventually.of_forall fun p => by
        simp only [Pi.add_apply]; change D.indicator (fun a => D.indicator (fun b => K_r2 a b + K_r4 a b) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)) + D.indicator (fun a => D.indicator (K_curv_sh a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)) = _
        by_cases h1 : R • (p.1 : Amb d) ∈ D <;> by_cases h2 : R • (p.2 : Amb d) ∈ D <;> simp [h1, h2])
    rw [ptsDoubleOn_add (K₁ := fun a b => (K_r2 a b + K_r4 a b) + K_curv_sh a b)
          (K₂ := fun a b => ∑ k ∈ Finset.range K_dy, K_curv_k k a b)
          hi_r24s_1 (fun i => hi_sum.1 (x i)) hi_r24s_2 (fun j => hi_sum.2.1 (x j)) hi_r24s_p hi_sum.2.2,
        ptsDoubleOn_add (K₁ := fun a b => K_r2 a b + K_r4 a b) (K₂ := K_curv_sh)
          hi_r24_1 (fun i => hi_sh.1 (x i)) hi_r24_2 (fun j => hi_sh.2.1 (x j)) hi_r24_p hi_sh.2.2,
        ptsDoubleOn_add (K₁ := K_r2) (K₂ := K_r4)
          (fun i => hi_r2.1 (x i)) (fun i => hi_r4.1 (x i))
          (fun j => hi_r2.2.1 (x j)) (fun j => hi_r4.2.1 (x j)) hi_r2.2.2 hi_r4.2.2,
        ptsDoubleOn_finset_sum_cont hD_meas hD_meas (Finset.range K_dy) K_curv_k hK_ck_c]
    ring
  -- Step 3: Bound `K_r2` and `K_r4` via `ptsDoubleOn_conv_shell_bound`
  have hbound_rW : ∀ {c : ℝ}, 1 ≤ c → c ≤ 4 →
      |ptsDoubleOn d N N N x x D D (fun a b => rieszShellK s (c * W) (a - b))| ≤
        C_csh * C_ball * C_ball * C_rs * C_bp * c ^ (-a_exp) * energyErr d a_exp W := fun {c} hc1 hc4 => by
    have hc_pos : 0 < c := by linarith
    have hr_pos : 0 < c * W := mul_pos hc_pos hW_pos
    have hr1 : 1 ≤ c * W := one_le_mul_of_one_le_of_one_le hc1 hW1
    have h8r : 8 * (c * W) ≤ 3 * R := by
      have hWR' : W ≤ (1 / 256) * R := by
        have h0 : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R := hWR
        nlinarith only [h0, hc'_le8, hR_pos]
      nlinarith only [hc4, hWR', hW_pos]
    have hnet : ∀ A_f : Finset (S d),
        (∀ a ∈ A_f, a ∈ {y : S d | R • (y : Amb d) ∈ D ∧ ∃ y₂ : S d, R • (y₂ : Amb d) ∈ D ∧
          ‖R • (y : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * (c * W)}) →
        (∀ a ∈ A_f, ∀ b ∈ A_f, a ≠ b → (c * W) / R ≤ ‖(a : Amb d) - (b : Amb d)‖) →
        (A_f.card : ℝ) ≤ C_bp * (W / (c * W)) ^ d := fun A_f hAf hsepA => by
      have hsepR : ∀ a ∈ A_f, ∀ b ∈ A_f, a ≠ b → c * W ≤ ‖R • (a : Amb d) - R • (b : Amb d)‖ := fun a ha b hb hab => by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
        exact ((div_le_iff₀ hR_pos).mp (hsepA a ha b hb hab)).trans_eq (mul_comm _ _)
      exact hbp hz hUz hR_pos hW_pos hW_le_cea hr_pos (by nlinarith only [hc4, hW_pos]) A_f (fun a ha => (hAf a ha).1) hsepR
    have hb := hcsh hcfg.hN hp_pos.le hD_cc hD_cc hr1 h8r
      (M_H := C_rs * (c * W) ^ (-s)) (N_net := C_bp * (W / (c * W)) ^ d) (by positivity) (by positivity)
      ((rieszShellK_contDiff hr_pos).of_le (WithTop.coe_le_coe.mpr le_top)) (rieszShellK_zero s (c * W))
      (fun w hw => rieszShellK_supp hr_pos (Or.inr hw.le))
      (fun j hj w => hrs hr_pos j hj w) hnet
    have hexp : (c * W) ^ (-s) * (W / (c * W)) ^ d * (c * W) ^ (2 * ((d : ℝ) - p)) =
        c ^ (-a_exp) * W ^ ((d : ℝ) - a_exp) := by
      have hdiv : W / (c * W) = c⁻¹ := by field_simp [hW_pos.ne', hc_pos.ne']
      rw [hdiv, inv_pow, ← Real.rpow_natCast c d, ← Real.rpow_neg hc_pos.le,
        Real.mul_rpow hc_pos.le hW_pos.le, Real.mul_rpow hc_pos.le hW_pos.le]
      calc c ^ (-s) * W ^ (-s) * c ^ (-(d : ℝ)) * (c ^ (2 * ((d : ℝ) - p)) * W ^ (2 * ((d : ℝ) - p)))
          = (c ^ (-s) * c ^ (-(d : ℝ)) * c ^ (2 * ((d : ℝ) - p))) * (W ^ (-s) * W ^ (2 * ((d : ℝ) - p))) := by ring
        _ = c ^ (-s + -(d : ℝ) + 2 * ((d : ℝ) - p)) * W ^ (-s + 2 * ((d : ℝ) - p)) := by
            rw [← Real.rpow_add hc_pos, ← Real.rpow_add hc_pos, ← Real.rpow_add hW_pos]
        _ = c ^ (-a_exp) * W ^ ((d : ℝ) - a_exp) := by
            congr 2 <;> (dsimp only [a_exp]; ring)
    calc |ptsDoubleOn d N N N x x D D (fun a b => rieszShellK s (c * W) (a - b))|
        ≤ C_csh * C_ball * C_ball * C_rs * C_bp * ((c * W) ^ (-s) * (W / (c * W)) ^ d * (c * W) ^ (2 * ((d : ℝ) - p))) :=
          hb.trans_eq (by ring)
      _ = C_csh * C_ball * C_ball * C_rs * C_bp * c ^ (-a_exp) * W ^ ((d : ℝ) - a_exp) := by rw [hexp]; ring
      _ ≤ C_csh * C_ball * C_ball * C_rs * C_bp * c ^ (-a_exp) * energyErr d a_exp W :=
          mul_le_mul_of_nonneg_left (rpow_sub_a_le_energyErr hW1) (by positivity)
  have hr2_bd := hbound_rW (c := 2) (by norm_num) (by norm_num)
  have hr4_bd := hbound_rW (c := 4) (by norm_num) (by norm_num)
  -- Step 4: Bound `K_curv_sh` via `ptsDoubleOn_short_dominated_bound`
  have hcurv_sh_bd : |ptsDoubleOn d N N N x x D D K_curv_sh| ≤ C_curv_sh * energyErr d a_exp W := by
    have hsep_all : ∀ i j : Fin N, i ≠ j → c_sep ≤ ‖R • (x i : Amb d) - R • (x j : Amb d)‖ := fun i j hij =>
      sep_rescaled hcfg hij
    have hinj_x : Function.Injective x := fun i j hij => by
      by_contra hne; have hs := hsep_all i j hne; rw [hij, sub_self, norm_zero] at hs; linarith only [hs, hc_sep]
    have hcard_D : ((Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D)).card : ℝ) ≤ C_card * W ^ d := by
      let I_f := Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D)
      let A_S : Finset (S d) := I_f.image x
      rw [show I_f.card = A_S.card from (Finset.card_image_of_injective I_f hinj_x).symm]
      have hpk := hbp hz hUz hR_pos hW_pos hW_le_cea hr0_pos (by linarith only [hW1, hr0_le1]) A_S
        (fun a ha => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; exact (Finset.mem_filter.mp hi).2)
        (fun a ha b hb hab => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
          exact (by linarith only [min_le_left (c_sep / 2) 1, hc_sep] : r0 ≤ c_sep).trans (hsep_all i j (fun h => hab (by rw [h]))))
      refine hpk.trans_eq ?_; dsimp only [C_card]; rw [div_eq_mul_inv, mul_pow, one_div]; ring
    have hvol_D : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ D} ≤ C_vol * W ^ d := by
      dsimp only [C_vol, vol1]
      exact le_of_eq (eaBall_N_sigma_real hd hcfg.hN hz hUz hW_pos.le hW_lt_cea)
    have hs := hshort_bd hcfg.hN hD_meas hD_meas (M₁ := C_card * W ^ d) (M₂ := C_card * W ^ d)
      (V₁ := C_vol * W ^ d) (M_sh := R ^ (-2 : ℝ))
      (by positivity) (by positivity) (by have := sphereArea_pos d; positivity) (by positivity) (K_sh := K_curv_sh)
      (fun y₁ y₂ _ _ _ => hK_sh_dom _ _)
      (fun i j hij _ _ => hsep_all i j hij) (fun i j hij _ _ => hsep_all i j hij)
      (fun i j hne _ _ => hsep_all i j (fun h => hne (by rw [h]))) hcard_D hcard_D hvol_D
    have hR2W : R ^ (-2 : ℝ) * W ^ d ≤ energyErr d a_exp W := by
      have h1 : R ^ (-2 : ℝ) ≤ W ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos hW_pos hW_le_R (by norm_num)
      have h2 : W ^ (-2 : ℝ) * W ^ d = W ^ ((d : ℝ) - 2) := by
        rw [← Real.rpow_natCast W d, ← Real.rpow_add hW_pos]; congr 1; ring
      have h3 : W ^ ((d : ℝ) - 2) ≤ W ^ ((d : ℝ) - 1) := Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
      have h4 : W ^ ((d : ℝ) - 1) ≤ energyErr d a_exp W := by
        unfold energyErr; exact le_mul_of_one_le_right (by positivity) (dyadicJ_ge_one a_exp W)
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by rw [h2]; exact h3.trans h4)
    calc |ptsDoubleOn d N N N x x D D K_curv_sh|
        ≤ C_curv_sh * (R ^ (-2 : ℝ) * W ^ d) := hs.trans_eq (by dsimp only [C_curv_sh]; ring)
      _ ≤ C_curv_sh * energyErr d a_exp W := mul_le_mul_of_nonneg_left hR2W (by have := sphereArea_pos d; positivity)
  -- Step 5: Bound `∑ k < K_dy, K_curv_k k` via `ptsDoubleOn_conv_shell_bound`
  have hcurv_dy_bd : |∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x D D (K_curv_k k)| ≤
      C_curv_dy * energyErr d a_exp W := by
    have hcurv_each : ∀ k ∈ Finset.range K_dy,
        |ptsDoubleOn d N N N x x D D (K_curv_k k)| ≤
          C_curv_dy * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp) := fun k _ => by
      set rk : ℝ := (2 : ℝ) ^ (k + 1)
      have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
      have hrk_pos : 0 < rk := by positivity
      by_cases hrk4W : 4 * W ≤ rk
      · have h0 : ptsDoubleOn d N N N x x D D (K_curv_k k) = 0 := by
          rw [ptsDoubleOn_congr (K₂ := fun _ _ => 0) (fun y₁ y₂ _ _ _ => ?_) hd]
          · simp [ptsDoubleOn]
          · by_cases hd2 : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ rk / 2
            · dsimp only [K_curv_k]; rw [rieszShellK_supp hrk_pos (Or.inl hd2), mul_zero]
            · push Not at hd2
              dsimp only [K_curv_k]
              rw [stressChi_zero_of_two_le (by rw [le_div_iff₀ hW_pos]; linarith only [hd2, hrk4W]), mul_zero, zero_mul]
        rw [h0, abs_zero]; positivity
      · push Not at hrk4W
        have h8rk : 8 * rk ≤ 3 * R := by nlinarith only [hrk4W, hWR, hc'_le8, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
        let H_c : Amb d → ℝ := fun w => (4 * R ^ 2)⁻¹ * stressChi (‖w‖ / W) * rieszShellK (s - 2) rk w
        have hφ_cd : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) (fun w : Amb d => stressChi (‖w‖ / W)) := by
          have heq : (fun w : Amb d => stressChi (‖w‖ / W)) = fun w => stressChi (‖w - (0 : Amb d)‖ / W) := funext fun w => by simp
          rw [heq]; exact (radial_cutoff_contDiff (0 : Amb d) W).of_le (WithTop.coe_le_coe.mpr le_top)
        have hφ_bd : ∀ l ≤ 2 * m_ord, ∀ w : Amb d,
            ‖iteratedFDeriv ℝ l (fun v : Amb d => stressChi (‖v‖ / W)) w‖ ≤ (C_rad * (4 : ℝ) ^ (2 * m_ord)) * rk ^ (-(l : ℝ)) := fun l hl w => by
          have heq : (fun v : Amb d => stressChi (‖v‖ / W)) = fun v => stressChi (‖v - (0 : Amb d)‖ / W) := funext fun v => by simp
          rw [heq]
          have h1 := hrad (0 : Amb d) W hW_pos l hl w
          have h4' : W ^ (-(l : ℝ)) ≤ (rk / 4) ^ (-(l : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hrk4W]) (neg_nonpos.mpr (Nat.cast_nonneg l))
          have hdiv : (rk / 4) ^ (-(l : ℝ)) = (4 : ℝ) ^ l * rk ^ (-(l : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hrk_pos.le (by positivity),
              show (4⁻¹ : ℝ) ^ (-(l : ℝ)) = (4 : ℝ) ^ l by
                rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv, Real.rpow_natCast], mul_comm]
          have h4le : (4 : ℝ) ^ l ≤ (4 : ℝ) ^ (2 * m_ord) := pow_le_pow_right₀ (by norm_num) hl
          calc ‖iteratedFDeriv ℝ l (fun v : Amb d => stressChi (‖v - (0 : Amb d)‖ / W)) w‖
              ≤ C_rad * W ^ (-(l : ℝ)) := h1
            _ ≤ C_rad * ((4 : ℝ) ^ (2 * m_ord) * rk ^ (-(l : ℝ))) :=
                mul_le_mul_of_nonneg_left (h4'.trans (hdiv.le.trans (mul_le_mul_of_nonneg_right h4le (by positivity)))) (by linarith only [hC_rad])
            _ = (C_rad * (4 : ℝ) ^ (2 * m_ord)) * rk ^ (-(l : ℝ)) := by ring
        have hHc_cd : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) H_c :=
          (contDiff_const.mul hφ_cd).mul ((rieszShellK_contDiff (d := d) (s := s - 2) hrk_pos).of_le (WithTop.coe_le_coe.mpr le_top))
        have hHc_bd : ∀ l ≤ 2 * m_ord, ∀ w : Amb d,
            ‖iteratedFDeriv ℝ l H_c w‖ ≤
              ((4 * R ^ 2)⁻¹ * ((2 ^ (2 * m_ord) : ℝ) * (C_rad * (4 : ℝ) ^ (2 * m_ord)) * C_rs2 * rk ^ (2 - s))) *
                rk ^ (-(l : ℝ)) := fun l hl w => by
          have heq : H_c = fun v => (4 * R ^ 2)⁻¹ • (stressChi (‖v‖ / W) • rieszShellK (s - 2) rk v) := by
            ext v; simp [H_c, smul_eq_mul, mul_assoc]
          rw [heq, iteratedFDeriv_const_smul_apply' (by
            exact (hφ_cd.smul ((rieszShellK_contDiff (d := d) (s := s - 2) hrk_pos).of_le (WithTop.coe_le_coe.mpr le_top))).contDiffAt.of_le (by exact_mod_cast hl)),
            norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hsm := norm_iteratedFDeriv_smul_rescaled (Bf := C_rad * (4 : ℝ) ^ (2 * m_ord)) (Bg := C_rs2 * rk ^ (2 - s))
            hrk_pos (by positivity) (by positivity)
            hφ_cd ((rieszShellK_contDiff (d := d) (s := s - 2) hrk_pos).of_le (WithTop.coe_le_coe.mpr le_top))
            hφ_bd (fun j hj v => by
              have h1 := hrs2 hrk_pos j hj v
              rw [show -(s - 2) = 2 - s by ring] at h1; exact h1) hl w
          exact (mul_le_mul_of_nonneg_left hsm (by positivity)).trans_eq (by ring)
        have hnet : ∀ A_f : Finset (S d),
            (∀ a ∈ A_f, a ∈ {y : S d | R • (y : Amb d) ∈ D ∧ ∃ y₂ : S d, R • (y₂ : Amb d) ∈ D ∧
              ‖R • (y : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * rk}) →
            (∀ a ∈ A_f, ∀ b ∈ A_f, a ≠ b → rk / R ≤ ‖(a : Amb d) - (b : Amb d)‖) →
            (A_f.card : ℝ) ≤ C_bp * (W / rk) ^ d := fun A_f hAf hsepA => by
          have hsepR : ∀ a ∈ A_f, ∀ b ∈ A_f, a ≠ b → rk ≤ ‖R • (a : Amb d) - R • (b : Amb d)‖ := fun a ha b hb hab => by
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
            exact ((div_le_iff₀ hR_pos).mp (hsepA a ha b hb hab)).trans_eq (mul_comm _ _)
          exact hbp hz hUz hR_pos hW_pos hW_le_cea hrk_pos hrk4W.le A_f (fun a ha => (hAf a ha).1) hsepR
        have hb := hcsh hcfg.hN hp_pos.le hD_cc hD_cc hrk1 h8rk
          (M_H := (4 * R ^ 2)⁻¹ * ((2 ^ (2 * m_ord) : ℝ) * (C_rad * (4 : ℝ) ^ (2 * m_ord)) * C_rs2 * rk ^ (2 - s)))
          (N_net := C_bp * (W / rk) ^ d) (by positivity) (by positivity)
          hHc_cd (by simp [H_c, rieszShellK_zero]) (fun w hw => by simp [H_c, rieszShellK_supp hrk_pos (Or.inr hw.le)])
          hHc_bd hnet
        have hpow_tot : (4 * R ^ 2)⁻¹ * rk ^ (2 - s) * (W / rk) ^ d * rk ^ (2 * ((d : ℝ) - p)) ≤
            W ^ ((d : ℝ) - 1) * rk ^ (1 - a_exp) := by
          have h1 : (4 * R ^ 2)⁻¹ ≤ (4 * W ^ 2)⁻¹ := by
            refine inv_anti₀ (by positivity) (by nlinarith only [hW_le_R, hW_pos, hR_pos])
          have h2 : rk ^ (2 - s) * (W / rk) ^ d * rk ^ (2 * ((d : ℝ) - p)) = W ^ d * rk ^ (2 - a_exp) := by
            rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast rk d, ← Real.rpow_neg hrk_pos.le]
            calc rk ^ (2 - s) * (W ^ d * rk ^ (-(d : ℝ))) * rk ^ (2 * ((d : ℝ) - p))
                = W ^ d * (rk ^ (2 - s) * rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p))) := by ring
              _ = W ^ d * rk ^ ((2 - s) + -(d : ℝ) + 2 * ((d : ℝ) - p)) := by rw [← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]
              _ = W ^ d * rk ^ (2 - a_exp) := by congr 2; dsimp only [a_exp]; ring
          have h3 : (4 * W ^ 2)⁻¹ * (W ^ d * rk ^ (2 - a_exp)) = (rk / (4 * W)) * (W ^ ((d : ℝ) - 1) * rk ^ (1 - a_exp)) := by
            have hWd : W ^ d = W * W ^ ((d : ℝ) - 1) := by
              rw [← Real.rpow_natCast W d, show W * W ^ ((d : ℝ) - 1) = W ^ (1 : ℝ) * W ^ ((d : ℝ) - 1) by rw [Real.rpow_one],
                ← Real.rpow_add hW_pos]; congr 1; ring
            have hrk2 : rk ^ (2 - a_exp) = rk * rk ^ (1 - a_exp) := by
              rw [show rk * rk ^ (1 - a_exp) = rk ^ (1 : ℝ) * rk ^ (1 - a_exp) by rw [Real.rpow_one],
                ← Real.rpow_add hrk_pos]; congr 1; ring
            rw [hWd, hrk2]; field_simp [hW_pos.ne']
          have hrat : rk / (4 * W) ≤ 1 := (div_le_one (by positivity)).mpr hrk4W.le
          calc (4 * R ^ 2)⁻¹ * rk ^ (2 - s) * (W / rk) ^ d * rk ^ (2 * ((d : ℝ) - p))
              = (4 * R ^ 2)⁻¹ * (rk ^ (2 - s) * (W / rk) ^ d * rk ^ (2 * ((d : ℝ) - p))) := by ring
            _ ≤ (4 * W ^ 2)⁻¹ * (W ^ d * rk ^ (2 - a_exp)) := by rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (rk / (4 * W)) * (W ^ ((d : ℝ) - 1) * rk ^ (1 - a_exp)) := h3
            _ ≤ 1 * (W ^ ((d : ℝ) - 1) * rk ^ (1 - a_exp)) := mul_le_mul_of_nonneg_right hrat (by positivity)
            _ = W ^ ((d : ℝ) - 1) * rk ^ (1 - a_exp) := one_mul _
        have hrk_1a : rk ^ (1 - a_exp) = (2 : ℝ) ^ (1 - a_exp) * ((2 : ℝ) ^ k) ^ (1 - a_exp) := by
          dsimp only [rk]; rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]
        calc |ptsDoubleOn d N N N x x D D (K_curv_k k)|
            ≤ (C_csh * C_ball * C_ball * ((2 ^ (2 * m_ord) : ℝ) * (C_rad * (4 : ℝ) ^ (2 * m_ord)) * C_rs2) * C_bp) *
                ((4 * R ^ 2)⁻¹ * rk ^ (2 - s) * (W / rk) ^ d * rk ^ (2 * ((d : ℝ) - p))) := hb.trans_eq (by ring)
          _ ≤ (C_csh * C_ball * C_ball * ((2 ^ (2 * m_ord) : ℝ) * (C_rad * (4 : ℝ) ^ (2 * m_ord)) * C_rs2) * C_bp) *
                (W ^ ((d : ℝ) - 1) * rk ^ (1 - a_exp)) := mul_le_mul_of_nonneg_left hpow_tot (by positivity)
          _ = C_curv_dy * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp) := by rw [hrk_1a]; dsimp only [C_curv_dy]; ring
    calc |∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x D D (K_curv_k k)|
        ≤ ∑ k ∈ Finset.range K_dy, |ptsDoubleOn d N N N x x D D (K_curv_k k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K_dy, C_curv_dy * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp) := Finset.sum_le_sum hcurv_each
      _ = C_curv_dy * (W ^ ((d : ℝ) - 1) * ∑ k ∈ Finset.range K_dy, ((2 : ℝ) ^ k) ^ (1 - a_exp)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ C_curv_dy * energyErr d a_exp W := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          unfold energyErr dyadicJ; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- Step 6: Combine all bounds
  have hErr_nn : 0 ≤ energyErr d a_exp W := by unfold energyErr; have := dyadicJ_ge_one a_exp W; positivity
  have hdd_bd : |ptsDoubleOn d N N N x x D D (stressKernel s W (tanIdCut R)) - localEnergy d N N x D s| ≤
      (C_cut_dd + C_curv_sh + C_curv_dy) * energyErr d a_exp W := by
    rw [hdd_eq, abs_neg]
    calc |ptsDoubleOn d N N N x x D D K_r2 + ptsDoubleOn d N N N x x D D K_r4 +
            ptsDoubleOn d N N N x x D D K_curv_sh + ∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x D D (K_curv_k k)|
        ≤ |ptsDoubleOn d N N N x x D D K_r2| + |ptsDoubleOn d N N N x x D D K_r4| +
          |ptsDoubleOn d N N N x x D D K_curv_sh| + |∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x D D (K_curv_k k)| := by
          have h1 := abs_add_le (ptsDoubleOn d N N N x x D D K_r2 + ptsDoubleOn d N N N x x D D K_r4 + ptsDoubleOn d N N N x x D D K_curv_sh)
            (∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x D D (K_curv_k k))
          have h2 := abs_add_le (ptsDoubleOn d N N N x x D D K_r2 + ptsDoubleOn d N N N x x D D K_r4)
            (ptsDoubleOn d N N N x x D D K_curv_sh)
          have h3 := abs_add_le (ptsDoubleOn d N N N x x D D K_r2) (ptsDoubleOn d N N N x x D D K_r4)
          linarith only [h1, h2, h3]
      _ ≤ (C_cut_dd + C_curv_sh + C_curv_dy) * energyErr d a_exp W := by
          dsimp only [C_cut_dd]; linarith only [hr2_bd, hr4_bd, hcurv_sh_bd, hcurv_dy_bd]
  have hsplit_eq : stressOp d N x s W (D.indicator (Part4bGeomOps.tanId R)) - localEnergy d N N x D s =
      (ptsDoubleOn d N N N x x D D (stressKernel s W (tanIdCut R)) - localEnergy d N N x D s) +
      ptsDoubleOn d N N N x x D Dᶜ (stressKernel s W (tanIdCut R)) := by rw [hA_eq]; ring
  rw [hsplit_eq]
  calc |(ptsDoubleOn d N N N x x D D (stressKernel s W (tanIdCut R)) - localEnergy d N N x D s) +
          ptsDoubleOn d N N N x x D Dᶜ (stressKernel s W (tanIdCut R))|
      ≤ |ptsDoubleOn d N N N x x D D (stressKernel s W (tanIdCut R)) - localEnergy d N N x D s| +
        |ptsDoubleOn d N N N x x D Dᶜ (stressKernel s W (tanIdCut R))| := abs_add_le _ _
    _ ≤ (C_cr * C_tc + C_cut_dd + C_curv_sh + C_curv_dy) * energyErr d a_exp W := by linarith only [hdd_bd, hcross_bd]
    _ ≤ C_tl * energyErr d a_exp W := by dsimp only [C_tl]; nlinarith only [hErr_nn]

/-- Helper for the `I₃` and `I₄` Fubini pieces of `sphere_avg_eaBall_tanId_stressOp`. -/
private lemma sphere_avg_cap_I3_I4 {d N : ℕ} (R s W v_W : ℝ) (x : Fin N → S d)
    (cap : S d → Set (Amb d))
    (hmeas_cap_pair : MeasurableSet {p : S d × S d | R • (p.2 : Amb d) ∈ cap p.1})
    (hmeas_cap_z : ∀ y : S d, MeasurableSet {z : S d | R • (y : Amb d) ∈ cap z})
    (hv_cap : ∀ y : S d, (sigma d).real {z : S d | R • (y : Amb d) ∈ cap z} = v_W)
    (Kc : Amb d → Amb d → ℝ)
    (hKc_meas : Measurable (Function.uncurry Kc))
    (hK_eq_Kc : ∀ y₁ y₂ : S d,
      stressKernel s W (Part4bGeomOps.tanId R) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
        Kc (R • (y₁ : Amb d)) (R • (y₂ : Amb d)))
    (hker_ind : ∀ (z y₁ y₂ : S d),
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
        (if R • (y₁ : Amb d) ∈ cap z then 1 else 0) * Kc (R • (y₁ : Amb d)) (R • (y₂ : Amb d)))
    (hi_snd : ∀ y₂ : S d, Integrable (fun y₁ : S d => Kc (R • (y₁ : Amb d)) (R • (y₂ : Amb d))) (sigma d))
    (hi_prod : Integrable (fun p : S d × S d => Kc (R • (p.1 : Amb d)) (R • (p.2 : Amb d)))
      ((sigma d).prod (sigma d))) :
    Integrable (fun z : S d => ∑ j : Fin N, ∫ y : S d,
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) (sigma d) ∧
    (∫ z : S d, (∑ j : Fin N, ∫ y : S d,
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) ∂(sigma d)) =
      v_W * (∑ j : Fin N, ∫ y : S d, stressKernel s W (Part4bGeomOps.tanId R) (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) ∧
    Integrable (fun z : S d => ∫ y₁ : S d, ∫ y₂ : S d,
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) (sigma d) ∧
    (∫ z : S d, (∫ y₁ : S d, ∫ y₂ : S d,
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) ∂(sigma d)) =
      v_W * (∫ y₁ : S d, ∫ y₂ : S d, stressKernel s W (Part4bGeomOps.tanId R) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) := by
  have hj_prod : ∀ j : Fin N, Integrable (fun p : S d × S d =>
      stressKernel s W ((cap p.1).indicator (Part4bGeomOps.tanId R)) (R • (p.2 : Amb d)) (R • (x j : Amb d)))
      ((sigma d).prod (sigma d)) := fun j => by
    have hdom : Integrable (fun p : S d × S d => |Kc (R • (p.2 : Amb d)) (R • (x j : Amb d))|) ((sigma d).prod (sigma d)) :=
      ((hi_snd (x j)).norm.congr (g := fun y : S d => |Kc (R • (y : Amb d)) (R • (x j : Amb d))|)
        (Eventually.of_forall fun _ => Real.norm_eq_abs _)).comp_snd (sigma d)
    refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
    · simp_rw [hker_ind]
      have h1 : Measurable (fun p : S d × S d => if R • (p.2 : Amb d) ∈ cap p.1 then (1 : ℝ) else 0) :=
        Measurable.ite hmeas_cap_pair measurable_const measurable_const
      have h2 : Measurable (fun p : S d × S d => Kc (R • (p.2 : Amb d)) (R • (x j : Amb d))) :=
        hKc_meas.comp (((continuous_subtype_val.comp continuous_snd).const_smul R).measurable.prodMk measurable_const)
      exact (h1.mul h2).aestronglyMeasurable
    · rw [hker_ind, Real.norm_eq_abs, abs_mul]
      by_cases hmem : R • (p.2 : Amb d) ∈ cap p.1 <;> simp [hmem]
  have hint3 : Integrable (fun z : S d => ∑ j : Fin N, ∫ y : S d,
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) (sigma d) :=
    integrable_finsetSum Finset.univ fun j _ => (hj_prod j).integral_prod_left
  have hI3 : (∫ z : S d, (∑ j : Fin N, ∫ y : S d,
        stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) ∂(sigma d)) =
      v_W * (∑ j : Fin N, ∫ y : S d, stressKernel s W (Part4bGeomOps.tanId R) (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) := by
    rw [integral_finsetSum Finset.univ (fun j _ => (hj_prod j).integral_prod_left), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_integral_swap (hj_prod j), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; rw [hK_eq_Kc y (x j)]
    have heq : (fun z : S d => stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y : Amb d)) (R • (x j : Amb d))) =
        {z : S d | R • (y : Amb d) ∈ cap z}.indicator (fun _ => Kc (R • (y : Amb d)) (R • (x j : Amb d))) := funext fun z => by
      rw [hker_ind]
      by_cases hmem : R • (y : Amb d) ∈ cap z
      · rw [Set.indicator_of_mem (show z ∈ {z : S d | R • (y : Amb d) ∈ cap z} from hmem)]; simp [hmem]
      · rw [Set.indicator_of_notMem (show z ∉ {z : S d | R • (y : Amb d) ∈ cap z} from hmem)]; simp [hmem]
    rw [heq, integral_indicator_const _ (hmeas_cap_z y), smul_eq_mul, hv_cap y]
  have hp3 : Integrable (fun q : S d × (S d × S d) =>
      stressKernel s W ((cap q.1).indicator (Part4bGeomOps.tanId R)) (R • (q.2.1 : Amb d)) (R • (q.2.2 : Amb d)))
      ((sigma d).prod ((sigma d).prod (sigma d))) := by
    have hdom : Integrable (fun q : S d × (S d × S d) => |Kc (R • (q.2.1 : Amb d)) (R • (q.2.2 : Amb d))|)
        ((sigma d).prod ((sigma d).prod (sigma d))) :=
      (hi_prod.norm.congr (g := fun p : S d × S d => |Kc (R • (p.1 : Amb d)) (R • (p.2 : Amb d))|)
        (Eventually.of_forall fun _ => Real.norm_eq_abs _)).comp_snd (sigma d)
    refine hdom.mono' ?_ (Eventually.of_forall fun q => ?_)
    · simp_rw [hker_ind]
      have h1 : Measurable (fun q : S d × (S d × S d) => if R • (q.2.1 : Amb d) ∈ cap q.1 then (1 : ℝ) else 0) :=
        Measurable.ite (hmeas_cap_pair.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
          measurable_const measurable_const
      have h2 : Measurable (fun q : S d × (S d × S d) => Kc (R • (q.2.1 : Amb d)) (R • (q.2.2 : Amb d))) :=
        hKc_meas.comp (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).const_smul R).measurable.prodMk
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).const_smul R).measurable)
      exact (h1.mul h2).aestronglyMeasurable
    · rw [hker_ind, Real.norm_eq_abs, abs_mul]
      by_cases hmem : R • (q.2.1 : Amb d) ∈ cap q.1 <;> simp [hmem]
  have hinner : ∀ z : S d, (∫ y₁ : S d, ∫ y₂ : S d,
        stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) =
      ∫ p : S d × S d, stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (p.1 : Amb d)) (R • (p.2 : Amb d))
        ∂((sigma d).prod (sigma d)) := fun z => by
    have hz_int : Integrable (fun p : S d × S d =>
        stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (p.1 : Amb d)) (R • (p.2 : Amb d)))
        ((sigma d).prod (sigma d)) := by
      refine (hi_prod.norm.congr (g := fun p : S d × S d => |Kc (R • (p.1 : Amb d)) (R • (p.2 : Amb d))|)
        (Eventually.of_forall fun _ => Real.norm_eq_abs _)).mono' ?_ (Eventually.of_forall fun p => ?_)
      · simp_rw [hker_ind]
        have h1 : Measurable (fun p : S d × S d => if R • (p.1 : Amb d) ∈ cap z then (1 : ℝ) else 0) :=
          Measurable.ite ((hmeas_cap_pair.preimage (measurable_const.prodMk measurable_id)).preimage measurable_fst)
            measurable_const measurable_const
        have h2 : Measurable (fun p : S d × S d => Kc (R • (p.1 : Amb d)) (R • (p.2 : Amb d))) :=
          hKc_meas.comp (((continuous_subtype_val.comp continuous_fst).const_smul R).measurable.prodMk
            ((continuous_subtype_val.comp continuous_snd).const_smul R).measurable)
        exact (h1.mul h2).aestronglyMeasurable
      · rw [hker_ind, Real.norm_eq_abs, abs_mul]
        by_cases hmem : R • (p.1 : Amb d) ∈ cap z <;> simp [hmem]
    exact (MeasureTheory.integral_prod _ hz_int).symm
  have hint4 : Integrable (fun z : S d => ∫ y₁ : S d, ∫ y₂ : S d,
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) (sigma d) :=
    hp3.integral_prod_left.congr (Eventually.of_forall fun z => (hinner z).symm)
  have hI4 : (∫ z : S d, (∫ y₁ : S d, ∫ y₂ : S d,
        stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) ∂(sigma d)) =
      v_W * (∫ y₁ : S d, ∫ y₂ : S d, stressKernel s W (Part4bGeomOps.tanId R) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) := by
    simp_rw [hinner]
    rw [MeasureTheory.integral_integral_swap hp3]
    have hprod_eq : (∫ p : S d × S d, ∫ z : S d,
          stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (p.1 : Amb d)) (R • (p.2 : Amb d)) ∂(sigma d)
          ∂((sigma d).prod (sigma d))) =
        v_W * ∫ p : S d × S d, Kc (R • (p.1 : Amb d)) (R • (p.2 : Amb d)) ∂((sigma d).prod (sigma d)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      have heq : (fun z : S d => stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (p.1 : Amb d)) (R • (p.2 : Amb d))) =
          {z : S d | R • (p.1 : Amb d) ∈ cap z}.indicator (fun _ => Kc (R • (p.1 : Amb d)) (R • (p.2 : Amb d))) := funext fun z => by
        rw [hker_ind]
        by_cases hmem : R • (p.1 : Amb d) ∈ cap z
        · rw [Set.indicator_of_mem (show z ∈ {z : S d | R • (p.1 : Amb d) ∈ cap z} from hmem)]; simp [hmem]
        · rw [Set.indicator_of_notMem (show z ∉ {z : S d | R • (p.1 : Amb d) ∈ cap z} from hmem)]; simp [hmem]
      rw [heq, integral_indicator_const _ (hmeas_cap_z p.1), smul_eq_mul, hv_cap p.1]
    rw [hprod_eq, MeasureTheory.integral_prod _ hi_prod]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun y₁ => integral_congr_ae (Eventually.of_forall fun y₂ => (hK_eq_Kc y₁ y₂).symm))
  exact ⟨hint3, hI3, hint4, hI4⟩

/-- Helper for the `I₁` and `I₂` finite-sum pieces of `sphere_avg_eaBall_tanId_stressOp`. -/
private lemma sphere_avg_cap_I1_I2 {d N : ℕ} (R s W v_W : ℝ) (x : Fin N → S d)
    (cap : S d → Set (Amb d))
    (hmeas_cap_z : ∀ y : S d, MeasurableSet {z : S d | R • (y : Amb d) ∈ cap z})
    (hv_cap : ∀ y : S d, (sigma d).real {z : S d | R • (y : Amb d) ∈ cap z} = v_W)
    (Kc : Amb d → Amb d → ℝ)
    (hK_eq_Kc : ∀ y₁ y₂ : S d,
      stressKernel s W (Part4bGeomOps.tanId R) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
        Kc (R • (y₁ : Amb d)) (R • (y₂ : Amb d)))
    (hker_ind : ∀ (z y₁ y₂ : S d),
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
        (if R • (y₁ : Amb d) ∈ cap z then 1 else 0) * Kc (R • (y₁ : Amb d)) (R • (y₂ : Amb d))) :
    Integrable (fun z : S d => ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (x j : Amb d))) (sigma d) ∧
    (∫ z : S d, (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (x j : Amb d))) ∂(sigma d)) =
      v_W * (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        stressKernel s W (Part4bGeomOps.tanId R) (R • (x i : Amb d)) (R • (x j : Amb d))) ∧
    Integrable (fun z : S d => ∑ i : Fin N, ∫ y : S d,
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) (sigma d) ∧
    (∫ z : S d, (∑ i : Fin N, ∫ y : S d,
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) ∂(sigma d)) =
      v_W * (∑ i : Fin N, ∫ y : S d, stressKernel s W (Part4bGeomOps.tanId R) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) := by
  have hterm1_int : ∀ i j : Fin N, Integrable (fun z : S d => if i = j then (0 : ℝ) else
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (x j : Amb d))) (sigma d) := fun i j => by
    by_cases hij : i = j
    · subst hij; simp
    · have heq : (fun z : S d => if i = j then (0 : ℝ) else stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (x j : Amb d))) =
          {z : S d | R • (x i : Amb d) ∈ cap z}.indicator (fun _ => Kc (R • (x i : Amb d)) (R • (x j : Amb d))) := funext fun z => by
        simp only [hij, ite_false, hker_ind]
        by_cases hmem : R • (x i : Amb d) ∈ cap z
        · rw [Set.indicator_of_mem (show z ∈ {z : S d | R • (x i : Amb d) ∈ cap z} from hmem)]; simp [hmem]
        · rw [Set.indicator_of_notMem (show z ∉ {z : S d | R • (x i : Amb d) ∈ cap z} from hmem)]; simp [hmem]
      rw [heq]; exact (integrable_const _).indicator (hmeas_cap_z (x i))
  have hint1 : Integrable (fun z : S d => ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (x j : Amb d))) (sigma d) :=
    integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hterm1_int i j
  have hI1 : (∫ z : S d, (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (x j : Amb d))) ∂(sigma d)) =
      v_W * (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        stressKernel s W (Part4bGeomOps.tanId R) (R • (x i : Amb d)) (R • (x j : Amb d))) := by
    rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun j _ => hterm1_int i j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ (fun j _ => hterm1_int i j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ite_false, hK_eq_Kc]
      have heq : (fun z : S d => stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (x j : Amb d))) =
          {z : S d | R • (x i : Amb d) ∈ cap z}.indicator (fun _ => Kc (R • (x i : Amb d)) (R • (x j : Amb d))) := funext fun z => by
        rw [hker_ind]
        by_cases hmem : R • (x i : Amb d) ∈ cap z
        · rw [Set.indicator_of_mem (show z ∈ {z : S d | R • (x i : Amb d) ∈ cap z} from hmem)]; simp [hmem]
        · rw [Set.indicator_of_notMem (show z ∉ {z : S d | R • (x i : Amb d) ∈ cap z} from hmem)]; simp [hmem]
      rw [heq, integral_indicator_const _ (hmeas_cap_z (x i)), smul_eq_mul, hv_cap (x i)]
  have hpull2 : ∀ (z : S d) (i : Fin N),
      (∫ y : S d, stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) =
      {z : S d | R • (x i : Amb d) ∈ cap z}.indicator (fun _ => ∫ y : S d, Kc (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) z := fun z i => by
    simp_rw [hker_ind, integral_const_mul]
    by_cases hmem : R • (x i : Amb d) ∈ cap z
    · rw [Set.indicator_of_mem (show z ∈ {z : S d | R • (x i : Amb d) ∈ cap z} from hmem)]; simp [hmem]
    · rw [Set.indicator_of_notMem (show z ∉ {z : S d | R • (x i : Amb d) ∈ cap z} from hmem)]; simp [hmem]
  have hint2 : Integrable (fun z : S d => ∑ i : Fin N, ∫ y : S d,
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) (sigma d) := by
    simp_rw [hpull2]
    exact integrable_finsetSum Finset.univ fun i _ => (integrable_const _).indicator (hmeas_cap_z (x i))
  have hI2 : (∫ z : S d, (∑ i : Fin N, ∫ y : S d,
        stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) ∂(sigma d)) =
      v_W * (∑ i : Fin N, ∫ y : S d, stressKernel s W (Part4bGeomOps.tanId R) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) := by
    simp_rw [hpull2]
    rw [integral_finsetSum Finset.univ (fun i _ => (integrable_const _).indicator (hmeas_cap_z (x i))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ (hmeas_cap_z (x i)), smul_eq_mul, hv_cap (x i)]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun y => (hK_eq_Kc (x i) y).symm)
  exact ⟨hint1, hI1, hint2, hI2⟩

/-- Combine the 4 pieces of `stressOp` for any abstract family of caps `cap : S d → Set (Amb d)`. -/
private lemma sphere_avg_cap_combine {d N : ℕ} (x : Fin N → S d) (R s W v_W : ℝ)
    (hR_eq : R = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (cap : S d → Set (Amb d))
    (hmeas_cap_pair : MeasurableSet {p : S d × S d | R • (p.2 : Amb d) ∈ cap p.1})
    (hmeas_cap_z : ∀ y : S d, MeasurableSet {z : S d | R • (y : Amb d) ∈ cap z})
    (hv_cap : ∀ y : S d, (sigma d).real {z : S d | R • (y : Amb d) ∈ cap z} = v_W)
    (Kc : Amb d → Amb d → ℝ)
    (hKc_meas : Measurable (Function.uncurry Kc))
    (hK_eq_Kc : ∀ y₁ y₂ : S d,
      stressKernel s W (Part4bGeomOps.tanId R) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
        Kc (R • (y₁ : Amb d)) (R • (y₂ : Amb d)))
    (hker_ind : ∀ (z y₁ y₂ : S d),
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
        (if R • (y₁ : Amb d) ∈ cap z then 1 else 0) * Kc (R • (y₁ : Amb d)) (R • (y₂ : Amb d)))
    (hi_snd : ∀ y₂ : S d, Integrable (fun y₁ : S d => Kc (R • (y₁ : Amb d)) (R • (y₂ : Amb d))) (sigma d))
    (hi_prod : Integrable (fun p : S d × S d => Kc (R • (p.1 : Amb d)) (R • (p.2 : Amb d)))
      ((sigma d).prod (sigma d))) :
    Integrable (fun z : S d => stressOp d N x s W ((cap z).indicator (Part4bGeomOps.tanId R))) (sigma d) ∧
    ∫ z : S d, stressOp d N x s W ((cap z).indicator (Part4bGeomOps.tanId R)) ∂(sigma d) =
      v_W * stressOp d N x s W (Part4bGeomOps.tanId R) := by
  subst hR_eq
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  obtain ⟨hint1, hI1, hint2_0, hI2⟩ := sphere_avg_cap_I1_I2 R s W v_W x cap hmeas_cap_z hv_cap Kc hK_eq_Kc hker_ind
  obtain ⟨hint3_0, hI3, hint4_0, hI4⟩ := sphere_avg_cap_I3_I4 R s W v_W x cap hmeas_cap_pair hmeas_cap_z hv_cap Kc
    hKc_meas hK_eq_Kc hker_ind hi_snd hi_prod
  have hint2 := hint2_0.const_mul (N : ℝ)
  have hint3 := hint3_0.const_mul (N : ℝ)
  have hint4 := hint4_0.const_mul ((N : ℝ) ^ 2)
  have hint12 : Integrable (fun z : S d =>
      (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (x j : Amb d))) -
      (N : ℝ) * ∑ i : Fin N, ∫ y : S d,
        stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) (sigma d) :=
    hint1.sub hint2
  have hint123 : Integrable (fun z : S d =>
      (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (x j : Amb d))) -
      (N : ℝ) * ∑ i : Fin N, ∫ y : S d,
        stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d) -
      (N : ℝ) * ∑ j : Fin N, ∫ y : S d,
        stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) (sigma d) :=
    hint12.sub hint3
  have hint_all : Integrable (fun z : S d => stressOp d N x s W ((cap z).indicator (Part4bGeomOps.tanId R))) (sigma d) :=
    hint123.add hint4
  refine ⟨hint_all, ?_⟩
  change ∫ z : S d,
    ((∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (x j : Amb d))) -
      (N : ℝ) * ∑ i : Fin N, ∫ y : S d,
        stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d) -
      (N : ℝ) * ∑ j : Fin N, ∫ y : S d,
        stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) +
    (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d) ∂(sigma d) = _
  rw [integral_add hint123 hint4, integral_sub hint12 hint3, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul, integral_const_mul, hI1, hI2, hI3, hI4]
  unfold stressOp nuDouble; dsimp only; ring

/-- Geometric volume and measurability helper for caps `cap z = eaBall z U_z R W`. -/
private lemma sphere_avg_cap_geom {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {W : ℝ} (hW0 : 0 ≤ W)
    (hW_lt : W < Part4aEqualAreaAndDiv.c_ea d * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (R r_W v_W : ℝ) (cap : S d → Set (Amb d))
    (hR : R = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hrW : r_W = R * Real.sqrt (2 * (1 - Part4aEqualAreaAndDiv.α_ea d (W ^ 2 / R ^ 2))))
    (hcap : cap = fun z : S d => {a : Amb d | ‖a‖ = R ∧ ‖a - R • (z : Amb d)‖ ≤ r_W})
    (hvW : v_W = (N : ℝ)⁻¹ * (sphereArea d)⁻¹ * volume.real (Metric.closedBall (0 : Ed d) 1) * W ^ d) :
    MeasurableSet {p : S d × S d | R • (p.2 : Amb d) ∈ cap p.1} ∧
    (∀ y : S d, (sigma d).real {z : S d | R • (y : Amb d) ∈ cap z} = v_W) := by
  subst hR hrW hcap hvW
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  set r_W : ℝ := R * Real.sqrt (2 * (1 - Part4aEqualAreaAndDiv.α_ea d (W ^ 2 / R ^ 2)))
  set cap : S d → Set (Amb d) := fun z => {a : Amb d | ‖a‖ = R ∧ ‖a - R • (z : Amb d)‖ ≤ r_W}
  set v_W : ℝ := (N : ℝ)⁻¹ * (sphereArea d)⁻¹ * volume.real (Metric.closedBall (0 : Ed d) 1) * W ^ d
  have hR_pos : 0 < R := scaleR_pos hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcap_eq : ∀ z : S d, cap z = Part4bGeomOps.eaBall d z.1 (Part4bGeomOps.unitTangentFrame d z.1) R W := fun z =>
    (Part4bGeomOps.eaBall_eq_chord_cap d hd (mem_sphere_zero_iff_norm.mp z.2)
      (Part4bGeomOps.unitTangentFrame_ortho (mem_sphere_zero_iff_norm.mp z.2)) hR_pos hW0 hW_lt).symm
  refine ⟨?_, fun y => ?_⟩
  · have h1 : ∀ p : S d × S d, R • (p.2 : Amb d) ∈ cap p.1 ↔ ‖R • (p.2 : Amb d) - R • (p.1 : Amb d)‖ ≤ r_W := fun p => by
      have h2n : ‖R • (p.2 : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
      simp [cap, h2n]
    have hset : {p : S d × S d | R • (p.2 : Amb d) ∈ cap p.1} =
        {p : S d × S d | ‖R • (p.2 : Amb d) - R • (p.1 : Amb d)‖ ≤ r_W} := by ext p; exact h1 p
    rw [hset]
    exact (isClosed_le (continuous_norm.comp ((continuous_subtype_val.comp continuous_snd).const_smul R |>.sub
      ((continuous_subtype_val.comp continuous_fst).const_smul R))) continuous_const).measurableSet
  · have hset : {z : S d | R • (y : Amb d) ∈ cap z} =
        {z : S d | R • (z : Amb d) ∈ eaBall d y.1 (Part4bGeomOps.unitTangentFrame d y.1) R W} := by
      ext z
      change R • (y : Amb d) ∈ cap z ↔ R • (z : Amb d) ∈ Part4bGeomOps.eaBall d y.1 (Part4bGeomOps.unitTangentFrame d y.1) R W
      have h1 : ‖R • (y : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y.2, mul_one]
      rw [hcap_eq z, Part4bGeomOps.eaBall_symm d hd h1 (mem_sphere_zero_iff_norm.mp z.2)
        (Part4bGeomOps.unitTangentFrame_ortho (mem_sphere_zero_iff_norm.mp z.2))
        (by rw [smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]; exact Part4bGeomOps.unitTangentFrame_ortho (mem_sphere_zero_iff_norm.mp y.2))
        hR_pos hW0 hW_lt]
      simp only [smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
    rw [hset]
    have hNvol := eaBall_N_sigma_real hd hN (mem_sphere_zero_iff_norm.mp y.2)
      (Part4bGeomOps.unitTangentFrame_ortho (mem_sphere_zero_iff_norm.mp y.2)) hW0 hW_lt
    dsimp only at hNvol
    calc (sigma d).real {z : S d | R • (z : Amb d) ∈ eaBall d y.1 (Part4bGeomOps.unitTangentFrame d y.1) R W}
        = (N : ℝ)⁻¹ * ((N : ℝ) * (sigma d).real {z : S d | R • (z : Amb d) ∈ eaBall d y.1 (Part4bGeomOps.unitTangentFrame d y.1) R W}) := by
          field_simp [hN_pos.ne']
      _ = v_W := by rw [hNvol]; dsimp only [v_W]; ring

/-- Existential wrapper packaging `Kc = stressKernel s W (tanIdCut R)` with measurability and integrability. -/
private lemma sphere_avg_tanIdCut_kc {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {s W : ℝ} (hsd : s < (d : ℝ)) (R : ℝ) (hR : R = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) :
    ∃ Kc : Amb d → Amb d → ℝ,
      Measurable (Function.uncurry Kc) ∧
      (∀ y₁ y₂ : S d,
        stressKernel s W (Part4bGeomOps.tanId R) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
          Kc (R • (y₁ : Amb d)) (R • (y₂ : Amb d))) ∧
      (∀ y₂ : S d, Integrable (fun y₁ : S d => Kc (R • (y₁ : Amb d)) (R • (y₂ : Amb d))) (sigma d)) ∧
      Integrable (fun p : S d × S d => Kc (R • (p.1 : Amb d)) (R • (p.2 : Amb d)))
        ((sigma d).prod (sigma d)) := by
  subst hR
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hN
  obtain ⟨C_tc, hC_tc, htc⟩ := tanIdCut_bounds (d := d) 0
  have hC_tc_nn : 0 ≤ C_tc := by linarith only [hC_tc]
  have htcR := htc hR_pos
  have htc0 : ∀ y : Amb d, ‖tanIdCut R y‖ ≤ C_tc := fun y => by
    have h0 := htcR.2 0 le_rfl y; simpa [norm_iteratedFDeriv_zero] using h0
  have hKc_meas : Measurable (Function.uncurry (stressKernel s W (tanIdCut R))) :=
    stressKernel_measurable s W htcR.1.continuous.measurable
  have hK_eq : ∀ y₁ y₂ : S d,
      stressKernel s W (Part4bGeomOps.tanId R) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
        stressKernel s W (tanIdCut R) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) := fun y₁ y₂ => by
    have h1n : ‖R • (y₁ : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₁.2, mul_one]
    dsimp only [stressKernel]; rw [← tanIdCut_eq_on_sphere hR_pos h1n]
  have hi_Kc := integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ (M := C_tc)
    hKc_meas hC_tc_nn (stressKernel_abs_le hC_tc_nn htc0)
  dsimp only at hi_Kc
  refine ⟨stressKernel s W (tanIdCut R), hKc_meas, hK_eq, ?_, ?_⟩
  · intro y₂
    exact (hi_Kc.2.1 y₂).congr (Eventually.of_forall fun _ => by simp only [Set.indicator_univ]; rfl)
  · exact hi_Kc.2.2.congr (Eventually.of_forall fun _ => by simp only [Set.indicator_univ]; rfl)

/-- Pointwise factoring of `stressKernel` for an indicator tensor field `D.indicator A`. -/
private lemma stressKernel_indicator_eq {d : ℕ} (s W : ℝ) (D : Set (Amb d))
    (A : Amb d → (Amb d →L[ℝ] Amb d)) (a b : Amb d) :
    stressKernel s W (D.indicator A) a b =
      (if a ∈ D then 1 else 0) * stressKernel s W A a b := by
  dsimp only [stressKernel]
  by_cases ha : a ∈ D
  · simp only [Set.indicator_of_mem ha, ha, ite_true, one_mul]
  · simp only [Set.indicator_of_notMem ha, ha, ite_false, zero_apply, inner_zero_left, mul_zero, zero_mul]

/-- Sphere-averaging identity: `z ↦ stressOp W (1_{D_z} • tanId R)` is integrable and its average over `z ∈ S d` equals
`v_W * stressOp W (tanId R)`. -/
private lemma sphere_avg_eaBall_tanId_stressOp {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (x : Fin N → S d) {s W : ℝ} (hsd : s < (d : ℝ)) (hW0 : 0 ≤ W)
    (hW_lt : W < Part4aEqualAreaAndDiv.c_ea d * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (R r_W v_W : ℝ) (cap : S d → Set (Amb d))
    (hR : R = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hrW : r_W = R * Real.sqrt (2 * (1 - Part4aEqualAreaAndDiv.α_ea d (W ^ 2 / R ^ 2))))
    (hcap : cap = fun z : S d => {a : Amb d | ‖a‖ = R ∧ ‖a - R • (z : Amb d)‖ ≤ r_W})
    (hvW : v_W = (N : ℝ)⁻¹ * (sphereArea d)⁻¹ * volume.real (Metric.closedBall (0 : Ed d) 1) * W ^ d) :
    Integrable (fun z : S d => stressOp d N x s W ((cap z).indicator (Part4bGeomOps.tanId R))) (sigma d) ∧
    ∫ z : S d, stressOp d N x s W ((cap z).indicator (Part4bGeomOps.tanId R)) ∂(sigma d) =
      v_W * stressOp d N x s W (Part4bGeomOps.tanId R) := by
  obtain ⟨hmeas_cap_pair, hv_cap⟩ := sphere_avg_cap_geom hd hN hW0 hW_lt R r_W v_W cap hR hrW hcap hvW
  obtain ⟨Kc, hKc_meas, hK_eq_Kc, hi_snd, hi_prod⟩ := sphere_avg_tanIdCut_kc hd hN hsd R hR
  have hmeas_cap_z : ∀ y : S d, MeasurableSet {z : S d | R • (y : Amb d) ∈ cap z} := fun y =>
    hmeas_cap_pair.preimage (measurable_id.prodMk measurable_const)
  have hker_ind : ∀ (z y₁ y₂ : S d),
      stressKernel s W ((cap z).indicator (Part4bGeomOps.tanId R)) (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
      (if R • (y₁ : Amb d) ∈ cap z then 1 else 0) * Kc (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) := fun z y₁ y₂ => by
    rw [stressKernel_indicator_eq, hK_eq_Kc y₁ y₂]
  exact sphere_avg_cap_combine x R s W v_W hR cap hmeas_cap_pair hmeas_cap_z hv_cap Kc
    hKc_meas hK_eq_Kc hker_ind hi_snd hi_prod

/-- Trace part of `(S9)`: `|stressRem W (1_D • tanId R)| ≤ C_id * W ^ (d - γ)`. -/
theorem stressRem_indicator_tanId_bound {d : ℕ} (hd : 2 ≤ d) {s p γ : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2))
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_id : ℝ, 0 < C_id ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let D : Set (Amb d) := eaBall d z U R W
        |stressRem d N x s W (D.indicator (Part4bGeomOps.tanId R))| ≤ C_id * W ^ ((d : ℝ) - γ) := by
  obtain ⟨C_tl, hC_tl, htl⟩ := eaBall_tanId_stress_diff_localEnergy hd hs_gt hsd hp_lo hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_unif, hC_unif, hunif⟩ := ball_energy_uniformity hd hs_gt hsd hp_lo hp_hi m_ord hm_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_td, hC_td, htd⟩ := stressOp_tanId_diff_bound hd hs_gt hsd hp_lo m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_gam, hC_gam, hgam⟩ := energyErr_and_logFactor_le_rpow_gamma (d := d) hsd hp_lo hγ_pos hγ_hi
  obtain ⟨_, hγ_lt_a, _⟩ := gamma_lt_p_and_a (d := d) hsd hp_lo hγ_pos hγ_hi
  set vol1 : ℝ := volume.real (Metric.closedBall (0 : Ed d) 1)
  have hvol1 : 0 < vol1 := volume_real_unit_closedBall_ed_pos d
  set C_vol : ℝ := (sphereArea d)⁻¹ * vol1
  set C_id : ℝ := (2 * C_tl + 2 * C_unif) * C_gam + C_vol * C_td + 1
  refine ⟨C_id, by have := sphereArea_pos d; positivity, fun {N x} hcfg {z} hz {U} hUz {W} hW1 hWR => ?_⟩
  intro R D
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by have := hcfg.hN; omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R := by
    nlinarith only [hWR, hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
  have hW_le_R : W ≤ R := by nlinarith only [hWR, hc'_le8, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR_pos]
  set r_W : ℝ := R * Real.sqrt (2 * (1 - Part4aEqualAreaAndDiv.α_ea d (W ^ 2 / R ^ 2)))
  let cap : S d → Set (Amb d) := fun z' => {a : Amb d | ‖a‖ = R ∧ ‖a - R • (z' : Amb d)‖ ≤ r_W}
  set v_W : ℝ := (N : ℝ)⁻¹ * C_vol * W ^ d
  have hcap_eq : ∀ z' : S d, cap z' = eaBall d z'.1 (Part4bGeomOps.unitTangentFrame d z'.1) R W := fun z' =>
    (Part4bGeomOps.eaBall_eq_chord_cap d hd (mem_sphere_zero_iff_norm.mp z'.2)
      (Part4bGeomOps.unitTangentFrame_ortho (mem_sphere_zero_iff_norm.mp z'.2)) hR_pos hW_pos.le hW_lt_cea).symm
  -- Step 1: Trace term of `stressRem W (D.indicator (tanId R))` equals `v_W * stressOp R (tanId R)`
  have htr_term : stressConst d N x s *
        ((N : ℝ) * ∫ y : S d, Part4bGeomOps.tensorTrace (D.indicator (Part4bGeomOps.tanId R) (R • (y : Amb d))) ∂(sigma d)) =
      v_W * stressOp d N x s R (Part4bGeomOps.tanId R) := by
    have hD_meas : MeasurableSet {y : S d | R • (y : Amb d) ∈ D} := by
      change MeasurableSet {y : S d | R • (y : Amb d) ∈ Part4bGeomOps.eaBall d z U R W}
      rw [Part4bGeomOps.eaBall_eq_chord_cap d hd hz hUz hR_pos hW_pos.le hW_lt_cea]
      have hset : {y : S d | R • (y : Amb d) ∈ {a : Amb d | ‖a‖ = R ∧ ‖a - R • z‖ ≤ r_W}} =
          {y : S d | ‖R • (y : Amb d) - R • z‖ ≤ r_W} := by
        ext y; have hyn : ‖R • (y : Amb d)‖ = R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y.2, mul_one]
        simp [hyn]
      rw [hset]
      exact (isClosed_le (continuous_norm.comp ((continuous_subtype_val.const_smul R).sub continuous_const)) continuous_const).measurableSet
    have htr_ind : (fun y : S d => Part4bGeomOps.tensorTrace (D.indicator (Part4bGeomOps.tanId R) (R • (y : Amb d)))) =
        {y : S d | R • (y : Amb d) ∈ D}.indicator (fun _ => (d : ℝ)) := funext fun y => by
      by_cases hy : R • (y : Amb d) ∈ D
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ {y : S d | R • (y : Amb d) ∈ D} from hy)]
        have hyn : ‖R • (y : Amb d)‖ = R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y.2, mul_one]
        exact Part4bGeomOps.tensorTrace_tanId hyn hR_pos
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ {y : S d | R • (y : Amb d) ∈ D} from hy),
          Part4bGeomOps.tensorTrace_zero]
    rw [htr_ind, integral_indicator_const _ hD_meas, smul_eq_mul]
    have hNvol := eaBall_N_sigma_real hd hcfg.hN hz hUz hW_pos.le hW_lt_cea
    dsimp only at hNvol
    unfold stressConst; dsimp only
    have hN_mul : (N : ℝ) * ((sigma d).real {y : S d | R • (y : Amb d) ∈ D} * (d : ℝ)) =
        (d : ℝ) * (C_vol * W ^ d) := by
      have hvol_eq : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ D} = C_vol * W ^ d := hNvol
      calc (N : ℝ) * ((sigma d).real {y : S d | R • (y : Amb d) ∈ D} * (d : ℝ))
          = (d : ℝ) * ((N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ D}) := by ring
        _ = (d : ℝ) * (C_vol * W ^ d) := by rw [hvol_eq]
    rw [hN_mul]; dsimp only [v_W]; field_simp [hd_pos.ne', hN_pos.ne']; ring
  -- Step 2: Sphere average identity and uniform pointwise bound
  have havg := sphere_avg_eaBall_tanId_stressOp hd hcfg.hN x hsd hW_pos.le hW_lt_cea
    R r_W v_W cap rfl rfl rfl (by dsimp only [v_W, C_vol, vol1]; ring)
  have hrem_split : stressRem d N x s W (D.indicator (Part4bGeomOps.tanId R)) =
      (stressOp d N x s W (D.indicator (Part4bGeomOps.tanId R)) -
        ∫ z' : S d, stressOp d N x s W ((cap z').indicator (Part4bGeomOps.tanId R)) ∂(sigma d)) +
      v_W * (stressOp d N x s W (Part4bGeomOps.tanId R) - stressOp d N x s R (Part4bGeomOps.tanId R)) := by
    unfold stressRem; dsimp only; rw [htr_term, havg.2]; ring
  set a_exp : ℝ := 2 * p - ((d : ℝ) - s)
  have hpt_bd : ∀ z' : S d,
      |stressOp d N x s W (D.indicator (Part4bGeomOps.tanId R)) -
        stressOp d N x s W ((cap z').indicator (Part4bGeomOps.tanId R))| ≤
      (2 * C_tl + 2 * C_unif) * C_gam * W ^ ((d : ℝ) - γ) := fun z' => by
    have hz' : ‖z'.1‖ = 1 := mem_sphere_zero_iff_norm.mp z'.2
    have hUz' : ∀ u, ⟪Part4bGeomOps.unitTangentFrame d z'.1 u, z'.1⟫_ℝ = 0 :=
      Part4bGeomOps.unitTangentFrame_ortho hz'
    have h1 := htl hcfg hz hUz hW1 hWR
    have h2 := htl hcfg hz' hUz' hW1 hWR
    have h3 := hunif hcfg hz hz' hUz hUz' hW1 hWR
    have hg := hgam hW1
    dsimp only at h1 h2 h3 hg
    rw [hcap_eq z']
    have htri : |stressOp d N x s W (D.indicator (Part4bGeomOps.tanId R)) -
          stressOp d N x s W ((eaBall d z'.1 (Part4bGeomOps.unitTangentFrame d z'.1) R W).indicator (Part4bGeomOps.tanId R))| ≤
        |stressOp d N x s W (D.indicator (Part4bGeomOps.tanId R)) - localEnergy d N N x D s| +
        |localEnergy d N N x D s - localEnergy d N N x (eaBall d z'.1 (Part4bGeomOps.unitTangentFrame d z'.1) R W) s| +
        |stressOp d N x s W ((eaBall d z'.1 (Part4bGeomOps.unitTangentFrame d z'.1) R W).indicator (Part4bGeomOps.tanId R)) -
          localEnergy d N N x (eaBall d z'.1 (Part4bGeomOps.unitTangentFrame d z'.1) R W) s| := by
      have ha1 := abs_sub_le (stressOp d N x s W (D.indicator (Part4bGeomOps.tanId R)))
        (localEnergy d N N x D s)
        (stressOp d N x s W ((eaBall d z'.1 (Part4bGeomOps.unitTangentFrame d z'.1) R W).indicator (Part4bGeomOps.tanId R)))
      have ha2 := abs_sub_le (localEnergy d N N x D s)
        (localEnergy d N N x (eaBall d z'.1 (Part4bGeomOps.unitTangentFrame d z'.1) R W) s)
        (stressOp d N x s W ((eaBall d z'.1 (Part4bGeomOps.unitTangentFrame d z'.1) R W).indicator (Part4bGeomOps.tanId R)))
      rw [abs_sub_comm (localEnergy d N N x (eaBall d z'.1 (Part4bGeomOps.unitTangentFrame d z'.1) R W) s)] at ha2
      linarith only [ha1, ha2]
    calc _ ≤ 2 * C_tl * energyErr d a_exp W +
            C_unif * (energyErr d a_exp W + W ^ ((d : ℝ) - p) * logFactor p ((d : ℝ) - s) W) := by
          linarith only [htri, h1, h2, h3]
      _ ≤ 2 * C_tl * (C_gam * W ^ ((d : ℝ) - γ)) +
            C_unif * (C_gam * W ^ ((d : ℝ) - γ) + C_gam * W ^ ((d : ℝ) - γ)) := by
          have h1' := mul_le_mul_of_nonneg_left hg.2.1 (by positivity : 0 ≤ 2 * C_tl)
          have h2' := mul_le_mul_of_nonneg_left (add_le_add hg.2.1 hg.2.2) hC_unif.le
          linarith only [h1', h2']
      _ = (2 * C_tl + 2 * C_unif) * C_gam * W ^ ((d : ℝ) - γ) := by ring
  have hterm1 : |stressOp d N x s W (D.indicator (Part4bGeomOps.tanId R)) -
        ∫ z' : S d, stressOp d N x s W ((cap z').indicator (Part4bGeomOps.tanId R)) ∂(sigma d)| ≤
      (2 * C_tl + 2 * C_unif) * C_gam * W ^ ((d : ℝ) - γ) := by
    have hprob : (sigma d).real Set.univ = 1 := by simp [Measure.real]
    have hconst_int : stressOp d N x s W (D.indicator (Part4bGeomOps.tanId R)) =
        ∫ _z' : S d, stressOp d N x s W (D.indicator (Part4bGeomOps.tanId R)) ∂(sigma d) := by
      rw [integral_const, hprob, one_smul]
    rw [hconst_int, ← integral_sub (integrable_const _) havg.1]
    calc |∫ z' : S d, (stressOp d N x s W (D.indicator (Part4bGeomOps.tanId R)) -
            stressOp d N x s W ((cap z').indicator (Part4bGeomOps.tanId R))) ∂(sigma d)|
        ≤ ∫ z' : S d, |stressOp d N x s W (D.indicator (Part4bGeomOps.tanId R)) -
            stressOp d N x s W ((cap z').indicator (Part4bGeomOps.tanId R))| ∂(sigma d) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _z' : S d, (2 * C_tl + 2 * C_unif) * C_gam * W ^ ((d : ℝ) - γ) ∂(sigma d) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
            (Eventually.of_forall hpt_bd)
      _ = (2 * C_tl + 2 * C_unif) * C_gam * W ^ ((d : ℝ) - γ) := by rw [integral_const, hprob, one_smul]
  have hterm2 : |v_W * (stressOp d N x s W (Part4bGeomOps.tanId R) - stressOp d N x s R (Part4bGeomOps.tanId R))| ≤
      C_vol * C_td * W ^ ((d : ℝ) - γ) := by
    have hdiff := htd hcfg hW1 hW_le_R
    dsimp only at hdiff
    rw [abs_mul, abs_of_nonneg (by have := sphereArea_pos d; dsimp only [v_W, C_vol]; positivity), abs_sub_comm]
    have hW_gam : W ^ d * W ^ (-a_exp) ≤ W ^ ((d : ℝ) - γ) := by
      rw [← Real.rpow_natCast W d, ← Real.rpow_add hW_pos]
      exact Real.rpow_le_rpow_of_exponent_le hW1 (by dsimp only [a_exp]; linarith only [hγ_lt_a])
    calc v_W * |stressOp d N x s R (Part4bGeomOps.tanId R) - stressOp d N x s W (Part4bGeomOps.tanId R)|
        ≤ v_W * (C_td * (N : ℝ) * W ^ (-a_exp)) :=
          mul_le_mul_of_nonneg_left hdiff (by have := sphereArea_pos d; dsimp only [v_W, C_vol]; positivity)
      _ = C_vol * C_td * (W ^ d * W ^ (-a_exp)) := by dsimp only [v_W]; field_simp [hN_pos.ne']
      _ ≤ C_vol * C_td * W ^ ((d : ℝ) - γ) := mul_le_mul_of_nonneg_left hW_gam (by have := sphereArea_pos d; positivity)
  rw [hrem_split]
  calc _ ≤ |stressOp d N x s W (D.indicator (Part4bGeomOps.tanId R)) -
            ∫ z' : S d, stressOp d N x s W ((cap z').indicator (Part4bGeomOps.tanId R)) ∂(sigma d)| +
          |v_W * (stressOp d N x s W (Part4bGeomOps.tanId R) - stressOp d N x s R (Part4bGeomOps.tanId R))| :=
        abs_add_le _ _
    _ ≤ ((2 * C_tl + 2 * C_unif) * C_gam + C_vol * C_td) * W ^ ((d : ℝ) - γ) := by linarith only [hterm1, hterm2]
    _ ≤ C_id * W ^ ((d : ℝ) - γ) := by
        dsimp only [C_id]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion

