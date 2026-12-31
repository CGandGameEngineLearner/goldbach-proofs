import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCore
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedAux
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCount
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bShellCore
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bShellBounds
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bShellBiv

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy

/-- Unified general bivariate `(S4)` bound on `eaBall` for `q = 0` (`O(M_K W^d)`) and
`q = 1` (`O(M_K E(W))`). -/
theorem ptsDoubleOn_general_ball_bound {d : ℕ} (hd : 2 ≤ d) {s p c_sep : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hc_sep : 0 < c_sep) (m : ℕ) :
    ∃ C_gen : ℝ, 0 < C_gen ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {C₁ C₂ : ℝ} {E₁ E₂ : Set (Amb d)}
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W M_K M_sh : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (_ : 0 ≤ M_K) (_ : 0 ≤ M_sh) (q : Bool)
        {K : Amb d → Amb d → ℝ},
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let α : ℝ := (d : ℝ) - s
        let a_exp : ℝ := 2 * p - α
        E₁ ⊆ eaBall d z U R W → E₂ ⊆ eaBall d z U R W →
        (∀ i j : Fin n₁, i ≠ j → R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₁ j : Amb d) ∈ E₁ →
          c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖) →
        (∀ i j : Fin n₂, i ≠ j → R • (pts₂ i : Amb d) ∈ E₂ → R • (pts₂ j : Amb d) ∈ E₂ →
          c_sep ≤ ‖R • (pts₂ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        (∀ i : Fin n₁, ∀ j : Fin n₂, pts₁ i ≠ pts₂ j →
          R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₂ j : Amb d) ∈ E₂ →
          c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        HasClippedCount d N n₁ pts₁ p m C₁ E₁ →
        HasClippedCount d N n₂ pts₂ p m C₂ E₂ →
        (∀ y₁ y₂ : S d, R • (y₁ : Amb d) ∈ E₁ → R • (y₂ : Amb d) ∈ E₂ → y₁ ≠ y₂ →
          |K (R • (y₁ : Amb d)) (R • (y₂ : Amb d))| ≤ M_sh * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s)) →
        (∀ a : S d, AEStronglyMeasurable (fun y : S d => E₂.indicator (K (R • (a : Amb d))) (R • (y : Amb d))) (sigma d)) →
        (∀ b : S d, AEStronglyMeasurable (fun y : S d => E₁.indicator (fun a => K a (R • (b : Amb d))) (R • (y : Amb d))) (sigma d)) →
        AEStronglyMeasurable (fun p : S d × S d =>
          E₁.indicator (fun a => E₂.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)))
          ((sigma d).prod (sigma d)) →
        (∀ k ∈ Finset.range (dyadicN W),
          let rk : ℝ := (2 : ℝ) ^ (k + 1)
          let Hk : Amb d → Amb d → ℝ := fun a b => shellBump (‖a - b‖ / rk) * K a b
          ContDiff ℝ ((2 * m : ℕ) : ℕ) (Function.uncurry Hk) ∧
          (∀ j ≤ 2 * m, ∀ pt : Amb d × Amb d,
            ‖iteratedFDeriv ℝ j (Function.uncurry Hk) pt‖ ≤
              (M_K * (if q then rk / W else 1) * rk ^ (-s)) * rk ^ (-(j : ℝ)))) →
        |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K| ≤
          if q then C_gen * (C₁ * C₂ + 1) * (M_sh * W ^ d + M_K * energyErr d a_exp W)
          else C_gen * (C₁ * C₂ + 1) * (M_sh + M_K) * W ^ d := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hα_pos : 0 < (d : ℝ) - s := by linarith
  have hp_pos : 0 < p := by linarith
  set a_exp : ℝ := 2 * p - ((d : ℝ) - s)
  have ha_pos : 0 < a_exp := by linarith
  obtain ⟨C_short, hC_short, hshort_bd⟩ := ptsDoubleOn_short_dominated_bound hd hs_pos hsd hc_sep
  obtain ⟨C_bp, hC_bp, hbp⟩ := eaBall_packing_le hd
  obtain ⟨C_bsh, hC_bsh, hbsh⟩ := ptsDoubleOn_biv_shell_bound hd m
  set C_dy : ℝ := (1 - (2 : ℝ) ^ (-a_exp))⁻¹
  have hC_dy : 0 < C_dy := inv_pos.mpr (by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -a_exp < 0)])
  have hdy := dyadic_sum_rpow_neg (show -a_exp < 0 by linarith)
  set r_c : ℝ := min c_sep 1
  have hrc_pos : 0 < r_c := lt_min hc_sep one_pos
  set C_vol : ℝ := (sphereArea d)⁻¹ * volume.real (Metric.closedBall (0 : Ed d) 1)
  have hC_vol_pos : 0 < C_vol := mul_pos (inv_pos.mpr (sphereArea_pos d)) (volume_real_unit_closedBall_ed_pos d)
  set C_s : ℝ := C_short * (2 * (C_bp * (1 / r_c) ^ d) + C_vol)
  set C_bp' : ℝ := max C_bp ((32 : ℝ) ^ d)
  set C_m0 : ℝ := C_bsh * C_bp' * C_dy
  set C_m1 : ℝ := 2 * C_bsh * C_bp'
  set C_gen : ℝ := max C_s (max C_m0 C_m1) + 1
  refine ⟨C_gen, by positivity,
    fun {N n₁ n₂} hN {pts₁ pts₂ C₁ C₂ E₁ E₂} {z} hz {U} hUz {W M_K M_sh} hW1 hWR hM_K hM_sh q {K} => ?_⟩
  intro R α a_exp' hE₁_sub hE₂_sub hsep₁ hsep₂ hsep₁₂ hE₁ hE₂ hK_dom hKm1 hKm2 hKmp hK_shells
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d := Part4aEqualAreaAndDiv.c_ea'_pos d hd
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith
  set M : ℕ := dyadicN W
  have h4W_le : 4 * W ≤ (2 : ℝ) ^ M := dyadicN_ge hW1
  have h2M_le : (2 : ℝ) ^ M ≤ 32 * W := dyadicN_le hW1
  let K_sh : Amb d → Amb d → ℝ := fun a b => if a ∈ E₁ ∧ b ∈ E₂ then stressChi ‖a - b‖ * K a b else 0
  let Hk : ℕ → Amb d → Amb d → ℝ := fun k a b => shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1)) * K a b
  -- Step 1: Decompose `K = K_sh + ∑_{k < M} Hk k` on `E₁ × E₂` (off-diagonal)
  have hcongr : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K =
      ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => K_sh a b + ∑ k ∈ Finset.range M, Hk k a b) := by
    refine ptsDoubleOn_congr (fun y₁ y₂ hy₁ hy₂ _ => ?_) hd
    have hd1 : ‖R • (y₁ : Amb d) - R • z‖ ≤ 2 * W := by
      have h1 := hE₁_sub hy₁; rw [eaBall_eq_ellipsoidCut_zero] at h1
      exact ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 h1
    have hd2 : ‖R • (y₂ : Amb d) - R • z‖ ≤ 2 * W := by
      have h2 := hE₂_sub hy₂; rw [eaBall_eq_ellipsoidCut_zero] at h2
      exact ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 h2
    have hdist : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ (2 : ℝ) ^ M := by
      have htri := norm_sub_le (R • (y₁ : Amb d) - R • z) (R • (y₂ : Amb d) - R • z)
      have hsub : R • (y₁ : Amb d) - R • z - (R • (y₂ : Amb d) - R • z) =
          R • (y₁ : Amb d) - R • (y₂ : Amb d) := by abel
      rw [hsub] at htri; linarith
    have htele := shellBump_telescoping (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖) M
    have hchi1 : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / (2 : ℝ) ^ M) = 1 :=
      stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr hdist)
    dsimp only [R] at htele hchi1
    dsimp only [K_sh, Hk]
    simp only [hy₁, hy₂, and_self, ite_true]
    rw [← Finset.sum_mul, ← add_mul, ← htele, hchi1, one_mul]
  -- Integrability of `K_sh` and `∑ Hk`
  have hsing : ∀ a : S d, sigma d ({a} : Set (S d)) = 0 := by
    intro a
    have heq : ({a} : Set (S d)) = {y : S d | ‖(y : Amb d) - (a : Amb d)‖ = 0} := by
      ext y; simp [sub_eq_zero, Subtype.ext_iff]
    rw [heq]; exact sigma_sphere_shell_eq_zero hd a 0
  have hr_int := integrable_riesz_prod_sigma (N := N) hd hN hsd hE₁.1 hE₂.1
    (K := fun a b => ‖a - b‖ ^ (-s))
    ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s))
    zero_le_one (fun a b => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])
  have hKsh_i1 : ∀ i : Fin n₁, Integrable (fun y : S d => E₂.indicator (K_sh (R • (pts₁ i : Amb d))) (R • (y : Amb d))) (sigma d) := by
    intro i
    by_cases hi : R • (pts₁ i : Amb d) ∈ E₁
    · have hne_ae : ∀ᵐ y : S d ∂(sigma d), y ≠ pts₁ i := by
        rw [ae_iff]; simp only [not_not]; exact hsing (pts₁ i)
      have haesm : AEStronglyMeasurable (fun y : S d => E₂.indicator (K_sh (R • (pts₁ i : Amb d))) (R • (y : Amb d))) (sigma d) := by
        have heq : (fun y : S d => E₂.indicator (K_sh (R • (pts₁ i : Amb d))) (R • (y : Amb d))) =
            fun y : S d => stressChi ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ *
              E₂.indicator (K (R • (pts₁ i : Amb d))) (R • (y : Amb d)) := by
          ext y; by_cases hy : R • (y : Amb d) ∈ E₂ <;> simp [K_sh, Set.indicator, hi, hy]
        rw [heq]
        exact ((stressChi_contDiff.continuous.comp
          (continuous_norm.comp (continuous_const.sub (continuous_subtype_val.const_smul R)))).aestronglyMeasurable).mul
          (hKm1 (pts₁ i))
      refine ((hr_int.1 (pts₁ i)).const_mul M_sh).mono' haesm ?_
      filter_upwards [hne_ae] with y hy
      by_cases hy2 : R • (y : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem hy2, Set.indicator_of_mem hy2]; dsimp only [K_sh]
        simp only [hi, hy2, and_self, ite_true, Real.norm_eq_abs, abs_mul, abs_of_nonneg (stressChi_nonneg _)]
        calc stressChi ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ * |K (R • (pts₁ i : Amb d)) (R • (y : Amb d))|
            ≤ 1 * (M_sh * ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ ^ (-s)) :=
              mul_le_mul (stressChi_le_one _) (hK_dom (pts₁ i) y hi hy2 hy.symm) (abs_nonneg _) zero_le_one
          _ = M_sh * ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ ^ (-s) := one_mul _
      · rw [Set.indicator_of_notMem hy2, Set.indicator_of_notMem hy2, norm_zero, mul_zero]
    · have h0 : (fun y : S d => E₂.indicator (K_sh (R • (pts₁ i : Amb d))) (R • (y : Amb d))) = 0 := by
        ext y; by_cases hy : R • (y : Amb d) ∈ E₂ <;> simp [K_sh, Set.indicator, hi, hy]
      rw [h0]; exact integrable_zero _ _ _
  have hKsh_i2 : ∀ j : Fin n₂, Integrable (fun y : S d => E₁.indicator (fun a => K_sh a (R • (pts₂ j : Amb d))) (R • (y : Amb d))) (sigma d) := by
    intro j
    by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
    · have hne_ae : ∀ᵐ y : S d ∂(sigma d), y ≠ pts₂ j := by
        rw [ae_iff]; simp only [not_not]; exact hsing (pts₂ j)
      have haesm : AEStronglyMeasurable (fun y : S d => E₁.indicator (fun a => K_sh a (R • (pts₂ j : Amb d))) (R • (y : Amb d))) (sigma d) := by
        have heq : (fun y : S d => E₁.indicator (fun a => K_sh a (R • (pts₂ j : Amb d))) (R • (y : Amb d))) =
            fun y : S d => stressChi ‖R • (y : Amb d) - R • (pts₂ j : Amb d)‖ *
              E₁.indicator (fun a => K a (R • (pts₂ j : Amb d))) (R • (y : Amb d)) := by
          ext y; by_cases hy : R • (y : Amb d) ∈ E₁ <;> simp [K_sh, Set.indicator, hj, hy]
        rw [heq]
        exact ((stressChi_contDiff.continuous.comp
          (continuous_norm.comp ((continuous_subtype_val.const_smul R).sub continuous_const))).aestronglyMeasurable).mul
          (hKm2 (pts₂ j))
      refine ((hr_int.2.1 (pts₂ j)).const_mul M_sh).mono' haesm ?_
      filter_upwards [hne_ae] with y hy
      by_cases hy1 : R • (y : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem hy1, Set.indicator_of_mem hy1]; dsimp only [K_sh]
        simp only [hy1, hj, and_self, ite_true, Real.norm_eq_abs, abs_mul, abs_of_nonneg (stressChi_nonneg _)]
        calc stressChi ‖R • (y : Amb d) - R • (pts₂ j : Amb d)‖ * |K (R • (y : Amb d)) (R • (pts₂ j : Amb d))|
            ≤ 1 * (M_sh * ‖R • (y : Amb d) - R • (pts₂ j : Amb d)‖ ^ (-s)) :=
              mul_le_mul (stressChi_le_one _) (hK_dom y (pts₂ j) hy1 hj hy) (abs_nonneg _) zero_le_one
          _ = M_sh * ‖R • (y : Amb d) - R • (pts₂ j : Amb d)‖ ^ (-s) := one_mul _
      · rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy1, norm_zero, mul_zero]
    · have h0 : (fun y : S d => E₁.indicator (fun a => K_sh a (R • (pts₂ j : Amb d))) (R • (y : Amb d))) = 0 := by
        ext y; by_cases hy : R • (y : Amb d) ∈ E₁ <;> simp [K_sh, Set.indicator, hj, hy]
      rw [h0]; exact integrable_zero _ _ _
  have hKsh_ip : Integrable (fun p : S d × S d =>
      E₁.indicator (fun a => E₂.indicator (K_sh a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)))
      ((sigma d).prod (sigma d)) := by
    have hdiag_zero : ((sigma d).prod (sigma d)) {p : S d × S d | p.1 = p.2} = 0 := by
      have hm : MeasurableSet {p : S d × S d | p.1 = p.2} :=
        isClosed_eq continuous_fst continuous_snd |>.measurableSet
      rw [Measure.prod_apply hm]
      have hsec : ∀ a : S d, sigma d (Prod.mk a ⁻¹' {p : S d × S d | p.1 = p.2}) = 0 := fun a => by
        have : Prod.mk a ⁻¹' {p : S d × S d | p.1 = p.2} = ({a} : Set (S d)) := by ext b; simp [eq_comm]
        rw [this, hsing]
      exact (lintegral_congr hsec).trans lintegral_zero
    have hne_ae : ∀ᵐ p : S d × S d ∂((sigma d).prod (sigma d)), p.1 ≠ p.2 := by
      rw [ae_iff]; simpa only [not_not] using hdiag_zero
    have haesm : AEStronglyMeasurable (fun p : S d × S d =>
        E₁.indicator (fun a => E₂.indicator (K_sh a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)))
        ((sigma d).prod (sigma d)) := by
      have heq : (fun p : S d × S d =>
          E₁.indicator (fun a => E₂.indicator (K_sh a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) =
          fun p : S d × S d => stressChi ‖R • (p.1 : Amb d) - R • (p.2 : Amb d)‖ *
            E₁.indicator (fun a => E₂.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)) := by
        ext p; by_cases h1 : R • (p.1 : Amb d) ∈ E₁ <;> by_cases h2 : R • (p.2 : Amb d) ∈ E₂ <;>
          simp [K_sh, Set.indicator, h1, h2]
      rw [heq]
      exact ((stressChi_contDiff.continuous.comp
        (continuous_norm.comp (((continuous_subtype_val.const_smul R).comp continuous_fst).sub
          ((continuous_subtype_val.const_smul R).comp continuous_snd)))).aestronglyMeasurable).mul hKmp
    refine (hr_int.2.2.const_mul M_sh).mono' haesm ?_
    filter_upwards [hne_ae] with p hp
    by_cases h1 : R • (p.1 : Amb d) ∈ E₁
    · by_cases h2 : R • (p.2 : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        dsimp only [K_sh]; simp only [h1, h2, and_self, ite_true, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (stressChi_nonneg _)]
        calc stressChi ‖R • (p.1 : Amb d) - R • (p.2 : Amb d)‖ * |K (R • (p.1 : Amb d)) (R • (p.2 : Amb d))|
            ≤ 1 * (M_sh * ‖R • (p.1 : Amb d) - R • (p.2 : Amb d)‖ ^ (-s)) :=
              mul_le_mul (stressChi_le_one _) (hK_dom p.1 p.2 h1 h2 hp) (abs_nonneg _) zero_le_one
          _ = M_sh * ‖R • (p.1 : Amb d) - R • (p.2 : Amb d)‖ ^ (-s) := one_mul _
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_mem h1, Set.indicator_of_notMem h2, norm_zero, mul_zero]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, norm_zero, mul_zero]
  have hsum_cont : Continuous (Function.uncurry fun a b : Amb d => ∑ k ∈ Finset.range M, Hk k a b) := by
    have heq : (Function.uncurry fun a b : Amb d => ∑ k ∈ Finset.range M, Hk k a b) =
        fun p : Amb d × Amb d => ∑ k ∈ Finset.range M, Function.uncurry (Hk k) p := rfl
    rw [heq]; exact continuous_finsetSum _ fun k hk => (hK_shells k hk).1.continuous
  have hsum_int := integrable_cont_prod_sigma (N := N) hE₁.1 hE₂.1 hsum_cont
  have hsplit : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K =
      ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K_sh +
      ∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (Hk k) :=
    hcongr.trans <|
      (ptsDoubleOn_add (K₁ := K_sh) (K₂ := fun a b => ∑ k ∈ Finset.range M, Hk k a b)
        hKsh_i1 (fun i => hsum_int.1 (pts₁ i)) hKsh_i2 (fun j => hsum_int.2.1 (pts₂ j))
        hKsh_ip hsum_int.2.2).trans <|
      congr_arg (ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K_sh + ·) <|
        ptsDoubleOn_finset_sum_cont hE₁.1 hE₂.1 (Finset.range M) Hk (fun k hk => (hK_shells k hk).1.continuous)
  -- Step 2: Short-range bound via `ptsDoubleOn_short_dominated_bound`
  have hcard1 : ((Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁)).card : ℝ) ≤
      C_bp * (1 / r_c) ^ d * W ^ d := by
    set I₁ := Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁)
    set F₁ : Finset (S d) := I₁.image pts₁
    have hinj : Set.InjOn pts₁ (I₁ : Set (Fin n₁)) := by
      intro i hi j hj hij
      by_contra hne
      have hsep := hsep₁ i j hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      rw [hij, sub_self, norm_zero] at hsep; linarith
    have hceq : I₁.card = F₁.card := (Finset.card_image_of_injOn hinj).symm
    rw [hceq]
    refine (hbp hz hUz hR_pos hW_pos hW_lt_cea.le hrc_pos (by linarith [min_le_right c_sep (1 : ℝ)]) F₁
      (fun a ha => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; exact hE₁_sub (Finset.mem_filter.mp hi).2)
      (fun a ha b hb hab => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hne : i ≠ j := fun h => hab (by rw [h])
        have hsep := hsep₁ i j hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        exact le_trans (min_le_left c_sep 1) hsep)).trans_eq ?_
    rw [div_eq_mul_inv, mul_pow, inv_pow, one_div]; ring
  have hcard2 : ((Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂)).card : ℝ) ≤
      C_bp * (1 / r_c) ^ d * W ^ d := by
    set I₂ := Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂)
    set F₂ : Finset (S d) := I₂.image pts₂
    have hinj : Set.InjOn pts₂ (I₂ : Set (Fin n₂)) := by
      intro i hi j hj hij
      by_contra hne
      have hsep := hsep₂ i j hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      rw [hij, sub_self, norm_zero] at hsep; linarith
    have hceq : I₂.card = F₂.card := (Finset.card_image_of_injOn hinj).symm
    rw [hceq]
    refine (hbp hz hUz hR_pos hW_pos hW_lt_cea.le hrc_pos (by linarith [min_le_right c_sep (1 : ℝ)]) F₂
      (fun a ha => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; exact hE₂_sub (Finset.mem_filter.mp hi).2)
      (fun a ha b hb hab => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hne : i ≠ j := fun h => hab (by rw [h])
        have hsep := hsep₂ i j hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        exact le_trans (min_le_left c_sep 1) hsep)).trans_eq ?_
    rw [div_eq_mul_inv, mul_pow, inv_pow, one_div]; ring
  have hvol1 : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ E₁} ≤ C_vol * W ^ d := by
    have hsub : {y : S d | R • (y : Amb d) ∈ E₁} ⊆ {y : S d | R • (y : Amb d) ∈ eaBall d z U R W} :=
      fun y hy => hE₁_sub hy
    have hle := measureReal_mono hsub (measure_ne_top (sigma d) _)
    calc (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ E₁}
        ≤ (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ eaBall d z U R W} :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)
      _ = C_vol * W ^ d := by rw [eaBall_N_sigma_real hd hN hz hUz hW_pos.le hW_lt_cea]
  have hshort_val : |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K_sh| ≤ C_s * M_sh * W ^ d := by
    have hbd := hshort_bd hN hE₁.1 hE₂.1 (by positivity) (by positivity) (by positivity) hM_sh (K_sh := K_sh)
      (fun y₁ y₂ hy₁ hy₂ hne => by
        simp only [K_sh, hy₁, hy₂, and_self, ite_true, abs_mul, abs_of_nonneg (stressChi_nonneg _)]
        calc stressChi ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ * |K (R • (y₁ : Amb d)) (R • (y₂ : Amb d))|
            ≤ stressChi ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ *
              (M_sh * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s)) :=
              mul_le_mul_of_nonneg_left (hK_dom y₁ y₂ hy₁ hy₂ hne) (stressChi_nonneg _)
          _ = M_sh * shortRieszK s (R • (y₁ : Amb d) - R • (y₂ : Amb d)) := by unfold shortRieszK; ring)
      hsep₁ hsep₂ hsep₁₂ hcard1 hcard2 hvol1
    exact hbd.trans_eq (by dsimp only [C_s]; ring)
  -- Step 3: Dyadic shell sum via `ptsDoubleOn_biv_shell_bound`
  have hshell_each : ∀ k ∈ Finset.range M,
      |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (Hk k)| ≤
        C_bsh * C₁ * C₂ * M_K * C_bp' * (if q then 2 * (W ^ (d - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp))
          else W ^ d * ((2 : ℝ) ^ k) ^ (-a_exp)) := by
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    set rk : ℝ := (2 : ℝ) ^ (k + 1)
    have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
    have hrk_pos : 0 < rk := by linarith
    have hrk_le : rk ≤ 32 * W := (pow_le_pow_right₀ (by norm_num) hkM).trans h2M_le
    have h8rk_3R : 8 * rk ≤ 3 * R := by
      have h256 : 256 * W ≤ R := by
        have := mul_le_mul_of_nonneg_right hc'_le8 hR_pos.le
        linarith [hWR]
      linarith [hrk_le, h256]
    have hnet : ∀ A : Finset (S d),
        (∀ a ∈ A, a ∈ {y : S d | R • (y : Amb d) ∈ E₁ ∧
          ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂ ∧ ‖R • (y : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * rk}) →
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → rk / R ≤ ‖(a : Amb d) - (b : Amb d)‖) →
        (A.card : ℝ) ≤ C_bp' * (W / rk) ^ d := by
      intro A hAm hAs
      by_cases hr4W : rk ≤ 4 * W
      · have hpk := hbp hz hUz hR_pos hW_pos hW_lt_cea.le hrk_pos hr4W A
          (fun a ha => hE₁_sub (hAm a ha).1)
          (fun a ha b hb hab => by
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
            have hs := mul_le_mul_of_nonneg_left (hAs a ha b hb hab) hR_pos.le
            rwa [mul_div_cancel₀ _ hR_pos.ne'] at hs)
        exact hpk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · push Not at hr4W
        have hcard1 : A.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          by_contra hab
          have ha' := hE₁_sub (hAm a ha).1; have hb' := hE₁_sub (hAm b hb).1
          rw [eaBall_eq_ellipsoidCut_zero] at ha' hb'
          have hda := ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 ha'
          have hdb := ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 hb'
          have htri := norm_sub_le (R • (a : Amb d) - R • z) (R • (b : Amb d) - R • z)
          have hsub : R • (a : Amb d) - R • z - (R • (b : Amb d) - R • z) = R • (a : Amb d) - R • (b : Amb d) := by abel
          rw [hsub] at htri
          have hs := mul_le_mul_of_nonneg_left (hAs a ha b hb hab) hR_pos.le
          rw [mul_div_cancel₀ _ hR_pos.ne'] at hs
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos] at htri
          linarith
        have h1 : (A.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
        have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ d * (W / rk) ^ d := by
          rw [← mul_pow]; refine one_le_pow₀ ?_; rw [mul_div_assoc', le_div_iff₀ hrk_pos]; linarith
        exact h1.trans (h32.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    have hHk_info := hK_shells k hk
    have hbd := hbsh hN hp_pos.le hE₁ hE₂
      (r := rk) (M_H := M_K * (if q then rk / W else 1) * rk ^ (-s)) (N_net := C_bp' * (W / rk) ^ d)
      hrk1 h8rk_3R
      (by
        have hqnn : 0 ≤ (if q then rk / W else 1) := by cases q <;> positivity
        positivity)
      (by positivity)
      hHk_info.1
      (fun a => by rw [sub_self, norm_zero, zero_div, shellBump_zero_of_abs_le_half (r := 0) (by norm_num), zero_mul])
      (fun a b hab => by
        have h2 : 2 ≤ |‖a - b‖ / rk| := by
          rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hrk_pos.le), le_div_iff₀ hrk_pos]; linarith
        rw [shellBump_zero_of_two_le_abs h2, zero_mul])
      hHk_info.2 hnet
    have hC1 := hE₁.2.1; have hC2 := hE₂.2.1
    refine hbd.trans ?_
    have hpow_d : (W / rk) ^ d = W ^ d * rk ^ (-(d : ℝ)) := by
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast rk d, ← Real.rpow_neg hrk_pos.le]
    cases q
    · simp only [Bool.false_eq_true, ite_false, mul_one]
      have hexp : rk ^ (-s) * rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p)) = rk ^ (-a_exp) := by
        rw [← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]; congr 1; dsimp only [a_exp]; ring
      have hrk_le_k : rk ^ (-a_exp) ≤ ((2 : ℝ) ^ k) ^ (-a_exp) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by linarith)
      rw [hpow_d]
      calc C_bsh * C₁ * C₂ * (M_K * rk ^ (-s)) * (C_bp' * (W ^ d * rk ^ (-(d : ℝ)))) * rk ^ (2 * ((d : ℝ) - p))
          = C_bsh * C₁ * C₂ * M_K * C_bp' * (W ^ d * (rk ^ (-s) * rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p)))) := by ring
        _ = C_bsh * C₁ * C₂ * M_K * C_bp' * (W ^ d * rk ^ (-a_exp)) := by rw [hexp]
        _ ≤ C_bsh * C₁ * C₂ * M_K * C_bp' * (W ^ d * ((2 : ℝ) ^ k) ^ (-a_exp)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrk_le_k (by positivity)) (by positivity)
    · simp only [ite_true]
      have hW_split : W ^ d / W = W ^ (d - 1) := by
        obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
        simp only [Nat.succ_sub_one, pow_succ]; field_simp [hW_pos.ne']
      have hexp : rk * rk ^ (-s) * rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p)) = rk ^ (1 - a_exp) := by
        rw [show rk * rk ^ (-s) = rk ^ (1 + -s) by rw [Real.rpow_add hrk_pos, Real.rpow_one],
          ← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]
        congr 1; dsimp only [a_exp]; ring
      have hrk_le_2k : rk ^ (1 - a_exp) ≤ 2 * ((2 : ℝ) ^ k) ^ (1 - a_exp) := by
        have h2p : rk = 2 * (2 : ℝ) ^ k := by dsimp only [rk]; rw [pow_succ']
        rw [h2p, Real.mul_rpow (by norm_num) (by positivity)]
        have h2le : (2 : ℝ) ^ (1 - a_exp) ≤ 2 := by
          calc (2 : ℝ) ^ (1 - a_exp) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        exact mul_le_mul_of_nonneg_right h2le (by positivity)
      rw [hpow_d]
      calc C_bsh * C₁ * C₂ * (M_K * (rk / W) * rk ^ (-s)) * (C_bp' * (W ^ d * rk ^ (-(d : ℝ)))) *
            rk ^ (2 * ((d : ℝ) - p))
          = C_bsh * C₁ * C₂ * M_K * C_bp' * ((W ^ d / W) *
              (rk * rk ^ (-s) * rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p)))) := by ring
        _ = C_bsh * C₁ * C₂ * M_K * C_bp' * (W ^ (d - 1) * rk ^ (1 - a_exp)) := by rw [hW_split, hexp]
        _ ≤ C_bsh * C₁ * C₂ * M_K * C_bp' * (2 * (W ^ (d - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp))) := by
            have := mul_le_mul_of_nonneg_left hrk_le_2k (show 0 ≤ W ^ (d - 1) by positivity)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
  -- Step 4: Combine short + shells for both `q = false` and `q = true`
  have hC1 := hE₁.2.1; have hC2 := hE₂.2.1
  have hCs_le : C_s ≤ C_gen := (le_max_left _ _).trans (by dsimp only [C_gen]; linarith)
  have hCm0_le : C_m0 ≤ C_gen := ((le_max_left _ _).trans (le_max_right _ _)).trans (by dsimp only [C_gen]; linarith)
  have hCm1_le : C_m1 ≤ C_gen := ((le_max_right _ _).trans (le_max_right _ _)).trans (by dsimp only [C_gen]; linarith)
  rw [hsplit]
  cases q
  · simp only [Bool.false_eq_true, ite_false] at hshell_each ⊢
    have hsum_bd : |∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (Hk k)| ≤
        C_m0 * C₁ * C₂ * M_K * W ^ d := by
      calc |∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (Hk k)|
          ≤ ∑ k ∈ Finset.range M, |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (Hk k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range M, (C_bsh * C₁ * C₂ * M_K * C_bp' * (W ^ d * ((2 : ℝ) ^ k) ^ (-a_exp))) :=
            Finset.sum_le_sum hshell_each
        _ = (C_bsh * C₁ * C₂ * M_K * C_bp' * W ^ d) * ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (-a_exp) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (C_bsh * C₁ * C₂ * M_K * C_bp' * W ^ d) * C_dy :=
            mul_le_mul_of_nonneg_left (hdy M) (by positivity)
        _ = C_m0 * C₁ * C₂ * M_K * W ^ d := by dsimp only [C_m0]; ring
    calc |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K_sh +
            ∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (Hk k)|
        ≤ |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K_sh| +
          |∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (Hk k)| := abs_add_le _ _
      _ ≤ C_s * M_sh * W ^ d + C_m0 * C₁ * C₂ * M_K * W ^ d := by linarith
      _ ≤ C_gen * 1 * M_sh * W ^ d + C_gen * (C₁ * C₂) * M_K * W ^ d := by
          have h1 : C_s * M_sh * W ^ d ≤ C_gen * 1 * M_sh * W ^ d := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCs_le hM_sh) (by positivity)
          have h2 : C_m0 * C₁ * C₂ * M_K * W ^ d ≤ C_gen * (C₁ * C₂) * M_K * W ^ d := by
            have := mul_le_mul_of_nonneg_right hCm0_le (show 0 ≤ C₁ * C₂ * M_K * W ^ d by positivity)
            linarith
          linarith
      _ ≤ C_gen * (C₁ * C₂ + 1) * (M_sh + M_K) * W ^ d := by
          have hnn1 : 0 ≤ C_gen * (C₁ * C₂) * M_sh * W ^ d := by positivity
          have hnn2 : 0 ≤ C_gen * M_K * W ^ d := by positivity
          linarith
  · simp only [ite_true] at hshell_each ⊢
    have hsum_bd : |∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (Hk k)| ≤
        C_m1 * C₁ * C₂ * M_K * energyErr d a_exp W := by
      have hJ : ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (1 - a_exp) ≤ dyadicJ a_exp W := by
        unfold dyadicJ; linarith
      have hW_rpow : W ^ (d - 1) = W ^ ((d : ℝ) - 1) := by
        rw [← Real.rpow_natCast W (d - 1), Nat.cast_sub (by omega), Nat.cast_one]
      calc |∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (Hk k)|
          ≤ ∑ k ∈ Finset.range M, |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (Hk k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range M, (C_bsh * C₁ * C₂ * M_K * C_bp' * (2 * (W ^ (d - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp)))) :=
            Finset.sum_le_sum hshell_each
        _ = (2 * C_bsh * C₁ * C₂ * M_K * C_bp' * W ^ (d - 1)) * ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (1 - a_exp) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (2 * C_bsh * C₁ * C₂ * M_K * C_bp' * W ^ (d - 1)) * dyadicJ a_exp W :=
            mul_le_mul_of_nonneg_left hJ (by positivity)
        _ = C_m1 * C₁ * C₂ * M_K * energyErr d a_exp W := by
            unfold energyErr; rw [hW_rpow]; dsimp only [C_m1]; ring
    have hE_nn : 0 ≤ energyErr d a_exp W := by
      unfold energyErr; have := dyadicJ_ge_one a_exp W; positivity
    calc |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K_sh +
            ∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (Hk k)|
        ≤ |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K_sh| +
          |∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (Hk k)| := abs_add_le _ _
      _ ≤ C_s * M_sh * W ^ d + C_m1 * C₁ * C₂ * M_K * energyErr d a_exp W := by linarith
      _ ≤ C_gen * 1 * (M_sh * W ^ d) + C_gen * (C₁ * C₂) * (M_K * energyErr d a_exp W) := by
          have h1 : C_s * M_sh * W ^ d ≤ C_gen * 1 * (M_sh * W ^ d) := by
            rw [mul_one]; have := mul_le_mul_of_nonneg_right hCs_le (show 0 ≤ M_sh * W ^ d by positivity); linarith
          have h2 : C_m1 * C₁ * C₂ * M_K * energyErr d a_exp W ≤
              C_gen * (C₁ * C₂) * (M_K * energyErr d a_exp W) := by
            have := mul_le_mul_of_nonneg_right hCm1_le (show 0 ≤ C₁ * C₂ * M_K * energyErr d a_exp W by positivity)
            linarith
          linarith
      _ ≤ C_gen * (C₁ * C₂ + 1) * (M_sh * W ^ d + M_K * energyErr d a_exp' W) := by
          have ha_eq : a_exp' = a_exp := rfl
          rw [ha_eq]
          have hnn1 : 0 ≤ C_gen * (C₁ * C₂) * (M_sh * W ^ d) := by positivity
          have hnn2 : 0 ≤ C_gen * (M_K * energyErr d a_exp W) := by positivity
          linarith

/-! ## Section 3: Cross-Boundary, Thin-Shell, and Single-Point Near Riesz Bounds (S4) -/

/-- Volume of an `O(1)`-collar around the boundary of `ellipsoidCut` in `S_R^d`. -/
lemma ellipsoid_collar_volume_le {d : ℕ} (hd : 2 ≤ d) (K : ℕ) (K_w : ℝ) (hKw : 0 ≤ K_w) :
    ∃ C_col : ℝ, 0 < C_col ∧
      ∀ {N : ℕ} (_ : 2 ≤ N) {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (A : Fin K → (Ed d ≃L[ℝ] Ed d))
        (_ : ∀ k : Fin K, |LinearMap.det (A k).toLinearMap| = 1)
        (_ : ∀ k : Fin K, ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A k u‖ ∧ ‖A k u‖ ≤ 2 * ‖u‖),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let S_col : Set (Amb d) := {y : Amb d | ‖y - R • z‖ ≤ 4 * W ∧
          ∃ q : Fin (K + 1), |‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R y)‖ ^ 2 - W ^ 2| ≤ K_w * W}
        (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ S_col} ≤ C_col * W ^ ((d : ℝ) - 1) := by
  set vol1 : ℝ := volume.real (Metric.closedBall (0 : Ed d) 1)
  have hvol1 : 0 < vol1 := volume_real_unit_closedBall_ed_pos d
  set C_col : ℝ := (sphereArea d)⁻¹ * ((K + 1 : ℕ) : ℝ) * (d : ℝ) * vol1 *
    (1 + K_w) ^ (d - 1) * (2 * K_w + 1)
  refine ⟨C_col, by have := sphereArea_pos d; positivity,
    fun {N} hN {z} hz {U} hUz {W} hW1 hWR A hAdet hAbil => ?_⟩
  intro R S_col
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d := Part4aEqualAreaAndDiv.c_ea'_pos d hd
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le1 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
    unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
    have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Part4aEqualAreaAndDiv.delta_ea_le d hd])
    linarith
  have h4W_lt : 4 * W < Part4aEqualAreaAndDiv.c_ea' d * R := by nlinarith
  have h8W_lt_cea : 8 * W < Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith
  have hAext_det := extEllipsoids_det_one hAdet
  set U_col : Set (Ed d) := ⋃ q : Fin (K + 1),
    {u : Ed d | |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ K_w * W}
  have hU_meas : MeasurableSet U_col := MeasurableSet.iUnion fun q =>
    (isClosed_le (((((extEllipsoids A q).continuous.norm).pow 2).sub continuous_const).abs)
      continuous_const).measurableSet
  -- Every `y ∈ S d` with `R • y ∈ S_col` has `eaChartInv (R • y) ∈ U_col ∩ closedBall 0 (8 * W)`
  let fdom : Amb d → ℝ := fun y =>
    if y ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' (U_col ∩ Metric.closedBall (0 : Ed d) (8 * W))
    then 1 else 0
  have hfdom_supp : ∀ y : Amb d,
      y ∉ Part4aEqualAreaAndDiv.eaChart d z U R '' Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) →
      fdom y = 0 := by
    intro y hy; dsimp only [fdom]; split_ifs with hm
    · exfalso; apply hy; obtain ⟨u, hu, rfl⟩ := hm
      have hu8 : ‖u‖ ≤ 8 * W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
      exact ⟨u, by simp only [Metric.mem_ball, dist_zero_right]; linarith, rfl⟩
    · rfl
  have hsub_dom : {y : S d | R • (y : Amb d) ∈ S_col} ⊆
      {y : S d | R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R ''
        (U_col ∩ Metric.closedBall (0 : Ed d) (8 * W))} := by
    intro y hy
    have hy_norm : ‖R • (y : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, show ‖(y : Amb d)‖ = 1 by simp, mul_one]
    have hlt : ‖R • (y : Amb d) - R • z‖ < Part4aEqualAreaAndDiv.c_ea' d * R := by linarith [hy.1]
    have hinv := Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR_pos hy_norm hlt
    have hu_cb : Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)) ∈
        Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
      simp only [Metric.mem_closedBall, dist_zero_right]; exact hinv.2.le
    have h0_cb : (0 : Ed d) ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) :=
      Metric.mem_closedBall_self (by have := Part4aEqualAreaAndDiv.c_ea_pos d hd; positivity)
    have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos hu_cb h0_cb).1
    rw [hinv.1, Part4aEqualAreaAndDiv.eaChart_zero d hd z U R, sub_zero] at hbil
    obtain ⟨q, hq⟩ := hy.2
    exact ⟨_, ⟨Set.mem_iUnion.mpr ⟨q, hq⟩, by simp only [Metric.mem_closedBall, dist_zero_right]; linarith [hy.1]⟩, hinv.1⟩
  have hmeas_dom : MeasurableSet {y : S d | R • (y : Amb d) ∈
      Part4aEqualAreaAndDiv.eaChart d z U R '' (U_col ∩ Metric.closedBall (0 : Ed d) (8 * W))} := by
    have hU_closed : IsClosed U_col := isClosed_iUnion_of_finite fun q =>
      isClosed_le (((((extEllipsoids A q).continuous.norm).pow 2).sub continuous_const).abs) continuous_const
    have hK_cpt : IsCompact (U_col ∩ Metric.closedBall (0 : Ed d) (8 * W)) :=
      (isCompact_closedBall (0 : Ed d) (8 * W)).of_isClosed_subset
        (hU_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
    obtain ⟨_, _, hchart_cd⟩ := Part4aEqualAreaAndDiv.eaChart_contDiff_bounds d hd 0
    have hchart_cont : ContinuousOn (Part4aEqualAreaAndDiv.eaChart d z U R)
        (U_col ∩ Metric.closedBall (0 : Ed d) (8 * W)) := fun u hu =>
      (hchart_cd hz hUz hR_pos (by
        have hu8 : ‖u‖ ≤ 8 * W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
        simp only [Metric.mem_closedBall, dist_zero_right]; linarith)).1.continuousAt.continuousWithinAt
    exact (continuous_subtype_val.const_smul R).measurable
      (hK_cpt.image_of_continuousOn hchart_cont).isClosed.measurableSet
  have hreal_le : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ S_col} ≤
      (N : ℝ) * ∫ y : S d, fdom (R • (y : Amb d)) ∂(sigma d) := by
    have hmono := measureReal_mono hsub_dom (measure_ne_top (sigma d) _)
    have hint_eq : ∫ y : S d, fdom (R • (y : Amb d)) ∂(sigma d) =
        (sigma d).real {y : S d | R • (y : Amb d) ∈
          Part4aEqualAreaAndDiv.eaChart d z U R '' (U_col ∩ Metric.closedBall (0 : Ed d) (8 * W))} := by
      have hind : (fun y : S d => fdom (R • (y : Amb d))) =
          {y : S d | R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R ''
            (U_col ∩ Metric.closedBall (0 : Ed d) (8 * W))}.indicator (fun _ => (1 : ℝ)) := by
        ext y; simp [fdom, Set.indicator]
      rw [hind, integral_indicator_const (1 : ℝ) hmeas_dom, smul_eq_mul, mul_one]
    rw [hint_eq]; exact mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg N)
  refine hreal_le.trans ?_
  rw [eaChart_N_sigma_integral hd hN hz hUz hfdom_supp]
  have hmeas_ball : ∀ u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
      fdom (Part4aEqualAreaAndDiv.eaChart d z U R u) =
        ((U_col ∩ Metric.closedBall (0 : Ed d) (8 * W)).indicator (fun _ => (1 : ℝ))) u := by
    intro u hu
    have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) :=
      Metric.ball_subset_closedBall hu
    have hiff : Part4aEqualAreaAndDiv.eaChart d z U R u ∈
        Part4aEqualAreaAndDiv.eaChart d z U R '' (U_col ∩ Metric.closedBall (0 : Ed d) (8 * W)) ↔
        u ∈ U_col ∩ Metric.closedBall (0 : Ed d) (8 * W) := by
      constructor
      · rintro ⟨u', hu', hu_eq⟩
        have hu'_cb : u' ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
          simp only [Metric.mem_closedBall, dist_zero_right]
          have : ‖u'‖ ≤ 8 * W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu'.2
          linarith
        have huu' : u = u' := by
          rw [← Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu_cb,
            ← Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu'_cb, hu_eq]
        exact huu' ▸ hu'
      · exact fun h => ⟨u, h, rfl⟩
    dsimp only [fdom]
    by_cases hmem : u ∈ U_col ∩ Metric.closedBall (0 : Ed d) (8 * W)
    · have hm' := hiff.mpr hmem
      rw [Set.indicator_of_mem hmem]; simp only [hm', ite_true]
    · have hm' : Part4aEqualAreaAndDiv.eaChart d z U R u ∉
          Part4aEqualAreaAndDiv.eaChart d z U R '' (U_col ∩ Metric.closedBall (0 : Ed d) (8 * W)) :=
        fun h => hmem (hiff.mp h)
      rw [Set.indicator_of_notMem hmem]; simp only [hm', ite_false]
  have hfin_u : volume (U_col ∩ Metric.closedBall (0 : Ed d) (8 * W)) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne
  have hint_ind : Integrable ((U_col ∩ Metric.closedBall (0 : Ed d) (8 * W)).indicator (fun _ => (1 : ℝ)))
      (volume : Measure (Ed d)) :=
    (integrable_indicator_iff (hU_meas.inter Metric.isClosed_closedBall.measurableSet)).mpr
      (integrableOn_const hfin_u)
  have hint_eq_u : ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
      fdom (Part4aEqualAreaAndDiv.eaChart d z U R u) ≤
      volume.real (U_col ∩ Metric.closedBall (0 : Ed d) (8 * W)) := by
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hmeas_ball]
    refine (setIntegral_le_integral (s := Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R))
      hint_ind (Eventually.of_forall fun u =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) u)).trans_eq ?_
    rw [integral_indicator_const (1 : ℝ) (hU_meas.inter Metric.isClosed_closedBall.measurableSet),
      smul_eq_mul, mul_one]
  -- Bound `volume.real (U_col ∩ closedBall 0 (8 * W))` by union over `q : Fin (K + 1)`
  have hvol_q : ∀ q : Fin (K + 1),
      volume.real {u : Ed d | |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ K_w * W} ≤
        (d : ℝ) * vol1 * (1 + K_w) ^ (d - 1) * (2 * K_w + 1) * W ^ ((d : ℝ) - 1) := by
    intro q
    set Aq := extEllipsoids A q
    set R1 : ℝ := max 0 (W - K_w)
    set R2 : ℝ := W + K_w
    set Tq : Set (Ed d) := {v : Ed d | R1 ≤ ‖v‖ ∧ ‖v‖ ≤ R2}
    have hsub : {u : Ed d | |‖Aq u‖ ^ 2 - W ^ 2| ≤ K_w * W} ⊆ Aq ⁻¹' Tq := by
      intro u hu
      have h2 : |‖Aq u‖ - W| * (‖Aq u‖ + W) ≤ K_w * W := by
        have heq : (‖Aq u‖ - W) * (‖Aq u‖ + W) = ‖Aq u‖ ^ 2 - W ^ 2 := by ring
        rw [← abs_of_nonneg (show 0 ≤ ‖Aq u‖ + W by positivity), ← abs_mul, heq]
        exact hu
      have habs : |‖Aq u‖ - W| ≤ K_w := by
        by_contra hgt; push Not at hgt
        have : K_w * W < |‖Aq u‖ - W| * (‖Aq u‖ + W) := by nlinarith [norm_nonneg (Aq u)]
        linarith
      exact ⟨max_le (norm_nonneg _) (by linarith [(abs_le.mp habs).1]), by linarith [(abs_le.mp habs).2]⟩
    have hTq_fin : volume Tq ≠ ⊤ :=
      ((measure_mono (fun v hv => by
        simpa [Metric.mem_closedBall, dist_zero_right] using hv.2 : Tq ⊆ Metric.closedBall (0 : Ed d) R2)).trans_lt
        measure_closedBall_lt_top).ne
    have hpre_eq : volume (Aq ⁻¹' Tq) = volume Tq := by
      rw [Measure.addHaar_preimage_continuousLinearEquiv]
      have hdet_mul : LinearMap.det Aq.toLinearMap * LinearMap.det Aq.symm.toLinearMap = 1 := by
        rw [← LinearMap.det_comp]
        have hcomp : Aq.toLinearMap.comp Aq.symm.toLinearMap = LinearMap.id := by ext v; simp
        rw [hcomp, LinearMap.det_id]
      have hdet_symm : |LinearMap.det Aq.symm.toLinearMap| = 1 := by
        have h1 : |LinearMap.det Aq.toLinearMap| * |LinearMap.det Aq.symm.toLinearMap| = 1 := by
          rw [← abs_mul, hdet_mul, abs_one]
        rw [hAext_det q, one_mul] at h1; exact h1
      rw [hdet_symm, ENNReal.ofReal_one, one_mul]
    have hle1 : volume.real {u : Ed d | |‖Aq u‖ ^ 2 - W ^ 2| ≤ K_w * W} ≤ volume.real Tq := by
      unfold Measure.real; rw [← hpre_eq]
      exact ENNReal.toReal_mono (hpre_eq.symm ▸ hTq_fin) (measure_mono hsub)
    have hR1_le_R2 : R1 ≤ R2 := max_le (by dsimp only [R2]; linarith) (by dsimp only [R2]; linarith)
    have hann := volume_sphere_annulus_ed_le d (by omega) (le_max_left 0 _) hR1_le_R2
    have hR2_le : R2 ≤ (1 + K_w) * W := by dsimp only [R2]; nlinarith
    have hdiff_le : R2 - R1 ≤ 2 * K_w + 1 := by
      have h1 : W - K_w ≤ R1 := le_max_right _ _
      dsimp only [R2]; linarith
    refine (hle1.trans hann).trans ?_
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hpow : R2 ^ (d - 1) ≤ (1 + K_w) ^ (d - 1) * W ^ ((d : ℝ) - 1) := by
      calc R2 ^ (d - 1) ≤ ((1 + K_w) * W) ^ (d - 1) := pow_le_pow_left₀ (by dsimp only [R2]; linarith) hR2_le _
        _ = (1 + K_w) ^ (d - 1) * W ^ (d - 1) := mul_pow _ _ _
        _ = (1 + K_w) ^ (d - 1) * W ^ ((d : ℝ) - 1) := by rw [← Real.rpow_natCast W (d - 1), hd1]
    calc (d : ℝ) * vol1 * R2 ^ (d - 1) * (R2 - R1)
        ≤ (d : ℝ) * vol1 * ((1 + K_w) ^ (d - 1) * W ^ ((d : ℝ) - 1)) * (2 * K_w + 1) := by
          gcongr
      _ = (d : ℝ) * vol1 * (1 + K_w) ^ (d - 1) * (2 * K_w + 1) * W ^ ((d : ℝ) - 1) := by ring
  have hvol_U : volume.real (U_col ∩ Metric.closedBall (0 : Ed d) (8 * W)) ≤
      ((K + 1 : ℕ) : ℝ) * ((d : ℝ) * vol1 * (1 + K_w) ^ (d - 1) * (2 * K_w + 1) * W ^ ((d : ℝ) - 1)) := by
    have hsub : U_col ∩ Metric.closedBall (0 : Ed d) (8 * W) ⊆
        ⋃ q ∈ (Finset.univ : Finset (Fin (K + 1))),
          {u : Ed d | |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ K_w * W} := by
      intro u hu; obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hu.1
      exact Set.mem_biUnion (Finset.mem_univ q) hq
    have hfin_uni : volume (⋃ q ∈ (Finset.univ : Finset (Fin (K + 1))),
        {u : Ed d | |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ K_w * W}) ≠ ⊤ := by
      refine ne_of_lt ((measure_biUnion_finset_le _ _).trans_lt ?_)
      refine ENNReal.sum_lt_top.mpr fun q _ => ?_
      set Aq := extEllipsoids A q
      have hsub_q : {u : Ed d | |‖Aq u‖ ^ 2 - W ^ 2| ≤ K_w * W} ⊆
          Metric.closedBall (0 : Ed d) (2 * (W + K_w)) := by
        intro u hu
        have h2 : |‖Aq u‖ - W| * (‖Aq u‖ + W) ≤ K_w * W := by
          have heq : (‖Aq u‖ - W) * (‖Aq u‖ + W) = ‖Aq u‖ ^ 2 - W ^ 2 := by ring
          rw [← abs_of_nonneg (show 0 ≤ ‖Aq u‖ + W by positivity), ← abs_mul, heq]; exact hu
        have habs : |‖Aq u‖ - W| ≤ K_w := by
          by_contra hgt; push Not at hgt
          have : K_w * W < |‖Aq u‖ - W| * (‖Aq u‖ + W) := by nlinarith [norm_nonneg (Aq u)]
          linarith
        have hbil := (extEllipsoids_bilip hAbil q u).1
        simp only [Metric.mem_closedBall, dist_zero_right]; linarith [(abs_le.mp habs).2]
      exact (measure_mono hsub_q).trans_lt measure_closedBall_lt_top
    calc volume.real (U_col ∩ Metric.closedBall (0 : Ed d) (8 * W))
        ≤ volume.real (⋃ q ∈ (Finset.univ : Finset (Fin (K + 1))),
            {u : Ed d | |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ K_w * W}) := measureReal_mono hsub hfin_uni
      _ ≤ ∑ q : Fin (K + 1), volume.real {u : Ed d | |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ K_w * W} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _q : Fin (K + 1), ((d : ℝ) * vol1 * (1 + K_w) ^ (d - 1) * (2 * K_w + 1) * W ^ ((d : ℝ) - 1)) :=
          Finset.sum_le_sum fun q _ => hvol_q q
      _ = ((K + 1 : ℕ) : ℝ) * ((d : ℝ) * vol1 * (1 + K_w) ^ (d - 1) * (2 * K_w + 1) * W ^ ((d : ℝ) - 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc (sphereArea d)⁻¹ * ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
        fdom (Part4aEqualAreaAndDiv.eaChart d z U R u)
      ≤ (sphereArea d)⁻¹ * volume.real (U_col ∩ Metric.closedBall (0 : Ed d) (8 * W)) :=
        mul_le_mul_of_nonneg_left hint_eq_u (inv_nonneg.mpr (sphereArea_pos d).le)
    _ ≤ (sphereArea d)⁻¹ * (((K + 1 : ℕ) : ℝ) *
          ((d : ℝ) * vol1 * (1 + K_w) ^ (d - 1) * (2 * K_w + 1) * W ^ ((d : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hvol_U (inv_nonneg.mpr (sphereArea_pos d).le)
    _ = C_col * W ^ ((d : ℝ) - 1) := by dsimp only [C_col]; ring

private lemma cross_collar_of_mem_diff {d K : ℕ} (hd : 2 ≤ d)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {R W : ℝ} (hR_pos : 0 < R) (hW_pos : 0 < W)
    (hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R)
    (h4W_lt : 4 * W < Part4aEqualAreaAndDiv.c_ea' d * R)
    (A : Fin K → (Ed d ≃L[ℝ] Ed d))
    (hAext_bil : ∀ q : Fin (K + 1), ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖extEllipsoids A q u‖ ∧ ‖extEllipsoids A q u‖ ≤ 2 * ‖u‖)
    {y₁ y₂ : S d} {t : ℝ} (ht : 0 < t) (ht2W : t ≤ 2 * W)
    (hy₁D : R • (y₁ : Amb d) ∈ ellipsoidCut d z U R W K A)
    (hy₂Dc : R • (y₂ : Amb d) ∈ (ellipsoidCut d z U R W K A)ᶜ)
    (hdist : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ t) :
    ‖R • (y₁ : Amb d) - R • z‖ ≤ 2 * W ∧ ‖R • (y₂ : Amb d) - R • z‖ ≤ 4 * W ∧
    (∃ q : Fin (K + 1),
      |‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y₁ : Amb d)))‖ ^ 2 - W ^ 2| ≤
        8 * W * t ∧
      |‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y₂ : Amb d)))‖ ^ 2 - W ^ 2| ≤
        (8 * W + 16 * t) * t) := by
  have h1_ball : ‖R • (y₁ : Amb d) - R • z‖ ≤ 2 * W :=
    ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_le_cea K A hy₁D
  have h2_ball : ‖R • (y₂ : Amb d) - R • z‖ ≤ 4 * W := by
    have htri := norm_add_le (R • (y₂ : Amb d) - R • (y₁ : Amb d)) (R • (y₁ : Amb d) - R • z)
    rw [sub_add_sub_cancel, norm_sub_rev (R • (y₂ : Amb d)) (R • (y₁ : Amb d))] at htri; linarith
  refine ⟨h1_ball, h2_ball, ?_⟩
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := hy₁D
  have hu₁_cb : u₁ ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
    simp only [Metric.mem_closedBall, dist_zero_right]; exact le_trans hu₁.1 hW_le_cea
  have hu₁_inv : Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y₁ : Amb d)) = u₁ := by
    rw [← hu₁_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu₁_cb
  have hy₂_norm : ‖R • (y₂ : Amb d)‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, show ‖(y₂ : Amb d)‖ = 1 by simp, mul_one]
  have hinv₂ := Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR_pos hy₂_norm (by linarith)
  set u₂ : Ed d := Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y₂ : Amb d))
  have hu₂_cb : u₂ ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
    simp only [Metric.mem_closedBall, dist_zero_right]; exact hinv₂.2.le
  have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos hu₁_cb hu₂_cb).1
  rw [hu₁_eq, hinv₂.1] at hbil
  have hu₁_all : ∀ q : Fin (K + 1), ‖extEllipsoids A q u₁‖ ≤ W :=
    Fin.forall_fin_succ.mpr ⟨by simpa [extEllipsoids] using hu₁.1, hu₁.2⟩
  have hu₂_not : ¬ (∀ q : Fin (K + 1), ‖extEllipsoids A q u₂‖ ≤ W) := by
    intro hall; apply hy₂Dc
    have h1 := Fin.forall_fin_succ.mp hall
    exact ⟨u₂, ⟨by simpa [extEllipsoids] using h1.1, h1.2⟩, hinv₂.1⟩
  push Not at hu₂_not
  obtain ⟨q, hq⟩ := hu₂_not
  refine ⟨q, ?_, ?_⟩
  · rw [hu₁_inv]
    have hBq_diff : ‖extEllipsoids A q u₂ - extEllipsoids A q u₁‖ ≤ 4 * t := by
      rw [← map_sub]; have := (hAext_bil q (u₂ - u₁)).2; rw [norm_sub_rev u₂ u₁] at this; linarith
    have hdiff1 : W - ‖extEllipsoids A q u₁‖ ≤ 4 * t := by
      have htri := norm_add_le (extEllipsoids A q u₂ - extEllipsoids A q u₁) (extEllipsoids A q u₁)
      rw [sub_add_cancel] at htri; linarith
    have hle : ‖extEllipsoids A q u₁‖ ≤ W := hu₁_all q
    have hsq : ‖extEllipsoids A q u₁‖ ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [abs_of_nonpos (by linarith)]
    have hfac : -(‖extEllipsoids A q u₁‖ ^ 2 - W ^ 2) = (W - ‖extEllipsoids A q u₁‖) * (W + ‖extEllipsoids A q u₁‖) := by ring
    rw [hfac]; nlinarith [norm_nonneg (extEllipsoids A q u₁)]
  · have hBq_diff : ‖extEllipsoids A q u₂ - extEllipsoids A q u₁‖ ≤ 4 * t := by
      rw [← map_sub]; have := (hAext_bil q (u₂ - u₁)).2; rw [norm_sub_rev u₂ u₁] at this; linarith
    have hdiff2 : ‖extEllipsoids A q u₂‖ - W ≤ 4 * t := by
      have htri := norm_add_le (extEllipsoids A q u₂ - extEllipsoids A q u₁) (extEllipsoids A q u₁)
      rw [sub_add_cancel] at htri; linarith [hu₁_all q]
    have hsq : W ^ 2 < ‖extEllipsoids A q u₂‖ ^ 2 := pow_lt_pow_left₀ hq hW_pos.le (by norm_num)
    rw [abs_of_nonneg (by linarith)]
    have hfac : ‖extEllipsoids A q u₂‖ ^ 2 - W ^ 2 = (‖extEllipsoids A q u₂‖ - W) * (‖extEllipsoids A q u₂‖ + W) := by ring
    rw [hfac]; nlinarith [norm_nonneg (extEllipsoids A q u₂)]

private lemma riesz_near_cross_short_bound {d K N n₁ n₂ : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {s c_sep a_exp C_short C_col_v C_ell : ℝ}
    (hc_sep : 0 < c_sep) (hC_short : 0 < C_short) (hC_col_v : 0 < C_col_v) (hC_ell : 0 < C_ell)
    {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d} {E₁ E₂ : Set (Amb d)}
    (hE₁m : MeasurableSet E₁) (hE₂m : MeasurableSet E₂)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W : ℝ} (hW1 : 1 ≤ W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (A : Fin K → (Ed d ≃L[ℝ] Ed d))
    (hAdet : ∀ k : Fin K, |LinearMap.det (A k).toLinearMap| = 1)
    (hAbil : ∀ k : Fin K, ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A k u‖ ∧ ‖A k u‖ ≤ 2 * ‖u‖)
    (hE₁_sub : E₁ ⊆ ellipsoidCut d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W K A)
    (hE₂_sub : E₂ ⊆ (ellipsoidCut d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W K A)ᶜ)
    (hsep₁ : ∀ i j : Fin n₁, i ≠ j →
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₁ i : Amb d) ∈ E₁ →
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₁ j : Amb d) ∈ E₁ →
      c_sep ≤ ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₁ i : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₁ j : Amb d)‖)
    (hsep₂ : ∀ i j : Fin n₂, i ≠ j →
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ i : Amb d) ∈ E₂ →
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ j : Amb d) ∈ E₂ →
      ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ i : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z‖ ≤ 4 * W →
      ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ j : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z‖ ≤ 4 * W →
      c_sep ≤ ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ i : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ j : Amb d)‖)
    (hsep₁₂ : ∀ i : Fin n₁, ∀ j : Fin n₂, pts₁ i ≠ pts₂ j →
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₁ i : Amb d) ∈ E₁ →
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ j : Amb d) ∈ E₂ →
      ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ j : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z‖ ≤ 4 * W →
      c_sep ≤ ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₁ i : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts₂ j : Amb d)‖)
    (hshort_bd : ∀ {E₁' E₂' : Set (Amb d)}, MeasurableSet E₁' → MeasurableSet E₂' →
      ∀ {M₁ M₂ V₁ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ V₁ →
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        (∀ i j : Fin n₂, i ≠ j → R • (pts₂ i : Amb d) ∈ E₂' → R • (pts₂ j : Amb d) ∈ E₂' →
          c_sep ≤ ‖R • (pts₂ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        (∀ i : Fin n₁, ∀ j : Fin n₂, pts₁ i ≠ pts₂ j →
          R • (pts₁ i : Amb d) ∈ E₁' → R • (pts₂ j : Amb d) ∈ E₂' →
          c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        ((Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁' ∧
            ∃ y : S d, R • (y : Amb d) ∈ E₂' ∧ ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ ≤ 2)).card : ℝ) ≤ M₁ →
        ((Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂' ∧
            ∃ y : S d, R • (y : Amb d) ∈ E₁' ∧ ‖R • (y : Amb d) - R • (pts₂ j : Amb d)‖ ≤ 2)).card : ℝ) ≤ M₂ →
        (N : ℝ) * (sigma d).real {y₁ : S d | R • (y₁ : Amb d) ∈ E₁' ∧
            ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂' ∧ ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 2} ≤ V₁ →
        |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁' E₂' (fun a b => shortRieszK s (a - b))| ≤
          C_short * (M₁ + M₂ + V₁))
    (hcol_v : (N : ℝ) * (sigma d).real {y : S d |
      ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z‖ ≤ 4 * W ∧
      ∃ q : Fin (K + 1),
        |‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
          (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d)))‖ ^ 2 - W ^ 2| ≤ 80 * W} ≤
      C_col_v * W ^ ((d : ℝ) - 1))
    (hell : ∀ (B : Ed d ≃L[ℝ] Ed d), |LinearMap.det B.toLinearMap| = 1 →
      (∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖B u‖ ∧ ‖B u‖ ≤ 2 * ‖u‖) →
      ∀ (u0 : Ed d) (W' t r' K_w : ℝ) (F : Finset (Ed d)),
        0 < W' → 0 < t → 0 < r' → r' ≤ t → 0 ≤ K_w →
        (∀ u ∈ F, ‖u - u0‖ ≤ t ∧ |‖B u‖ ^ 2 - W' ^ 2| ≤ K_w * W' * r') →
        (∀ u ∈ F, ∀ v ∈ F, u ≠ v → r' ≤ ‖u - v‖) →
        (F.card : ℝ) ≤ C_ell * (1 + K_w) * (t / r') ^ (d - 1)) :
    let r0 : ℝ := min (c_sep / 2) 1
    let C_pk1 : ℝ := ((K + 1 : ℕ) : ℝ) * C_ell * (1 + 80 / r0) * (8 / r0) ^ (d - 1)
    |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b))| ≤
      (C_short * (2 * C_pk1 + C_col_v)) * energyErr d a_exp W := by
  intro r0 C_pk1
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  have hr0_le1 : r0 ≤ 1 := min_le_right _ _
  have hc'_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d := Part4aEqualAreaAndDiv.c_ea'_pos d hd
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R :=
    hWR.trans (mul_le_mul_of_nonneg_right (by linarith) hR_pos.le)
  have h8W_le_cea : 8 * W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by
    have := mul_le_mul_of_nonneg_right (show Part4aEqualAreaAndDiv.c_ea' d / 4 ≤ Part4aEqualAreaAndDiv.c_ea d by linarith) hR_pos.le
    linarith [hWR]
  have h4W_lt : 4 * W < Part4aEqualAreaAndDiv.c_ea' d * R := by
    have : 0 < Part4aEqualAreaAndDiv.c_ea' d * R := mul_pos hc'_pos hR_pos
    linarith [hWR]
  have hAext_det := extEllipsoids_det_one hAdet
  have hAext_bil := extEllipsoids_bilip hAbil
  set U_col80 : Set (Ed d) := (⋃ q : Fin (K + 1),
    {u : Ed d | |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ 80 * W}) ∩ Metric.closedBall (0 : Ed d) (8 * W)
  set S_col : Set (Amb d) := Part4aEqualAreaAndDiv.eaChart d z U R '' U_col80 ∩ {y : Amb d | ‖y - R • z‖ ≤ 4 * W}
  have hS_col_meas : MeasurableSet S_col := by
    have hU_closed : IsClosed (⋃ q : Fin (K + 1),
        {u : Ed d | |‖extEllipsoids A q u‖ ^ 2 - W ^ 2| ≤ 80 * W}) := isClosed_iUnion_of_finite fun q =>
      isClosed_le (((((extEllipsoids A q).continuous.norm).pow 2).sub continuous_const).abs) continuous_const
    have hK_cpt : IsCompact U_col80 :=
      (isCompact_closedBall (0 : Ed d) (8 * W)).of_isClosed_subset
        (hU_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
    obtain ⟨_, _, hchart_cd⟩ := Part4aEqualAreaAndDiv.eaChart_contDiff_bounds d hd 0
    have hchart_cont : ContinuousOn (Part4aEqualAreaAndDiv.eaChart d z U R) U_col80 := fun u hu =>
      (hchart_cd hz hUz hR_pos (by
        have hu8 : ‖u‖ ≤ 8 * W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
        simp only [Metric.mem_closedBall, dist_zero_right]; linarith [hu8, h8W_le_cea])).1.continuousAt.continuousWithinAt
    have hball4 : MeasurableSet {y : Amb d | ‖y - R • z‖ ≤ 4 * W} :=
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
    exact (hK_cpt.image_of_continuousOn hchart_cont).isClosed.measurableSet.inter hball4
  have hS_col_mem : ∀ y : S d, ‖R • (y : Amb d) - R • z‖ ≤ 4 * W →
      (∃ q : Fin (K + 1), |‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ^ 2 - W ^ 2| ≤ 80 * W) →
      R • (y : Amb d) ∈ S_col := by
    intro y h4 ⟨q, hq⟩
    have hnorm : ‖R • (y : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, show ‖(y : Amb d)‖ = 1 by simp, mul_one]
    have hinv := Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR_pos hnorm (by linarith)
    have hcb : Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)) ∈
        Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
      simp only [Metric.mem_closedBall, dist_zero_right]; exact hinv.2.le
    have h0_cb : (0 : Ed d) ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) :=
      Metric.mem_closedBall_self (by have := Part4aEqualAreaAndDiv.c_ea_pos d hd; positivity)
    have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos hcb h0_cb).1
    rw [hinv.1, Part4aEqualAreaAndDiv.eaChart_zero d hd z U R, sub_zero] at hbil
    exact ⟨⟨_, ⟨Set.mem_iUnion.mpr ⟨q, hq⟩, by simp only [Metric.mem_closedBall, dist_zero_right]; linarith⟩, hinv.1⟩, h4⟩
  have hS_col_prop : ∀ y : Amb d, y ∈ S_col →
      ‖y - R • z‖ ≤ 4 * W ∧
      ∃ q : Fin (K + 1), |‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R y)‖ ^ 2 - W ^ 2| ≤ 80 * W := by
    intro y ⟨⟨u, hu, hu_eq⟩, h4⟩
    have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      have : ‖u‖ ≤ 8 * W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
      linarith [this, h8W_le_cea]
    have hinv : Part4aEqualAreaAndDiv.eaChartInv d z U R y = u := by
      rw [← hu_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu_cb
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hu.1
    exact ⟨h4, q, hinv.symm ▸ hq⟩
  have hshort_eq : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b)) =
      ptsDoubleOn d N n₁ n₂ pts₁ pts₂ (E₁ ∩ S_col) (E₂ ∩ S_col) (fun a b => shortRieszK s (a - b)) := by
    refine ptsDoubleOn_congr_sets hd Set.inter_subset_left Set.inter_subset_left fun y₁ y₂ hy₁ hy₂ _ hne => ?_
    have hlt2 : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ < 2 := by
      by_contra hge; push Not at hge; exact hne (shortRieszK_zero_of_two_le s hge)
    have hcc := cross_collar_of_mem_diff hd hz hUz hR_pos hW_pos hW_le_cea h4W_lt A hAext_bil
      (by norm_num) (by linarith) (hE₁_sub hy₁) (hE₂_sub hy₂) hlt2.le
    obtain ⟨q, hq1, hq2⟩ := hcc.2.2
    exact ⟨⟨hy₁, hS_col_mem y₁ (by linarith [hcc.1]) ⟨q, by linarith [hq1]⟩⟩,
      ⟨hy₂, hS_col_mem y₂ hcc.2.1 ⟨q, by linarith [hq2, hW1]⟩⟩⟩
  have hpack_col : ∀ {n_p : ℕ} (pts_p : Fin n_p → S d) (E_p : Set (Amb d)),
      (∀ i j : Fin n_p, i ≠ j → R • (pts_p i : Amb d) ∈ E_p ∩ S_col → R • (pts_p j : Amb d) ∈ E_p ∩ S_col →
        c_sep ≤ ‖R • (pts_p i : Amb d) - R • (pts_p j : Amb d)‖) →
      ((Finset.univ.filter (fun i : Fin n_p => R • (pts_p i : Amb d) ∈ E_p ∩ S_col)).card : ℝ) ≤
        C_pk1 * W ^ ((d : ℝ) - 1) := by
    intro n_p pts_p E_p hsep_p
    set I_p := Finset.univ.filter (fun i : Fin n_p => R • (pts_p i : Amb d) ∈ E_p ∩ S_col)
    let uOf : Fin n_p → Ed d := fun i => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts_p i : Amb d))
    have hI_u : ∀ i ∈ I_p, uOf i ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) ∧
        Part4aEqualAreaAndDiv.eaChart d z U R (uOf i) = R • (pts_p i : Amb d) ∧ ‖uOf i‖ ≤ 8 * W := by
      intro i hi
      have h4 : ‖R • (pts_p i : Amb d) - R • z‖ ≤ 4 * W := (hS_col_prop _ (Finset.mem_filter.mp hi).2.2).1
      have hnorm : ‖R • (pts_p i : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, show ‖(pts_p i : Amb d)‖ = 1 by simp, mul_one]
      have hinv := Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR_pos hnorm (by linarith)
      have hcb : uOf i ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
        simp only [Metric.mem_closedBall, dist_zero_right]; exact hinv.2.le
      have h0_cb : (0 : Ed d) ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) :=
        Metric.mem_closedBall_self (by have := Part4aEqualAreaAndDiv.c_ea_pos d hd; positivity)
      have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos hcb h0_cb).1
      rw [hinv.1, Part4aEqualAreaAndDiv.eaChart_zero d hd z U R, sub_zero] at hbil
      exact ⟨hcb, hinv.1, by linarith⟩
    have hinj : Set.InjOn uOf (I_p : Set (Fin n_p)) := by
      intro i hi j hj hij; by_contra hne
      have hsep := hsep_p i j hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have heq : R • (pts_p i : Amb d) = R • (pts_p j : Amb d) := by
        rw [← (hI_u i hi).2.1, ← (hI_u j hj).2.1, hij]
      rw [heq, sub_self, norm_zero] at hsep; linarith
    have husep : ∀ i ∈ I_p, ∀ j ∈ I_p, i ≠ j → r0 ≤ ‖uOf i - uOf j‖ := by
      intro i hi j hj hij
      have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos (hI_u i hi).1 (hI_u j hj).1).2
      rw [(hI_u i hi).2.1, (hI_u j hj).2.1] at hbil
      have hsep := hsep_p i j hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have : r0 ≤ c_sep / 2 := min_le_left _ _
      linarith
    have hcov : I_p ⊆ Finset.univ.biUnion (fun q : Fin (K + 1) =>
        I_p.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ 80 * W)) := by
      intro i hi; obtain ⟨q, hq⟩ := (hS_col_prop _ (Finset.mem_filter.mp hi).2.2).2
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_filter.mpr ⟨hi, hq⟩⟩
    have hle : (I_p.card : ℝ) ≤ ∑ q : Fin (K + 1),
        ((I_p.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ 80 * W)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    refine hle.trans ?_
    have hq_bd : ∀ q : Fin (K + 1),
        ((I_p.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ 80 * W)).card : ℝ) ≤
          C_ell * (1 + 80 / r0) * ((8 * W) / r0) ^ (d - 1) := by
      intro q
      set Iq := I_p.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ 80 * W)
      set Fq : Finset (Ed d) := Iq.image uOf
      have hceq : Iq.card = Fq.card :=
        (Finset.card_image_of_injOn (hinj.mono fun i hi => (Finset.mem_filter.mp hi).1)).symm
      rw [hceq]
      refine hell (extEllipsoids A q) (hAext_det q) (hAext_bil q) 0 W (8 * W) r0 (80 / r0) Fq
        hW_pos (by positivity) hr0_pos (by linarith) (by positivity) ?_ ?_
      · intro u hu; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        have hi' := Finset.mem_filter.mp hi
        have hcan : (80 / r0) * W * r0 = 80 * W := by field_simp [hr0_pos.ne']
        exact ⟨by rw [sub_zero]; exact (hI_u i hi'.1).2.2, by rw [hcan]; exact hi'.2⟩
      · intro u hu v hv huv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact husep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 (fun h => huv (congr_arg uOf h))
    calc ∑ q : Fin (K + 1),
          ((I_p.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ 80 * W)).card : ℝ)
        ≤ ∑ _q : Fin (K + 1), (C_ell * (1 + 80 / r0) * ((8 * W) / r0) ^ (d - 1)) :=
          Finset.sum_le_sum fun q _ => hq_bd q
      _ = ((K + 1 : ℕ) : ℝ) * (C_ell * (1 + 80 / r0) * ((8 * W) / r0) ^ (d - 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = C_pk1 * W ^ ((d : ℝ) - 1) := by
          have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hdiv : (8 * W) / r0 = (8 / r0) * W := by ring
          rw [hdiv, mul_pow, ← Real.rpow_natCast W (d - 1), hd1]; dsimp only [C_pk1]; ring
  rw [hshort_eq]
  have hvol_le : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ E₁ ∩ S_col} ≤
      C_col_v * W ^ ((d : ℝ) - 1) := by
    have hsub : {y : S d | R • (y : Amb d) ∈ E₁ ∩ S_col} ⊆
        {y : S d | ‖R • (y : Amb d) - R • z‖ ≤ 4 * W ∧
          ∃ q : Fin (K + 1), |‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (y : Amb d)))‖ ^ 2 - W ^ 2| ≤ 80 * W} :=
      fun y hy => hS_col_prop _ hy.2
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top (sigma d) _)) (Nat.cast_nonneg N)).trans hcol_v
  have hsubV : {y₁ : S d | R • (y₁ : Amb d) ∈ E₁ ∩ S_col ∧
        ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂ ∩ S_col ∧ ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 2} ⊆
      {y : S d | R • (y : Amb d) ∈ E₁ ∩ S_col} := fun _ hy => hy.1
  have hbd := hshort_bd (hE₁m.inter hS_col_meas) (hE₂m.inter hS_col_meas)
    (M₁ := C_pk1 * W ^ ((d : ℝ) - 1)) (M₂ := C_pk1 * W ^ ((d : ℝ) - 1)) (V₁ := C_col_v * W ^ ((d : ℝ) - 1))
    (by positivity) (by positivity) (by positivity)
    (fun i j hij hi hj => hsep₂ i j hij hi.1 hj.1 (hS_col_prop _ hi.2).1 (hS_col_prop _ hj.2).1)
    (fun i j hij hi hj => hsep₁₂ i j hij hi.1 hj.1 (hS_col_prop _ hj.2).1)
    (by
      refine (Nat.cast_le.mpr (Finset.card_le_card (t := Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁ ∩ S_col)) ?_)).trans
        (hpack_col pts₁ E₁ (fun i j hij hi hj => hsep₁ i j hij hi.1 hj.1))
      intro i hi; simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩)
    (by
      refine (Nat.cast_le.mpr (Finset.card_le_card (t := Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂ ∩ S_col)) ?_)).trans
        (hpack_col pts₂ E₂ (fun i j hij hi hj => hsep₂ i j hij hi.1 hj.1 (hS_col_prop _ hi.2).1 (hS_col_prop _ hj.2).1))
      intro j hj; simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩)
    ((mul_le_mul_of_nonneg_left (measureReal_mono hsubV (measure_ne_top (sigma d) _))
        (Nat.cast_nonneg N)).trans hvol_le)
  have hJ1 : 1 ≤ dyadicJ a_exp W := dyadicJ_ge_one a_exp W
  have hW_le_E : W ^ ((d : ℝ) - 1) ≤ energyErr d a_exp W := by
    unfold energyErr
    simpa using mul_le_mul_of_nonneg_left hJ1 (Real.rpow_pos_of_pos hW_pos ((d : ℝ) - 1)).le
  calc |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ (E₁ ∩ S_col) (E₂ ∩ S_col) (fun a b => shortRieszK s (a - b))|
      ≤ C_short * (C_pk1 * W ^ ((d : ℝ) - 1) + C_pk1 * W ^ ((d : ℝ) - 1) + C_col_v * W ^ ((d : ℝ) - 1)) := hbd
    _ = C_short * (2 * C_pk1 + C_col_v) * W ^ ((d : ℝ) - 1) := by ring
    _ ≤ C_short * (2 * C_pk1 + C_col_v) * energyErr d a_exp W := mul_le_mul_of_nonneg_left hW_le_E (by positivity)

private lemma riesz_near_cross_single_shell_bound {d m K N n₁ n₂ : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {s p C₁ C₂ C_ell C_bp C_rsh C_sh : ℝ}
    (_hp_pos : 0 < p) (ha_pos : 0 < 2 * p - ((d : ℝ) - s))
    (hC_ell : 0 < C_ell) (hC_bp : 0 < C_bp) (hC_rsh : 0 < C_rsh) (hC_sh : 0 < C_sh)
    {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d} {E₁ E₂ : Set (Amb d)}
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W : ℝ} (hW1 : 1 ≤ W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (A : Fin K → (Ed d ≃L[ℝ] Ed d))
    (hAdet : ∀ k : Fin K, |LinearMap.det (A k).toLinearMap| = 1)
    (hAbil : ∀ k : Fin K, ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A k u‖ ∧ ‖A k u‖ ≤ 2 * ‖u‖)
    (hE₁_sub : E₁ ⊆ ellipsoidCut d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W K A)
    (hE₂_sub : E₂ ⊆ (ellipsoidCut d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W K A)ᶜ)
    (hE₁ : HasClippedCount d N n₁ pts₁ p m C₁ E₁)
    (hE₂ : HasClippedCount d N n₂ pts₂ p m C₂ E₂)
    (hell : ∀ (B : Ed d ≃L[ℝ] Ed d), |LinearMap.det B.toLinearMap| = 1 →
      (∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖B u‖ ∧ ‖B u‖ ≤ 2 * ‖u‖) →
      ∀ (u0 : Ed d) (W' t r' K_w : ℝ) (F : Finset (Ed d)),
        0 < W' → 0 < t → 0 < r' → r' ≤ t → 0 ≤ K_w →
        (∀ u ∈ F, ‖u - u0‖ ≤ t ∧ |‖B u‖ ^ 2 - W' ^ 2| ≤ K_w * W' * r') →
        (∀ u ∈ F, ∀ v ∈ F, u ≠ v → r' ≤ ‖u - v‖) →
        (F.card : ℝ) ≤ C_ell * (1 + K_w) * (t / r') ^ (d - 1))
    (hbp : ∀ {R' W' r' : ℝ}, 0 < R' → 0 < W' → W' ≤ Part4aEqualAreaAndDiv.c_ea d * R' →
      0 < r' → r' ≤ 4 * W' → ∀ A_n : Finset (S d),
        (∀ a ∈ A_n, R' • (a : Amb d) ∈ eaBall d z U R' W') →
        (∀ a ∈ A_n, ∀ b ∈ A_n, a ≠ b → r' ≤ ‖R' • (a : Amb d) - R' • (b : Amb d)‖) →
        (A_n.card : ℝ) ≤ C_bp * (W' / r') ^ d)
    (hrsh : ∀ {r' : ℝ}, 0 < r' → ∀ j ≤ 2 * m, ∀ w : Amb d,
      ‖iteratedFDeriv ℝ j (rieszShellK s r') w‖ ≤ C_rsh * r' ^ (-s) * r' ^ (-(j : ℝ)))
    (hsh : ∀ {r' M_H N_net : ℝ}, 1 ≤ r' → 8 * r' ≤ 3 * ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) →
      0 ≤ M_H → 0 ≤ N_net →
      ∀ {H : Amb d → ℝ}, ContDiff ℝ ((2 * m : ℕ) : ℕ∞) H → H 0 = 0 →
        (∀ w : Amb d, 2 * r' < ‖w‖ → H w = 0) →
        (∀ j ≤ 2 * m, ∀ w : Amb d, ‖iteratedFDeriv ℝ j H w‖ ≤ M_H * r' ^ (-(j : ℝ))) →
        (∀ A_n : Finset (S d),
          (∀ a ∈ A_n, a ∈ {y : S d | ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d) ∈ E₁ ∧
            ∃ y₂ : S d, ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y₂ : Amb d) ∈ E₂ ∧
              ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y₂ : Amb d)‖ ≤ 2 * r'}) →
          (∀ a ∈ A_n, ∀ b ∈ A_n, a ≠ b → r' / ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ≤ ‖(a : Amb d) - (b : Amb d)‖) →
          (A_n.card : ℝ) ≤ N_net) →
        |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => H (a - b))| ≤
          C_sh * C₁ * C₂ * M_H * N_net * r' ^ (2 * ((d : ℝ) - p)))
    {k : ℕ} (hkM : k < dyadicN W) :
    let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
    let C_net : ℝ := max (((K + 1 : ℕ) : ℝ) * C_ell * (1 + 64 : ℝ) * (2 : ℝ) ^ (d - 1))
      (max C_bp ((32 : ℝ) ^ (d - 1)))
    |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))| ≤
      (2 * C_sh * C_rsh * C_net) * C₁ * C₂ * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp) := by
  intro a_exp C_net
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d := Part4aEqualAreaAndDiv.c_ea'_pos d hd
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R :=
    hWR.trans (mul_le_mul_of_nonneg_right (by linarith) hR_pos.le)
  have h4W_lt : 4 * W < Part4aEqualAreaAndDiv.c_ea' d * R := by
    have : 0 < Part4aEqualAreaAndDiv.c_ea' d * R := mul_pos hc'_pos hR_pos
    linarith [hWR]
  have hAext_det := extEllipsoids_det_one hAdet
  have hAext_bil := extEllipsoids_bilip hAbil
  have h2M_le : (2 : ℝ) ^ (dyadicN W) ≤ 32 * W := dyadicN_le hW1
  set rk : ℝ := (2 : ℝ) ^ (k + 1)
  have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
  have hrk_pos : 0 < rk := by linarith
  have hrk_le : rk ≤ 32 * W := (pow_le_pow_right₀ (by norm_num) hkM).trans h2M_le
  have h8rk_3R : 8 * rk ≤ 3 * R := by
    have h256 : 256 * W ≤ R := by
      have := mul_le_mul_of_nonneg_right hc'_le8 hR_pos.le
      linarith [hWR]
    linarith [hrk_le, h256]
  have hnet : ∀ A_n : Finset (S d),
      (∀ a ∈ A_n, a ∈ {y : S d | R • (y : Amb d) ∈ E₁ ∧
        ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂ ∧ ‖R • (y : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * rk}) →
      (∀ a ∈ A_n, ∀ b ∈ A_n, a ≠ b → rk / R ≤ ‖(a : Amb d) - (b : Amb d)‖) →
      (A_n.card : ℝ) ≤ C_net * (W / rk) ^ (d - 1) := by
    intro A_n hAm hAs
    by_cases hrkW : rk ≤ W
    · let uOf : S d → Ed d := fun a => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (a : Amb d))
      have hA_u : ∀ a ∈ A_n, uOf a ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) ∧
          Part4aEqualAreaAndDiv.eaChart d z U R (uOf a) = R • (a : Amb d) ∧ ‖uOf a‖ ≤ W ∧
          ∃ q : Fin (K + 1), |‖extEllipsoids A q (uOf a)‖ ^ 2 - W ^ 2| ≤ 16 * W * rk := by
        intro a ha
        obtain ⟨ha1, y₂, hy₂, hdist⟩ := hAm a ha
        have haD := hE₁_sub ha1
        obtain ⟨u, hu, hu_eq⟩ := haD
        have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
          simp only [Metric.mem_closedBall, dist_zero_right]; exact le_trans hu.1 hW_le_cea
        have hu_inv : uOf a = u := by
          dsimp only [uOf]; rw [← hu_eq]; exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu_cb
        have hcc := cross_collar_of_mem_diff hd hz hUz hR_pos hW_pos hW_le_cea h4W_lt A hAext_bil
          (by positivity) (by linarith) (hE₁_sub ha1) (hE₂_sub hy₂) hdist
        obtain ⟨q, hq1, _⟩ := hcc.2.2
        exact ⟨hu_inv ▸ hu_cb, hu_inv ▸ hu_eq, hu_inv ▸ hu.1, q, by linarith⟩
      have hinj : Set.InjOn uOf (A_n : Set (S d)) := by
        intro a ha b hb hab
        have hsm : R • (a : Amb d) = R • (b : Amb d) := by rw [← (hA_u a ha).2.1, ← (hA_u b hb).2.1, hab]
        exact Subtype.ext (smul_right_injective (Amb d) hR_pos.ne' hsm)
      have husep : ∀ a ∈ A_n, ∀ b ∈ A_n, a ≠ b → rk / 2 ≤ ‖uOf a - uOf b‖ := by
        intro a ha b hb hab
        have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos
          (hA_u a ha).1 (hA_u b hb).1).2
        rw [(hA_u a ha).2.1, (hA_u b hb).2.1, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos] at hbil
        have hs := mul_le_mul_of_nonneg_left (hAs a ha b hb hab) hR_pos.le
        rw [mul_div_cancel₀ _ hR_pos.ne'] at hs; linarith
      have hcov : A_n ⊆ Finset.univ.biUnion (fun q : Fin (K + 1) =>
          A_n.filter (fun a => |‖extEllipsoids A q (uOf a)‖ ^ 2 - W ^ 2| ≤ 16 * W * rk)) := by
        intro a ha; obtain ⟨q, hq⟩ := (hA_u a ha).2.2.2
        exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_filter.mpr ⟨ha, hq⟩⟩
      have hle : (A_n.card : ℝ) ≤ ∑ q : Fin (K + 1),
          ((A_n.filter (fun a => |‖extEllipsoids A q (uOf a)‖ ^ 2 - W ^ 2| ≤ 16 * W * rk)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      refine hle.trans ?_
      have hq_bd : ∀ q : Fin (K + 1),
          ((A_n.filter (fun a => |‖extEllipsoids A q (uOf a)‖ ^ 2 - W ^ 2| ≤ 16 * W * rk)).card : ℝ) ≤
            C_ell * (1 + 64 : ℝ) * (W / (rk / 2)) ^ (d - 1) := by
        intro q
        set Aq := A_n.filter (fun a => |‖extEllipsoids A q (uOf a)‖ ^ 2 - W ^ 2| ≤ 16 * W * rk)
        set Fq : Finset (Ed d) := Aq.image uOf
        have hceq : Aq.card = Fq.card :=
          (Finset.card_image_of_injOn (hinj.mono fun a ha => (Finset.mem_filter.mp ha).1)).symm
        rw [hceq]
        refine hell (extEllipsoids A q) (hAext_det q) (hAext_bil q) 0 W W (rk / 2) 64 Fq
          hW_pos hW_pos (by positivity) (by linarith) (by norm_num) ?_ ?_
        · intro u hu; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
          have ha' := Finset.mem_filter.mp ha
          exact ⟨by rw [sub_zero]; exact (hA_u a ha'.1).2.2.1,
            ha'.2.trans (by have := mul_pos hW_pos hrk_pos; linarith)⟩
        · intro u hu v hv huv
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
          exact husep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 (fun h => huv (congr_arg uOf h))
      calc ∑ q : Fin (K + 1),
            ((A_n.filter (fun a => |‖extEllipsoids A q (uOf a)‖ ^ 2 - W ^ 2| ≤ 16 * W * rk)).card : ℝ)
          ≤ ∑ _q : Fin (K + 1), (C_ell * (1 + 64 : ℝ) * (W / (rk / 2)) ^ (d - 1)) :=
            Finset.sum_le_sum fun q _ => hq_bd q
        _ = (((K + 1 : ℕ) : ℝ) * C_ell * (1 + 64 : ℝ) * (2 : ℝ) ^ (d - 1)) * (W / rk) ^ (d - 1) := by
            have hdiv : W / (rk / 2) = 2 * (W / rk) := by field_simp [hrk_pos.ne']
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdiv, mul_pow]; ring
        _ ≤ C_net * (W / rk) ^ (d - 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hrkW
      by_cases hr4W : rk ≤ 4 * W
      · have hbp_le := hbp hR_pos hW_pos hW_le_cea hrk_pos hr4W A_n
          (fun a ha => by
            obtain ⟨u, hu, hu_eq⟩ := hE₁_sub (hAm a ha).1
            exact ⟨u, by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1, hu_eq⟩)
          (fun a ha b hb hab => by
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
            have hs := mul_le_mul_of_nonneg_left (hAs a ha b hb hab) hR_pos.le
            rwa [mul_div_cancel₀ _ hR_pos.ne'] at hs)
        have hWr_le1 : W / rk ≤ 1 := (div_le_one hrk_pos).mpr hrkW.le
        have hpow_split : (W / rk) ^ d = (W / rk) * (W / rk) ^ (d - 1) := by
          obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
          simp only [Nat.succ_sub_one, pow_succ']
        calc (A_n.card : ℝ) ≤ C_bp * (W / rk) ^ d := hbp_le
          _ = C_bp * (W / rk) * (W / rk) ^ (d - 1) := by rw [hpow_split]; ring
          _ ≤ C_bp * (W / rk) ^ (d - 1) := by
              have := mul_le_mul_of_nonneg_left hWr_le1 hC_bp.le
              rw [mul_one] at this
              exact mul_le_mul_of_nonneg_right this (by positivity)
          _ ≤ C_net * (W / rk) ^ (d - 1) :=
              mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
      · push Not at hr4W
        have hcard1 : A_n.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          by_contra hab
          have hda := ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_le_cea K A (hE₁_sub (hAm a ha).1)
          have hdb := ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_le_cea K A (hE₁_sub (hAm b hb).1)
          have htri := norm_sub_le (R • (a : Amb d) - R • z) (R • (b : Amb d) - R • z)
          have hsub : R • (a : Amb d) - R • z - (R • (b : Amb d) - R • z) = R • (a : Amb d) - R • (b : Amb d) := by abel
          rw [hsub] at htri
          have hs := mul_le_mul_of_nonneg_left (hAs a ha b hb hab) hR_pos.le
          rw [mul_div_cancel₀ _ hR_pos.ne'] at hs
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos] at htri
          linarith
        have h1 : (A_n.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
        have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ (d - 1) * (W / rk) ^ (d - 1) := by
          rw [← mul_pow]; refine one_le_pow₀ ?_; rw [mul_div_assoc', le_div_iff₀ hrk_pos]; linarith
        exact h1.trans (h32.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)))
  have hbd := hsh (r' := rk) (M_H := C_rsh * rk ^ (-s)) (N_net := C_net * (W / rk) ^ (d - 1))
    hrk1 h8rk_3R (by positivity) (by positivity)
    ((rieszShellK_contDiff hrk_pos).of_le (WithTop.coe_le_coe.mpr le_top))
    (rieszShellK_zero s rk)
    (fun w hw => rieszShellK_supp hrk_pos (Or.inr hw.le))
    (fun j hj w => hrsh hrk_pos j hj w) hnet
  have hrk_le_2k : rk ^ (1 - a_exp) ≤ 2 * ((2 : ℝ) ^ k) ^ (1 - a_exp) := by
    have h2p : rk = 2 * (2 : ℝ) ^ k := by dsimp only [rk]; rw [pow_succ']
    rw [h2p, Real.mul_rpow (by norm_num) (by positivity)]
    have h2le : (2 : ℝ) ^ (1 - a_exp) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - a_exp) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h2le (by positivity)
  have hC1 := hE₁.2.1; have hC2 := hE₂.2.1
  refine hbd.trans ?_
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpow : (W / rk) ^ (d - 1) = W ^ ((d : ℝ) - 1) * rk ^ (1 - (d : ℝ)) := by
    rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast W (d - 1), ← Real.rpow_natCast rk (d - 1),
      ← Real.rpow_neg hrk_pos.le, hd1]; congr 2; ring
  have hexp : rk ^ (-s) * rk ^ (1 - (d : ℝ)) * rk ^ (2 * ((d : ℝ) - p)) = rk ^ (1 - a_exp) := by
    rw [← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]; congr 1; dsimp only [a_exp]; ring
  rw [hpow]
  calc C_sh * C₁ * C₂ * (C_rsh * rk ^ (-s)) * (C_net * (W ^ ((d : ℝ) - 1) * rk ^ (1 - (d : ℝ)))) *
        rk ^ (2 * ((d : ℝ) - p))
      = (C_sh * C_rsh * C_net) * C₁ * C₂ * W ^ ((d : ℝ) - 1) *
          (rk ^ (-s) * rk ^ (1 - (d : ℝ)) * rk ^ (2 * ((d : ℝ) - p))) := by ring
    _ = (C_sh * C_rsh * C_net) * C₁ * C₂ * W ^ ((d : ℝ) - 1) * rk ^ (1 - a_exp) := by rw [hexp]
    _ ≤ (C_sh * C_rsh * C_net) * C₁ * C₂ * W ^ ((d : ℝ) - 1) * (2 * ((2 : ℝ) ^ k) ^ (1 - a_exp)) :=
        mul_le_mul_of_nonneg_left hrk_le_2k (by positivity)
    _ = (2 * C_sh * C_rsh * C_net) * C₁ * C₂ * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp) := by ring

/-- Cross-boundary near-zone `(S4)` bound for `E₁ ⊆ ellipsoidCut` and `E₂ ⊆ (ellipsoidCut)ᶜ`. -/
theorem ptsDoubleOn_riesz_near_cross_bound {d : ℕ} (hd : 2 ≤ d) {s p c_sep : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hc_sep : 0 < c_sep) (m K : ℕ) :
    ∃ C_cross : ℝ, 0 < C_cross ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {C₁ C₂ : ℝ} {E₁ E₂ : Set (Amb d)}
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (A : Fin K → (Ed d ≃L[ℝ] Ed d))
        (_ : ∀ k : Fin K, |LinearMap.det (A k).toLinearMap| = 1)
        (_ : ∀ k : Fin K, ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A k u‖ ∧ ‖A k u‖ ≤ 2 * ‖u‖),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let D : Set (Amb d) := ellipsoidCut d z U R W K A
        let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
        E₁ ⊆ D → E₂ ⊆ Dᶜ →
        (∀ i j : Fin n₁, i ≠ j → R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₁ j : Amb d) ∈ E₁ →
          c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖) →
        (∀ i j : Fin n₂, i ≠ j → R • (pts₂ i : Amb d) ∈ E₂ → R • (pts₂ j : Amb d) ∈ E₂ →
          ‖R • (pts₂ i : Amb d) - R • z‖ ≤ 4 * W → ‖R • (pts₂ j : Amb d) - R • z‖ ≤ 4 * W →
          c_sep ≤ ‖R • (pts₂ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        (∀ i : Fin n₁, ∀ j : Fin n₂, pts₁ i ≠ pts₂ j →
          R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₂ j : Amb d) ∈ E₂ →
          ‖R • (pts₂ j : Amb d) - R • z‖ ≤ 4 * W →
          c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        HasClippedCount d N n₁ pts₁ p m C₁ E₁ →
        HasClippedCount d N n₂ pts₂ p m C₂ E₂ →
        |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
          (fun a b => stressChi (‖a - b‖ / (2 : ℝ) ^ (dyadicN W)) * ‖a - b‖ ^ (-s))| ≤
          C_cross * (C₁ * C₂ + 1) * energyErr d a_exp W := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hα_pos : 0 < (d : ℝ) - s := by linarith
  have hp_pos : 0 < p := by linarith
  set a_exp : ℝ := 2 * p - ((d : ℝ) - s)
  have ha_pos : 0 < a_exp := by dsimp only [a_exp]; linarith
  obtain ⟨C_short, hC_short, hshort_bd⟩ := ptsDoubleOn_shortRiesz_bound hd hs_pos hsd hc_sep
  obtain ⟨C_col_v, hC_col_v, hcol_v⟩ := ellipsoid_collar_volume_le hd K 80 (by norm_num)
  obtain ⟨C_ell, hC_ell, hell⟩ := ellipsoid_shell_packing_le hd
  obtain ⟨C_bp, hC_bp, hbp⟩ := eaBall_packing_le hd
  obtain ⟨C_rsh, hC_rsh, hrsh⟩ := rieszShellK_iteratedFDeriv_bound (d := d) s (2 * m)
  obtain ⟨C_sh, hC_sh, hsh⟩ := ptsDoubleOn_conv_shell_bound hd m
  set r0 : ℝ := min (c_sep / 2) 1
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  set C_pk1 : ℝ := ((K + 1 : ℕ) : ℝ) * C_ell * (1 + 80 / r0) * (8 / r0) ^ (d - 1)
  set C_net : ℝ := max (((K + 1 : ℕ) : ℝ) * C_ell * (1 + 64 : ℝ) * (2 : ℝ) ^ (d - 1))
    (max C_bp ((32 : ℝ) ^ (d - 1)))
  set C_s : ℝ := C_short * (2 * C_pk1 + C_col_v)
  set C_m : ℝ := 2 * C_sh * C_rsh * C_net
  set C_cross : ℝ := max C_s C_m + 1
  refine ⟨C_cross, by positivity,
    fun {N n₁ n₂} hN {pts₁ pts₂ C₁ C₂ E₁ E₂} {z} hz {U} hUz {W} hW1 hWR A hAdet hAbil => ?_⟩
  intro R D a_exp' hE₁_sub hE₂_sub hsep₁ hsep₂ hsep₁₂ hE₁ hE₂
  have hW_pos : 0 < W := by linarith
  set M : ℕ := dyadicN W
  have hpt_eq : (fun a b : Amb d => stressChi (‖a - b‖ / (2 : ℝ) ^ M) * ‖a - b‖ ^ (-s)) =
      fun a b : Amb d => shortRieszK s (a - b) + ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b) := by
    ext a b
    have htele := shellBump_telescoping ‖a - b‖ M
    unfold shortRieszK rieszShellK
    rw [← Finset.sum_mul, ← add_mul, htele]
  have hsh_int := integrable_riesz_prod_sigma (N := N) hd hN hsd hE₁.1 hE₂.1
    (K := fun a b => shortRieszK s (a - b))
    ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
    zero_le_one (fun a b => by rw [abs_of_nonneg (shortRieszK_nonneg s _), one_mul]; exact shortRieszK_le s _)
  have hsum_cont : Continuous (Function.uncurry fun a b : Amb d =>
      ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b)) := by
    have heq : (Function.uncurry fun a b : Amb d => ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b)) =
        fun p : Amb d × Amb d => ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (p.1 - p.2) := rfl
    rw [heq]
    exact continuous_finsetSum _ fun k _ =>
      (rieszShellK_contDiff (by positivity)).continuous.comp (continuous_fst.sub continuous_snd)
  have hsum_int := integrable_cont_prod_sigma (N := N) hE₁.1 hE₂.1 hsum_cont
  have hsplit : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
        (fun a b => stressChi (‖a - b‖ / (2 : ℝ) ^ M) * ‖a - b‖ ^ (-s)) =
      ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b)) +
      ∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b)) :=
    (congr_arg (ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂) hpt_eq).trans <|
      (ptsDoubleOn_add (K₁ := fun a b => shortRieszK s (a - b))
        (K₂ := fun a b => ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))
        (fun i => hsh_int.1 (pts₁ i)) (fun i => hsum_int.1 (pts₁ i))
        (fun j => hsh_int.2.1 (pts₂ j)) (fun j => hsum_int.2.1 (pts₂ j))
        hsh_int.2.2 hsum_int.2.2).trans <|
      congr_arg (ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b)) + ·) <|
        ptsDoubleOn_finset_sum_cont hE₁.1 hE₂.1 (Finset.range M) (fun k a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))
          (fun k _ => (rieszShellK_contDiff (by positivity)).continuous.comp (continuous_fst.sub continuous_snd))
  have hshort_val : |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b))| ≤
      C_s * energyErr d a_exp W :=
    riesz_near_cross_short_bound hd hN hc_sep hC_short hC_col_v hC_ell hE₁.1 hE₂.1 hz hUz hW1 hWR A hAdet hAbil
      hE₁_sub hE₂_sub hsep₁ hsep₂ hsep₁₂
      (fun {E₁' E₂'} hE1' hE2' {M₁ M₂ V₁} hM1 hM2 hV1 => hshort_bd hN hE1' hE2' hM1 hM2 hV1)
      (hcol_v hN hz hUz hW1 hWR A hAdet hAbil) hell
  have hshell_each : ∀ k ∈ Finset.range M,
      |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))| ≤
        C_m * C₁ * C₂ * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp) := fun k hk =>
    riesz_near_cross_single_shell_bound hd hN hp_pos ha_pos hC_ell hC_bp (by linarith : 0 < C_rsh) (by linarith : 0 < C_sh) hz hUz hW1 hWR A hAdet hAbil
      hE₁_sub hE₂_sub hE₁ hE₂ hell (fun {R' W' r'} hR' hW' hWcea hr' hr4W => hbp hz hUz hR' hW' hWcea hr' hr4W)
      hrsh (fun {r' M_H N_net} hr1 h8r hMH hNn {H} hHcd hH0 hHsup hHbd hnet =>
        hsh hN hp_pos.le hE₁ hE₂ hr1 h8r hMH hNn hHcd hH0 hHsup hHbd hnet)
      (Finset.mem_range.mp hk)
  have hsum_bd : |∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
      (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))| ≤ C_m * C₁ * C₂ * energyErr d a_exp W := by
    have hC1 := hE₁.2.1; have hC2 := hE₂.2.1
    have hJ : ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (1 - a_exp) ≤ dyadicJ a_exp W := by
      unfold dyadicJ; linarith
    calc |∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
            (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))|
        ≤ ∑ k ∈ Finset.range M, |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
            (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range M, (C_m * C₁ * C₂ * W ^ ((d : ℝ) - 1) * ((2 : ℝ) ^ k) ^ (1 - a_exp)) :=
          Finset.sum_le_sum hshell_each
      _ = (C_m * C₁ * C₂ * W ^ ((d : ℝ) - 1)) * ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (1 - a_exp) := by
          rw [← Finset.mul_sum]
      _ ≤ (C_m * C₁ * C₂ * W ^ ((d : ℝ) - 1)) * dyadicJ a_exp W :=
          mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = C_m * C₁ * C₂ * energyErr d a_exp W := by unfold energyErr; ring
  have hC1 := hE₁.2.1; have hC2 := hE₂.2.1
  have hE_nn : 0 ≤ energyErr d a_exp W := by
    unfold energyErr; have := dyadicJ_ge_one a_exp W; positivity
  have hCs_le : C_s ≤ C_cross := (le_max_left _ _).trans (by dsimp only [C_cross]; linarith)
  have hCm_le : C_m ≤ C_cross := (le_max_right _ _).trans (by dsimp only [C_cross]; linarith)
  have ha_eq : a_exp' = a_exp := rfl
  rw [hsplit, ha_eq]
  calc |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b)) +
          ∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))|
      ≤ |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b))| +
        |∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))| :=
        abs_add_le _ _
    _ ≤ C_s * energyErr d a_exp W + C_m * C₁ * C₂ * energyErr d a_exp W := by linarith
    _ ≤ C_cross * energyErr d a_exp W + C_cross * (C₁ * C₂) * energyErr d a_exp W := by
        have h1 := mul_le_mul_of_nonneg_right hCs_le hE_nn
        have h2 := mul_le_mul_of_nonneg_right hCm_le (show 0 ≤ C₁ * C₂ * energyErr d a_exp W by positivity)
        linarith
    _ = C_cross * (C₁ * C₂ + 1) * energyErr d a_exp W := by ring


end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy
