import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergyFlat

/-! ### Section 3: `H_box` Uniform `O(W^d)` Bound and Trace Identity -/

/-- Derivative bound for `shellKVec ∘ (A ∘ subCLM)` when `A` is bilipschitz close to `id`. -/
private lemma shellKVec_bilip_deriv_bound {d : ℕ} (hd : 2 ≤ d)
    {C_sh Tj : ℝ} (hC_sh1 : 1 ≤ C_sh) (hTj_pos : 0 < Tj)
    (hCs : ∀ k ≤ 4, ∀ v : Ed d,
      ‖iteratedFDeriv ℝ k (shellKVec d ((d : ℝ) - 1) ((2 * Tj) ^ (-2 : ℝ)) (Tj ^ (-2 : ℝ))) v‖ ≤
        C_sh * Tj ^ (-((d : ℝ) - 1) - (k : ℝ)) * Real.exp (-(‖v‖ ^ 2) / (8 * Tj ^ 2)))
    {A : Ed d →L[ℝ] Ed d} (hA_bilip : ∀ v : Ed d, (3 / 4 : ℝ) * ‖v‖ ≤ ‖A v‖) (hA_norm : ‖A‖ ≤ 2) :
    ∀ k ≤ 4, ∀ x y : Ed d,
      ‖iteratedFDeriv ℝ k
        (Function.uncurry (fun x y : Ed d =>
          shellKVec d ((d : ℝ) - 1) ((2 * Tj) ^ (-2 : ℝ)) (Tj ^ (-2 : ℝ)) (A (x - y)))) (x, y)‖ ≤
        (256 * C_sh * Tj ^ (-((d : ℝ) - 1))) * Tj ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (32 * Tj ^ 2)) := by
  intro k hk x y
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let L_clm : (Ed d × Ed d) →L[ℝ] Ed d := A.comp (subCLM (Ed d))
  have hL_norm : ‖L_clm‖ ≤ 4 :=
    (A.opNorm_comp_le (subCLM (Ed d))).trans (by nlinarith [hA_norm, norm_subCLM_le (Ed d), norm_nonneg A, norm_nonneg (subCLM (Ed d))])
  let f_sh : Ed d → ℝ := shellKVec d ((d : ℝ) - 1) ((2 * Tj) ^ (-2 : ℝ)) (Tj ^ (-2 : ℝ))
  have hf_cd : ContDiff ℝ 4 f_sh :=
    (shellKVec_contDiff_infty hs_pos (Real.rpow_pos_of_pos (by positivity) _)
      (by rw [rpow_neg_two_eq_inv_sq (by positivity), rpow_neg_two_eq_inv_sq hTj_pos]
          exact inv_anti₀ (by positivity) (by nlinarith))).of_le
      (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  change ‖iteratedFDeriv ℝ k (f_sh ∘ L_clm) (x, y)‖ ≤ _
  rw [L_clm.iteratedFDeriv_comp_right hf_cd (x, y) (by exact_mod_cast hk)]
  have hc := (iteratedFDeriv ℝ k f_sh (A (x - y))).norm_compContinuousLinearMap_le (fun _ => L_clm)
  have hprod : ∏ _a : Fin k, ‖L_clm‖ ≤ 256 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (pow_le_pow_left₀ (norm_nonneg _) hL_norm k).trans
      ((pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num))
  have hexp : Real.exp (-(‖A (x - y)‖ ^ 2) / (8 * Tj ^ 2)) ≤ Real.exp (-(‖x - y‖ ^ 2) / (32 * Tj ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hbil : (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖A (x - y)‖ := by linarith only [hA_bilip (x - y), norm_nonneg (x - y)]
    have hsq : (1 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤ ‖A (x - y)‖ ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hbil 2; ring_nf at h ⊢; linarith only [h]
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    have h32 : ‖A (x - y)‖ ^ 2 * (32 * Tj ^ 2) = (4 * ‖A (x - y)‖ ^ 2) * (8 * Tj ^ 2) := by ring
    rw [h32]; exact mul_le_mul_of_nonneg_right (by linarith only [hsq]) (by positivity)
  have hpow_eq : Tj ^ (-((d : ℝ) - 1) - (k : ℝ)) = Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add hTj_pos]
    congr 1
  have hfk : ‖iteratedFDeriv ℝ k f_sh (A (x - y))‖ ≤
      C_sh * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (32 * Tj ^ 2)) := by
    have h0 := hCs k hk (A (x - y))
    rw [hpow_eq, ← mul_assoc] at h0
    have hCsh_nn : 0 ≤ C_sh * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)) :=
      mul_nonneg (mul_nonneg (le_trans zero_le_one hC_sh1) (Real.rpow_nonneg hTj_pos.le _))
        (zpow_nonneg hTj_pos.le _)
    exact h0.trans (mul_le_mul_of_nonneg_left hexp hCsh_nn)
  calc ‖(iteratedFDeriv ℝ k f_sh (L_clm (x, y))).compContinuousLinearMap _‖
      ≤ ‖iteratedFDeriv ℝ k f_sh (A (x - y))‖ * 256 := hc.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
    _ ≤ (C_sh * Tj ^ (-((d : ℝ) - 1)) * Tj ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (32 * Tj ^ 2))) * 256 :=
        mul_le_mul_of_nonneg_right hfk (by norm_num)
    _ = _ := by ring

/-- `H_box` at any dyadic scale `L = 2^k_L` is `O(W^d)` (no `L` growth, no `log W`!). -/
theorem H_box_bound (d : ℕ) (hd : 2 ≤ d)
    {c_sep ρ C12 : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) (hC12 : 0 < C12) :
    ∃ C_H > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (R_dom R_max : ℝ), 1 ≤ R_max →
      CoarseCountHyp d M pts ρ R_dom R_max C12 →
      ∀ (z0 : Ed d) {W : ℝ} (k_L : ℕ) (A : Ed d →L[ℝ] Ed d),
        1 ≤ W → (d : ℝ) * W ≤ R_max → ‖boxCenter d z0 W‖ + 6 * ((d : ℝ) * W) ≤ R_dom →
        ‖A - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 →
        |H_box d ((2 : ℝ) ^ k_L) A M pts ρ (boxSet d z0 W)| ≤ C_H * W ^ d := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨C_abs, hC_abs_pos, hC_abs⟩ := abs_bivSignedOffDiag_gauss_rpow_le d hd hc_sep hρ (by norm_num : (0 : ℝ) < 8)
  obtain ⟨C_sg, hC_sg_pos, hC_sg⟩ := shortK_gauss_bound ((d : ℝ) - 1) hs_pos
  obtain ⟨C_dec, hC_dec_pos, hC_dec⟩ := biv_decay_kernel_bound d hd (2 * d) hc_sep hρ hC12 (by norm_num : (0 : ℝ) < 32)
  obtain ⟨Cs0, _, hCs0⟩ := shellKVec_iteratedFDeriv_bound d ((d : ℝ) - 1) 0 hs_pos
  obtain ⟨Cs1, _, hCs1⟩ := shellKVec_iteratedFDeriv_bound d ((d : ℝ) - 1) 1 hs_pos
  obtain ⟨Cs2, _, hCs2⟩ := shellKVec_iteratedFDeriv_bound d ((d : ℝ) - 1) 2 hs_pos
  obtain ⟨Cs3, _, hCs3⟩ := shellKVec_iteratedFDeriv_bound d ((d : ℝ) - 1) 3 hs_pos
  obtain ⟨Cs4, _, hCs4⟩ := shellKVec_iteratedFDeriv_bound d ((d : ℝ) - 1) 4 hs_pos
  obtain ⟨C_int0, _, hC_int0⟩ := integrable_and_integral_rpow_neg_gauss d hd (by norm_num : (0 : ℝ) < 8)
  let C_sh : ℝ := max 1 (max Cs0 (max Cs1 (max Cs2 (max Cs3 Cs4))))
  let C_H : ℝ := C_abs * (C_sg * (2 : ℝ) ^ (d - 1)) + C_dec * (256 * C_sh) * (d : ℝ) ^ d * 22
  refine ⟨C_H, by positivity, fun M pts hsep R_dom R_max hR_max hC z0 {W} k_L A hW1 hdW hdom hA => ?_⟩
  have hW_pos : 0 < W := by linarith
  let zc : Ed d := boxCenter d z0 W
  let D : Set (Ed d) := boxSet d z0 W
  have hDm : MeasurableSet D := measurableSet_boxSet d z0 W
  have hD_sub : D ⊆ Metric.closedBall zc ((d : ℝ) * W) := boxSet_subset_closedBall d z0 hW_pos.le
  have hD_poly : D = PolyRegion d (2 * d) (boxNormals d) (boxOffsets d z0 W) (boxClosed d) :=
    boxSet_eq_polyRegion d z0 W
  have hA_bilip : ∀ v : Ed d, (3 / 4 : ℝ) * ‖v‖ ≤ ‖A v‖ ∧ ‖A v‖ ≤ (5 / 4 : ℝ) * ‖v‖ := fun v => by
    have hdiff : ‖A v - v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
      have := (A - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm v
      simpa using this.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
    have h1 : ‖v‖ - ‖A v‖ ≤ ‖A v - v‖ := by simpa [norm_sub_rev] using norm_sub_norm_le v (A v)
    have h2 : ‖A v‖ - ‖v‖ ≤ ‖A v - v‖ := norm_sub_norm_le (A v) v
    exact ⟨by linarith, by linarith⟩
  have hA_norm : ‖A‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
    linarith [(hA_bilip v).2, norm_nonneg v]
  let g1 : Ed d → Ed d → ℝ := fun x y => shortK ((d : ℝ) - 1) 1 ‖A (x - y)‖
  let sh : ℕ → Ed d → Ed d → ℝ := fun j x y =>
    shellKVec d ((d : ℝ) - 1) ((2 * (2 : ℝ) ^ j) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)) (A (x - y))
  have hsh_cd : ∀ j : ℕ, ContDiff ℝ 4 (Function.uncurry (sh j)) := fun j =>
    ((shellKVec_contDiff_infty hs_pos (Real.rpow_pos_of_pos (by positivity) _)
      (by rw [rpow_neg_two_eq_inv_sq (by positivity), rpow_neg_two_eq_inv_sq (by positivity)]
          exact inv_anti₀ (by positivity) (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]))).of_le
      (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp (A.comp (subCLM (Ed d))).contDiff
  -- Split `H_box d (2^k_L) = biv(g1) + ∑_{j < k_L} biv(sh j)`!
  have hsplit : H_box d ((2 : ℝ) ^ k_L) A M pts ρ D =
      bivSignedOffDiag d M pts ρ D g1 + ∑ j ∈ Finset.range k_L, bivSignedOffDiag d M pts ρ D (sh j) := by
    have hD_fin : volume D < ⊤ := by rw [volume_boxSet_ennreal d z0 hW_pos.le]; exact ENNReal.ofReal_lt_top
    have hcont_int : ∀ (f : Ed d → Ed d → ℝ), Continuous (Function.uncurry f) →
        (∀ x ∈ D, IntegrableOn (f x) D volume) ∧
        (∀ y ∈ D, IntegrableOn (fun x => f x y) D volume) ∧
        IntegrableOn (fun x => ∫ y in D, f x y) D volume := fun f hf => by
      obtain ⟨B0, hB0⟩ := ((isCompact_closedBall zc ((d : ℝ) * W)).prod
        (isCompact_closedBall zc ((d : ℝ) * W))).exists_bound_of_continuousOn hf.continuousOn
      have hy_i : ∀ x ∈ D, IntegrableOn (f x) D volume := fun x hx =>
        IntegrableOn.of_bound hD_fin (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (max B0 0) (by filter_upwards [ae_restrict_mem hDm] with y hy
                         exact (hB0 (x, y) ⟨hD_sub hx, hD_sub hy⟩).trans (le_max_left _ _))
      have hx_i : ∀ y ∈ D, IntegrableOn (fun x => f x y) D volume := fun y hy =>
        IntegrableOn.of_bound hD_fin (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
          (max B0 0) (by filter_upwards [ae_restrict_mem hDm] with x hx
                         exact (hB0 (x, y) ⟨hD_sub hx, hD_sub hy⟩).trans (le_max_left _ _))
      have hprod_i : IntegrableOn (Function.uncurry f) (D ×ˢ D) (volume.prod volume) :=
        IntegrableOn.of_bound (by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hD_fin hD_fin)
          hf.aestronglyMeasurable (max B0 0)
          (by filter_upwards [ae_restrict_mem (hDm.prod hDm)] with p hp
              exact (hB0 p ⟨hD_sub hp.1, hD_sub hp.2⟩).trans (le_max_left _ _))
      have hd_i : IntegrableOn (fun x => ∫ y in D, f x y) D volume := by
        rw [IntegrableOn, ← Measure.prod_restrict] at hprod_i; exact hprod_i.integral_prod_left
      exact ⟨hy_i, hx_i, hd_i⟩
    -- Integrability of `g1`
    obtain ⟨hh1_int, hh1_le⟩ := hC_int0 zero_lt_one
    have hg1_m : Measurable (Function.uncurry g1) :=
      (measurable_shortK hs_pos zero_lt_one).comp (A.continuous.comp (subCLM (Ed d)).continuous).norm.measurable
    have hg1_bd_pt : ∀ x y : Ed d, x ≠ y → |g1 x y| ≤ (C_sg * (2 : ℝ) ^ (d - 1)) *
        ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * 1 ^ 2)) := fun x y hxy => by
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hbil : (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖A (x - y)‖ := by linarith [(hA_bilip (x - y)).1]
      dsimp [g1]; rw [abs_of_nonneg (shortK_nonneg hs_pos zero_lt_one _)]
      refine (hC_sg 1 zero_lt_one _ (by linarith)).trans ?_
      have hrp : ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1)) := by
        have h := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hbil (by linarith)
        rw [Real.mul_rpow (by norm_num) hxy_pos.le] at h
        have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
        rwa [h2] at h
      have hexp : Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * 1 ^ 2)) ≤ Real.exp (-(‖x - y‖ ^ 2) / (8 * 1 ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : (1 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤ ‖A (x - y)‖ ^ 2 := by nlinarith [norm_nonneg (x - y)]
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      calc C_sg * ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * 1 ^ 2))
          ≤ C_sg * ((2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖x - y‖ ^ 2) / (8 * 1 ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrp hC_sg_pos.le) hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    have hg1_iy : ∀ x ∈ D, IntegrableOn (g1 x) D volume := fun x _ => by
      have hdom := ((hh1_int.comp_sub_left x).const_mul (C_sg * (2 : ℝ) ^ (d - 1))).integrableOn (s := D)
      refine hdom.mono' (hg1_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D x)] with y hne
      rw [Real.norm_eq_abs]; simpa [mul_assoc] using hg1_bd_pt x y (Ne.symm hne)
    have hg1_ix : ∀ y ∈ D, IntegrableOn (fun x => g1 x y) D volume := fun y _ => by
      have hdom := ((hh1_int.comp_sub_right y).const_mul (C_sg * (2 : ℝ) ^ (d - 1))).integrableOn (s := D)
      refine hdom.mono' (hg1_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards [compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D y)] with x hne
      rw [Real.norm_eq_abs]; simpa [mul_assoc] using hg1_bd_pt x y hne
    have hg1_id : IntegrableOn (fun x => ∫ y in D, g1 x y) D volume := by
      have hmd : AEStronglyMeasurable (fun x => ∫ y in D, g1 x y) (volume.restrict D) :=
        (hg1_m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict D)).aestronglyMeasurable
      refine IntegrableOn.of_bound hD_fin hmd ((C_sg * (2 : ℝ) ^ (d - 1)) * (C_int0 * 1)) ?_
      filter_upwards [ae_restrict_mem hDm] with x hx
      rw [Real.norm_eq_abs]
      have hdom := ((hh1_int.comp_sub_left x).const_mul (C_sg * (2 : ℝ) ^ (d - 1))).integrableOn (s := D)
      calc |∫ y in D, g1 x y|
          ≤ ∫ y in D, ‖g1 x y‖ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := g1 x)
        _ ≤ ∫ y in D, (C_sg * (2 : ℝ) ^ (d - 1)) * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * 1 ^ 2))) := by
            refine integral_mono_ae (hg1_iy x hx).norm hdom ?_
            filter_upwards [compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D x)] with y hne
            rw [Real.norm_eq_abs]; simpa [mul_assoc] using hg1_bd_pt x y (Ne.symm hne)
        _ = (C_sg * (2 : ℝ) ^ (d - 1)) * ∫ y in D, ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * 1 ^ 2)) :=
            integral_const_mul _ _
        _ ≤ (C_sg * (2 : ℝ) ^ (d - 1)) * (C_int0 * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ∫ y in D, _ ≤ ∫ y : Ed d, _ := setIntegral_le_integral (hh1_int.comp_sub_left x)
                    (Eventually.of_forall fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)
              _ = ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * 1 ^ 2)) :=
                  integral_sub_left_eq_self
                    (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * 1 ^ 2))) volume x
              _ ≤ C_int0 * 1 := hh1_le
    have hc_sh := fun j => hcont_int (sh j) (hsh_cd j).continuous
    have hc_sum := hcont_int (fun x y => ∑ j ∈ Finset.range k_L, sh j x y)
      (continuous_finset_sum_aux (fun j => (hsh_cd j).continuous) (Finset.range k_L))
    have hinj : ∀ p q : Fin M, pts p ∈ D → pts q ∈ D → p ≠ q → pts p ≠ pts q := fun p q _ _ hpq h => by
      have := hsep p q hpq; rw [h, sub_self, norm_zero] at this; linarith
    unfold H_box
    rw [bivSignedOffDiag_congr (by omega) hDm (fun x _ y _ hxy => by
          have hr_pos : 0 < ‖A (x - y)‖ := by linarith [(hA_bilip (x - y)).1, norm_pos_iff.mpr (sub_ne_zero.mpr hxy)]
          exact shortK_dyadic_decomp hs_pos k_L hr_pos) hinj]
    change bivSignedOffDiag d M pts ρ D (fun x y => g1 x y + ∑ j ∈ Finset.range k_L, sh j x y) = _
    rw [bivSignedOffDiag_add hg1_iy hc_sum.1 hg1_ix hc_sum.2.1 hg1_id hc_sum.2.2 hDm,
      bivSignedOffDiag_finset_sum (Finset.range k_L) sh hDm
        (fun j _ => (hc_sh j).1) (fun j _ => (hc_sh j).2.1) (fun j _ => (hc_sh j).2.2)]
  -- Bound `biv(g1)` at `L = 1`
  have hg1_bd : |bivSignedOffDiag d M pts ρ D g1| ≤ C_abs * (C_sg * (2 : ℝ) ^ (d - 1)) * W ^ d := by
    have hg1_m : Measurable (Function.uncurry g1) :=
      (measurable_shortK hs_pos zero_lt_one).comp (A.continuous.comp (subCLM (Ed d)).continuous).norm.measurable
    have habs := hC_abs M pts hsep z0 W 1 (C_sg * (2 : ℝ) ^ (d - 1)) hW1 le_rfl (by positivity) D hDm Subset.rfl g1
      (fun x _ => (hg1_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (fun y _ => (hg1_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (fun x _ y _ hxy => by
        have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hbil : (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖A (x - y)‖ := by linarith [(hA_bilip (x - y)).1]
        dsimp [g1]; rw [abs_of_nonneg (shortK_nonneg hs_pos zero_lt_one _)]
        refine (hC_sg 1 zero_lt_one _ (by linarith)).trans ?_
        have hrp : ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1)) := by
          have h := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hbil (by linarith)
          rw [Real.mul_rpow (by norm_num) hxy_pos.le] at h
          have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
              show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
          rwa [h2] at h
        have hexp : Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * 1 ^ 2)) ≤ Real.exp (-(‖x - y‖ ^ 2) / (8 * 1 ^ 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq : (1 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤ ‖A (x - y)‖ ^ 2 := by nlinarith [norm_nonneg (x - y)]
          rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        calc C_sg * ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * 1 ^ 2))
            ≤ C_sg * ((2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖x - y‖ ^ 2) / (8 * 1 ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrp hC_sg_pos.le) hexp (Real.exp_pos _).le (by positivity)
          _ = _ := by ring)
    simpa [mul_one] using habs
  -- Bound each `sh j` via `biv_decay_kernel_bound` (with `T = 2^j ≥ 1`, `M_g = 256 * C_sh * (2^j)^(-(d-1))`)!
  have hC_sh1 : 1 ≤ C_sh := le_max_left _ _
  have hC_sh_pos : 0 < C_sh := lt_of_lt_of_le zero_lt_one hC_sh1
  have hsh_bd : ∀ j : ℕ, |bivSignedOffDiag d M pts ρ D (sh j)| ≤
      C_dec * (256 * C_sh) * (d : ℝ) ^ d * W ^ d *
        (((2 : ℝ) ^ j)⁻¹ * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 + ((2 : ℝ) ^ j)⁻¹) := fun j => by
    let Tj : ℝ := (2 : ℝ) ^ j
    have hTj_pos : 0 < Tj := by positivity
    have hTj1 : 1 ≤ Tj := one_le_pow₀ (by norm_num)
    have hCs_all : ∀ k ≤ 4, ∀ v : Ed d,
        ‖iteratedFDeriv ℝ k (shellKVec d ((d : ℝ) - 1) ((2 * Tj) ^ (-2 : ℝ)) (Tj ^ (-2 : ℝ))) v‖ ≤
          C_sh * Tj ^ (-((d : ℝ) - 1) - (k : ℝ)) * Real.exp (-(‖v‖ ^ 2) / (8 * Tj ^ 2)) := by
      intro k hk v
      have hstep : ∀ Ci, Ci ≤ C_sh →
          Ci * Tj ^ (-((d : ℝ) - 1) - (k : ℝ)) * Real.exp (-(‖v‖ ^ 2) / (8 * Tj ^ 2)) ≤
            C_sh * Tj ^ (-((d : ℝ) - 1) - (k : ℝ)) * Real.exp (-(‖v‖ ^ 2) / (8 * Tj ^ 2)) := fun Ci hCi =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCi (Real.rpow_nonneg hTj_pos.le _)) (Real.exp_pos _).le
      interval_cases k
      · exact (hCs0 Tj hTj_pos v).trans (hstep Cs0 (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact (hCs1 Tj hTj_pos v).trans (hstep Cs1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      · exact (hCs2 Tj hTj_pos v).trans (hstep Cs2 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
      · exact (hCs3 Tj hTj_pos v).trans (hstep Cs3 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
      · exact (hCs4 Tj hTj_pos v).trans (hstep Cs4 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
    have hderiv := shellKVec_bilip_deriv_bound hd hC_sh1 hTj_pos hCs_all (fun v => (hA_bilip v).1) hA_norm
    have hdW1 : 1 ≤ (d : ℝ) * W := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    have hMg_nn : 0 ≤ 256 * C_sh * Tj ^ (-((d : ℝ) - 1)) :=
      mul_nonneg (mul_nonneg (by norm_num) hC_sh_pos.le) (Real.rpow_nonneg hTj_pos.le _)
    have hbiv := hC_dec M pts hsep R_dom R_max hR_max hC (boxNormals d) (norm_boxNormals d)
      (boxOffsets d z0 W) (boxClosed d) zc Tj ((d : ℝ) * W) (256 * C_sh * Tj ^ (-((d : ℝ) - 1)))
      hTj1 hdW1 hdW hdom hMg_nn (by rw [← hD_poly]; exact hD_sub)
      (sh j) (hsh_cd j) hderiv
    rw [← hD_poly] at hbiv
    have hT1 : Tj ^ (-((d : ℝ) - 1)) * Tj ^ (d - 2) = Tj⁻¹ := by
      rw [Real.rpow_neg hTj_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast,
        show d - 1 = (d - 2) + 1 by omega, pow_succ]
      field_simp [hTj_pos.ne']
    have hT2 : Tj ^ (-((d : ℝ) - 1)) ≤ Tj⁻¹ := by
      rw [Real.rpow_neg hTj_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
      exact inv_anti₀ hTj_pos (le_self_pow₀ hTj1 (by omega))
    have hpref_nn : 0 ≤ C_dec * (256 * C_sh) * (d : ℝ) ^ d * W ^ d :=
      mul_nonneg (mul_nonneg (mul_nonneg hC_dec_pos.le (mul_nonneg (by norm_num) hC_sh_pos.le))
        (pow_nonneg hd_pos.le d)) (pow_nonneg hW_pos.le d)
    calc |bivSignedOffDiag d M pts ρ D (sh j)|
        ≤ C_dec * ((256 * C_sh * Tj ^ (-((d : ℝ) - 1))) * ((d : ℝ) * W) ^ d * Tj ^ (d - 2) * (Real.log (2 * Tj)) ^ 2 +
            (256 * C_sh * Tj ^ (-((d : ℝ) - 1))) * ((d : ℝ) * W) ^ d) := hbiv
      _ = C_dec * (256 * C_sh) * (d : ℝ) ^ d * W ^ d *
            ((Tj ^ (-((d : ℝ) - 1)) * Tj ^ (d - 2)) * (Real.log (2 * Tj)) ^ 2 + Tj ^ (-((d : ℝ) - 1))) := by
          rw [mul_pow]; ring
      _ ≤ C_dec * (256 * C_sh) * (d : ℝ) ^ d * W ^ d * (Tj⁻¹ * (Real.log (2 * Tj)) ^ 2 + Tj⁻¹) := by
          rw [hT1]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hT2) hpref_nn
  have hsum_geom : ∑ j ∈ Finset.range k_L, (((2 : ℝ) ^ j)⁻¹ * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 + ((2 : ℝ) ^ j)⁻¹) ≤ 22 := by
    rw [Finset.sum_add_distrib]
    have h1 := sum_dyadic_log_sq_le k_L
    have h2 : ∑ j ∈ Finset.range k_L, ((2 : ℝ) ^ j)⁻¹ ≤ 2 := by
      simp_rw [← inv_pow, ← one_div]
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hdiv : ((1 / 2 : ℝ) ^ k_L - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ k_L) := by ring
      rw [hdiv]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k_L]
    linarith
  have hsum_sh : |∑ j ∈ Finset.range k_L, bivSignedOffDiag d M pts ρ D (sh j)| ≤
      C_dec * (256 * C_sh) * (d : ℝ) ^ d * 22 * W ^ d := by
    calc |∑ j ∈ Finset.range k_L, bivSignedOffDiag d M pts ρ D (sh j)|
        ≤ ∑ j ∈ Finset.range k_L, |bivSignedOffDiag d M pts ρ D (sh j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k_L, C_dec * (256 * C_sh) * (d : ℝ) ^ d * W ^ d *
            (((2 : ℝ) ^ j)⁻¹ * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 + ((2 : ℝ) ^ j)⁻¹) :=
          Finset.sum_le_sum fun j _ => hsh_bd j
      _ = C_dec * (256 * C_sh) * (d : ℝ) ^ d * W ^ d *
            ∑ j ∈ Finset.range k_L, (((2 : ℝ) ^ j)⁻¹ * (Real.log (2 * (2 : ℝ) ^ j)) ^ 2 + ((2 : ℝ) ^ j)⁻¹) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_dec * (256 * C_sh) * (d : ℝ) ^ d * W ^ d * 22 :=
          mul_le_mul_of_nonneg_left hsum_geom
            (mul_nonneg (mul_nonneg (mul_nonneg hC_dec_pos.le (mul_nonneg (by norm_num) hC_sh_pos.le))
              (pow_nonneg hd_pos.le d)) (pow_nonneg hW_pos.le d))
      _ = _ := by ring
  rw [hsplit]
  have htri := abs_add_le (bivSignedOffDiag d M pts ρ D g1)
    (∑ j ∈ Finset.range k_L, bivSignedOffDiag d M pts ρ D (sh j))
  dsimp [C_H]; linarith

/-- Smoothness and `C^k` Gaussian decay bound for the unit Gaussian `z ↦ exp (-‖z‖^2)` on `Ed d`. -/
lemma gauss_unit_iteratedFDeriv_bound (d : ℕ) (k : ℕ) :
    ∃ C_gu > 0, ∀ j ≤ k, ∀ w : Ed d,
      ‖iteratedFDeriv ℝ j (fun z : Ed d => Real.exp (-(‖z‖ ^ 2))) w‖ ≤
        C_gu * (1 + ‖w‖) ^ j * Real.exp (-(‖w‖ ^ 2)) := by
  let g : Ed d → ℝ := fun z => Real.exp (-(‖z‖ ^ 2))
  let Φ : Ed d →L[ℝ] (Ed d →L[ℝ] ℝ) := (-2 : ℝ) • innerSL ℝ (E := Ed d)
  have hg_eq : g = fun z => Real.exp (-(inner ℝ z z)) := by
    funext z; dsimp [g]; rw [real_inner_self_eq_norm_sq]
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [hg_eq]
    exact Real.contDiff_exp.comp ((contDiff_id.inner ℝ contDiff_id).neg)
  have hfderiv : fderiv ℝ g = fun z => g z • Φ z := by
    funext z
    have hsq : HasFDerivAt (fun x : Ed d => -(‖x‖ ^ 2)) (Φ z) z := by
      have h1 := ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).neg
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun x => by
        change -(‖x‖ ^ 2) = -(inner ℝ x x)
        rw [real_inner_self_eq_norm_sq])).congr_fderiv ?_
      ext h
      have hcomm : inner ℝ h z = inner ℝ z h := real_inner_comm z h
      simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, smul_eq_mul, Φ]
      change -(inner ℝ z h + inner ℝ h z) = -2 * inner ℝ z h
      linarith
    exact hsq.exp.fderiv
  have hΦ_op : ‖Φ‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    change |(-2 : ℝ) * inner ℝ z h| ≤ 2 * ‖z‖ * ‖h‖
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z h) (by norm_num)
  have hΦ_bd : ∀ j : ℕ, ∀ w : Ed d, ‖iteratedFDeriv ℝ j Φ w‖ ≤ 2 * (1 + ‖w‖) := fun j w => by
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (Φ.le_opNorm w).trans (by nlinarith [hΦ_op, norm_nonneg w])
    | succ j =>
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_one, Φ.fderiv]
        nlinarith [hΦ_op, norm_nonneg w]
      | succ j =>
        rw [← norm_iteratedFDeriv_fderiv]
        have hfc : fderiv ℝ Φ = fun _ => Φ := funext fun _ => Φ.fderiv
        rw [hfc, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        positivity
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, fun j hj w => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  | succ k ih =>
    obtain ⟨Ck, hCk_pos, hCk⟩ := ih
    let C_next : ℝ := max Ck ((∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (2 * Ck) + 1)
    refine ⟨C_next, by positivity, fun j hj w => ?_⟩
    by_cases hjk : j ≤ k
    · exact (hCk j hjk w).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Real.exp_pos _).le)
    · have hj_eq : j = k + 1 := by omega
      subst hj_eq
      change ‖iteratedFDeriv ℝ (k + 1) g w‖ ≤ _
      rw [← norm_iteratedFDeriv_fderiv, hfderiv]
      have hsmul := norm_iteratedFDeriv_smul_le hg_cd Φ.contDiff w
        (show ((k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by simp)
      refine hsmul.trans ?_
      have h1w : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
      have hterm : ∀ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g w‖ * ‖iteratedFDeriv ℝ (k - i) Φ w‖ ≤
            (k.choose i : ℝ) * (2 * Ck) * (1 + ‖w‖) ^ (k + 1) * Real.exp (-(‖w‖ ^ 2)) := fun i hi => by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hgi := (hCk i hik w).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1w hik) hCk_pos.le) (Real.exp_pos _).le)
        have hΦi := hΦ_bd (k - i) w
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g w‖ * ‖iteratedFDeriv ℝ (k - i) Φ w‖
            ≤ (k.choose i : ℝ) * (Ck * (1 + ‖w‖) ^ k * Real.exp (-(‖w‖ ^ 2))) * (2 * (1 + ‖w‖)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hgi (Nat.cast_nonneg _)) hΦi (norm_nonneg _) (by positivity)
          _ = (k.choose i : ℝ) * (2 * Ck) * (1 + ‖w‖) ^ (k + 1) * Real.exp (-(‖w‖ ^ 2)) := by
              rw [pow_succ]; ring
      calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g w‖ * ‖iteratedFDeriv ℝ (k - i) Φ w‖
          ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * Ck) * (1 + ‖w‖) ^ (k + 1) * Real.exp (-(‖w‖ ^ 2)) :=
            Finset.sum_le_sum hterm
        _ = ((∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (2 * Ck)) * (1 + ‖w‖) ^ (k + 1) * Real.exp (-(‖w‖ ^ 2)) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ C_next * (1 + ‖w‖) ^ (k + 1) * Real.exp (-(‖w‖ ^ 2)) := by
            have hle : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (2 * Ck) ≤ C_next :=
              le_trans (by linarith) (le_max_right _ _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (Real.exp_pos _).le

/-- Derivative bound for `c_tr * exp (-‖A(x - y)‖^2 / L^2)` used in `H_box_deriv_trace`. -/
private lemma gauss_trace_deriv_bound {d : ℕ} {C_gu0 C_ep L c_tr : ℝ}
    (hC_gu0_pos : 0 < C_gu0) (hC_ep_pos : 0 < C_ep) (hL_pos : 0 < L)
    (hC_gu0 : ∀ j ≤ 4, ∀ w : Ed d,
      ‖iteratedFDeriv ℝ j (fun z : Ed d => Real.exp (-(‖z‖ ^ 2))) w‖ ≤
        C_gu0 * (1 + ‖w‖) ^ j * Real.exp (-(‖w‖ ^ 2)))
    (hC_ep : ∀ u : ℝ, 0 ≤ u → u ^ (4 : ℕ) * Real.exp (-(u ^ 2) / 2) ≤ C_ep)
    {A : Ed d →L[ℝ] Ed d} (hA_bilip : ∀ v : Ed d, (3 / 4 : ℝ) * ‖v‖ ≤ ‖A v‖) (hA_norm : ‖A‖ ≤ 2) :
    ∀ k ≤ 4, ∀ x y : Ed d,
      ‖iteratedFDeriv ℝ k
        (Function.uncurry (fun x y : Ed d => c_tr * Real.exp (-(‖A (x - y)‖ ^ 2) / L ^ 2))) (x, y)‖ ≤
        (256 * (C_gu0 * (16 * (1 + C_ep))) * |c_tr|) * L ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) := by
  intro k hk x y
  let L_clm : (Ed d × Ed d) →L[ℝ] Ed d := L⁻¹ • (A.comp (subCLM (Ed d)))
  have hL_clm_norm : ‖L_clm‖ ≤ 4 * L⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
    have hc : ‖A.comp (subCLM (Ed d))‖ ≤ 4 :=
      (A.opNorm_comp_le (subCLM (Ed d))).trans (by nlinarith [hA_norm, norm_subCLM_le (Ed d), norm_nonneg A, norm_nonneg (subCLM (Ed d))])
    nlinarith [inv_pos.mpr hL_pos]
  have hg_tr_eq : Function.uncurry (fun x y : Ed d => c_tr * Real.exp (-(‖A (x - y)‖ ^ 2) / L ^ 2)) =
      c_tr • (fun p : Ed d × Ed d => Real.exp (-(‖L_clm p‖ ^ 2))) := by
    funext ⟨a, b⟩
    simp only [Function.uncurry, Pi.smul_apply, smul_eq_mul, L_clm, smul_apply, ContinuousLinearMap.comp_apply,
      subCLM, sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
    congr 2; field_simp [hL_pos.ne']
  have hg_unit_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Ed d => Real.exp (-(‖z‖ ^ 2))) := by
    have heq : (fun z : Ed d => Real.exp (-(‖z‖ ^ 2))) = fun z => Real.exp (-(inner ℝ z z)) := by
      funext z; rw [real_inner_self_eq_norm_sq]
    rw [heq]; exact Real.contDiff_exp.comp ((contDiff_id.inner ℝ contDiff_id).neg)
  rw [hg_tr_eq]
  have hsm := iteratedFDeriv_const_smul_apply (f := fun p : Ed d × Ed d => Real.exp (-(‖L_clm p‖ ^ 2)))
    (a := c_tr) (x := (x, y)) (i := k)
    (((hg_unit_cd.of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp L_clm.contDiff).contDiffAt.of_le
      (by exact_mod_cast hk))
  rw [hsm, norm_smul, Real.norm_eq_abs]
  have hcomp := L_clm.iteratedFDeriv_comp_right (hg_unit_cd.of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
    (x, y) (by exact_mod_cast hk)
  change |c_tr| * ‖iteratedFDeriv ℝ k ((fun z : Ed d => Real.exp (-(‖z‖ ^ 2))) ∘ L_clm) (x, y)‖ ≤ _
  rw [hcomp]
  have hc1 := (iteratedFDeriv ℝ k (fun z : Ed d => Real.exp (-(‖z‖ ^ 2))) (L_clm (x, y))).norm_compContinuousLinearMap_le
    (fun _ => L_clm)
  have hprod : ∏ _a : Fin k, ‖L_clm‖ ≤ 256 * L ^ (-(k : ℤ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ‖L_clm‖ ^ k ≤ (4 * L⁻¹) ^ k := pow_le_pow_left₀ (norm_nonneg _) hL_clm_norm k
      _ = (4 : ℝ) ^ k * (L⁻¹) ^ k := mul_pow _ _ _
      _ ≤ 256 * L ^ (-(k : ℤ)) := by
          rw [zpow_neg, zpow_natCast, inv_pow]
          exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)) (by positivity)
  let w := L_clm (x, y)
  have hpoly : (1 + ‖w‖) ^ k * Real.exp (-(‖w‖ ^ 2) / 2) ≤ 16 * (1 + C_ep) := by
    have h1w : (1 + ‖w‖) ^ k ≤ 16 * (1 + ‖w‖ ^ 4) := by
      by_cases hw1 : ‖w‖ ≤ 1
      · calc (1 + ‖w‖) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
          _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hk
          _ = 16 := by norm_num
          _ ≤ 16 * (1 + ‖w‖ ^ 4) := by nlinarith [pow_nonneg (norm_nonneg w) 4]
      · push Not at hw1
        have h12 : 1 + ‖w‖ ≤ 2 * ‖w‖ := by linarith
        calc (1 + ‖w‖) ^ k ≤ (2 * ‖w‖) ^ k := pow_le_pow_left₀ (by positivity) h12 k
          _ ≤ (2 * ‖w‖) ^ 4 := pow_le_pow_right₀ (by linarith) hk
          _ = 16 * ‖w‖ ^ 4 := by ring
          _ ≤ 16 * (1 + ‖w‖ ^ 4) := by linarith
    have hexp1 : Real.exp (-(‖w‖ ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖w‖])
    have hexp4 : ‖w‖ ^ 4 * Real.exp (-(‖w‖ ^ 2) / 2) ≤ C_ep :=
      hC_ep ‖w‖ (norm_nonneg w)
    calc (1 + ‖w‖) ^ k * Real.exp (-(‖w‖ ^ 2) / 2)
        ≤ 16 * (1 + ‖w‖ ^ 4) * Real.exp (-(‖w‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right h1w (Real.exp_pos _).le
      _ = 16 * (Real.exp (-(‖w‖ ^ 2) / 2) + ‖w‖ ^ 4 * Real.exp (-(‖w‖ ^ 2) / 2)) := by ring
      _ ≤ 16 * (1 + C_ep) := by linarith
  have hgu_w : ‖iteratedFDeriv ℝ k (fun z : Ed d => Real.exp (-(‖z‖ ^ 2))) w‖ ≤
      (C_gu0 * (16 * (1 + C_ep))) * Real.exp (-(‖w‖ ^ 2) / 2) := by
    have h0 := hC_gu0 k hk w
    have hexp_split : Real.exp (-(‖w‖ ^ 2)) = Real.exp (-(‖w‖ ^ 2) / 2) * Real.exp (-(‖w‖ ^ 2) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split] at h0
    calc ‖iteratedFDeriv ℝ k (fun z : Ed d => Real.exp (-(‖z‖ ^ 2))) w‖
        ≤ C_gu0 * ((1 + ‖w‖) ^ k * Real.exp (-(‖w‖ ^ 2) / 2)) * Real.exp (-(‖w‖ ^ 2) / 2) := by
          linarith [show C_gu0 * (1 + ‖w‖) ^ k * (Real.exp (-(‖w‖ ^ 2) / 2) * Real.exp (-(‖w‖ ^ 2) / 2)) =
            C_gu0 * ((1 + ‖w‖) ^ k * Real.exp (-(‖w‖ ^ 2) / 2)) * Real.exp (-(‖w‖ ^ 2) / 2) by ring]
      _ ≤ C_gu0 * (16 * (1 + C_ep)) * Real.exp (-(‖w‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC_gu0_pos.le) (Real.exp_pos _).le
  have hexp_w : Real.exp (-(‖w‖ ^ 2) / 2) ≤ Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hw_norm : ‖w‖ = L⁻¹ * ‖A (x - y)‖ := by
      simp only [w, L_clm, smul_apply, ContinuousLinearMap.comp_apply, subCLM, sub_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hL_pos)]
    rw [hw_norm, mul_pow, inv_pow]
    have hsq : (1 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤ ‖A (x - y)‖ ^ 2 := by nlinarith [hA_bilip (x - y), norm_nonneg (x - y)]
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    field_simp [hL_pos.ne']
    nlinarith
  have hgu_nn : 0 ≤ C_gu0 * (16 * (1 + C_ep)) := by positivity
  calc |c_tr| * ‖(iteratedFDeriv ℝ k (fun z : Ed d => Real.exp (-(‖z‖ ^ 2))) w).compContinuousLinearMap _‖
      ≤ |c_tr| * (‖iteratedFDeriv ℝ k (fun z : Ed d => Real.exp (-(‖z‖ ^ 2))) w‖ * (256 * L ^ (-(k : ℤ)))) :=
        mul_le_mul_of_nonneg_left (hc1.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))) (abs_nonneg _)
    _ ≤ |c_tr| * (((C_gu0 * (16 * (1 + C_ep))) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) * (256 * L ^ (-(k : ℤ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (hgu_w.trans (mul_le_mul_of_nonneg_left hexp_w hgu_nn)) (by positivity)) (abs_nonneg _)
    _ = _ := by ring

/-- Pure-trace identity: `H_D'(A)[A] = -(d - 1) H_D(A) + O(W^d L^(-1) log^2(2W))`. -/
theorem H_box_deriv_trace (d : ℕ) (hd : 2 ≤ d)
    {c_sep ρ C12 : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) (hC12 : 0 < C12) :
    ∃ C_tr > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (R_dom R_max : ℝ), 1 ≤ R_max →
      CoarseCountHyp d M pts ρ R_dom R_max C12 →
      ∀ (z0 : Ed d) {W L : ℝ} (A : Ed d →L[ℝ] Ed d),
        1 ≤ L → L ≤ W → (d : ℝ) * W ≤ R_max → ‖boxCenter d z0 W‖ + 6 * ((d : ℝ) * W) ≤ R_dom →
        ‖A - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 →
        |H_box_deriv d L A A M pts ρ (boxSet d z0 W) +
          ((d : ℝ) - 1) * H_box d L A M pts ρ (boxSet d z0 W)| ≤
          C_tr * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hG_pos : 0 < Real.Gamma (((d : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (half_pos hs_pos)
  obtain ⟨C_dec, hC_dec_pos, hC_dec⟩ := biv_decay_kernel_bound d hd (2 * d) hc_sep hρ hC12 (by norm_num : (0 : ℝ) < 8)
  obtain ⟨C_gu0, hC_gu0_pos, hC_gu0⟩ := gauss_unit_iteratedFDeriv_bound d 4
  obtain ⟨C_ep, hC_ep_pos, hC_ep⟩ := rpow_mul_exp_neg_sq_le (by norm_num : (0 : ℝ) < 2) 4
  obtain ⟨C_sg, hC_sg_pos, hC_sg⟩ := shortK_gauss_bound ((d : ℝ) - 1) hs_pos
  obtain ⟨C_int0, _, hC_int0⟩ := integrable_and_integral_rpow_neg_gauss d hd (by norm_num : (0 : ℝ) < 8)
  let C_gu : ℝ := C_gu0 * (16 * (1 + C_ep))
  let C_amp : ℝ := 256 * C_gu * (2 * (Real.Gamma (((d : ℝ) - 1) / 2))⁻¹)
  let C_tr : ℝ := C_dec * C_amp * (d : ℝ) ^ d * (1 + ((Real.log 2) ^ 2)⁻¹)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C_tr, by positivity, fun M pts hsep R_dom R_max hR_max hC z0 {W L} A hL1 hLW hdW hdom hA => ?_⟩
  have hL_pos : 0 < L := by linarith
  have hW1 : 1 ≤ W := le_trans hL1 hLW
  have hW_pos : 0 < W := by linarith
  let zc : Ed d := boxCenter d z0 W
  let D : Set (Ed d) := boxSet d z0 W
  have hDm : MeasurableSet D := measurableSet_boxSet d z0 W
  have hD_fin : volume D < ⊤ := by rw [volume_boxSet_ennreal d z0 hW_pos.le]; exact ENNReal.ofReal_lt_top
  have hD_sub : D ⊆ Metric.closedBall zc ((d : ℝ) * W) := boxSet_subset_closedBall d z0 hW_pos.le
  have hD_poly : D = PolyRegion d (2 * d) (boxNormals d) (boxOffsets d z0 W) (boxClosed d) :=
    boxSet_eq_polyRegion d z0 W
  have hA_bilip : ∀ v : Ed d, (3 / 4 : ℝ) * ‖v‖ ≤ ‖A v‖ ∧ ‖A v‖ ≤ (5 / 4 : ℝ) * ‖v‖ := fun v => by
    have hdiff : ‖A v - v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
      have := (A - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm v
      simpa using this.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
    have h1 : ‖v‖ - ‖A v‖ ≤ ‖A v - v‖ := by simpa [norm_sub_rev] using norm_sub_norm_le v (A v)
    have h2 : ‖A v‖ - ‖v‖ ≤ ‖A v - v‖ := norm_sub_norm_le (A v) v
    exact ⟨by linarith, by linarith⟩
  have hA_norm : ‖A‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
    linarith [(hA_bilip v).2, norm_nonneg v]
  let c_tr : ℝ := -(2 * (Real.Gamma (((d : ℝ) - 1) / 2))⁻¹ * L ^ (-((d : ℝ) - 1)))
  let g_tr : Ed d → Ed d → ℝ := fun x y => c_tr * Real.exp (-(‖A (x - y)‖ ^ 2) / L ^ 2)
  let g_fl : Ed d → Ed d → ℝ := fun x y => shortK ((d : ℝ) - 1) L ‖A (x - y)‖
  let L_clm : (Ed d × Ed d) →L[ℝ] Ed d := L⁻¹ • (A.comp (subCLM (Ed d)))
  have hL_clm_norm : ‖L_clm‖ ≤ 4 * L⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
    have hc : ‖A.comp (subCLM (Ed d))‖ ≤ 4 :=
      (A.opNorm_comp_le (subCLM (Ed d))).trans (by nlinarith [hA_norm, norm_subCLM_le (Ed d), norm_nonneg A, norm_nonneg (subCLM (Ed d))])
    nlinarith [inv_pos.mpr hL_pos]
  have hg_tr_eq : Function.uncurry g_tr = fun p => c_tr * Real.exp (-(‖L_clm p‖ ^ 2)) := by
    funext ⟨x, y⟩
    simp only [Function.uncurry, g_tr, L_clm, smul_apply, ContinuousLinearMap.comp_apply,
      subCLM, sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
    congr 2; field_simp [hL_pos.ne']
  have hg_unit_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Ed d => Real.exp (-(‖z‖ ^ 2))) := by
    have heq : (fun z : Ed d => Real.exp (-(‖z‖ ^ 2))) = fun z => Real.exp (-(inner ℝ z z)) := by
      funext z; rw [real_inner_self_eq_norm_sq]
    rw [heq]; exact Real.contDiff_exp.comp ((contDiff_id.inner ℝ contDiff_id).neg)
  have hg_tr_cd : ContDiff ℝ 4 (Function.uncurry g_tr) := by
    rw [hg_tr_eq]
    exact contDiff_const.mul ((hg_unit_cd.of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp L_clm.contDiff)
  -- Integrability of `g_tr` and `g_fl` on `D`
  have hg_tr_int : (∀ x ∈ D, IntegrableOn (g_tr x) D volume) ∧
      (∀ y ∈ D, IntegrableOn (fun x => g_tr x y) D volume) ∧
      IntegrableOn (fun x => ∫ y in D, g_tr x y) D volume := by
    have hbd : ∀ x y : Ed d, ‖g_tr x y‖ ≤ |c_tr| := fun x y => by
      rw [Real.norm_eq_abs]; dsimp [g_tr]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (-(‖A (x - y)‖ ^ 2) / L ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
      nlinarith [abs_nonneg c_tr]
    have hcont : Continuous (Function.uncurry g_tr) := hg_tr_cd.continuous
    refine ⟨fun x _ => IntegrableOn.of_bound hD_fin
        (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable |c_tr|
        (Eventually.of_forall fun y => hbd x y),
      fun y _ => IntegrableOn.of_bound hD_fin
        (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable |c_tr|
        (Eventually.of_forall fun x => hbd x y), ?_⟩
    have hprod : IntegrableOn (Function.uncurry g_tr) (D ×ˢ D) (volume.prod volume) :=
      IntegrableOn.of_bound (by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hD_fin hD_fin)
        hcont.aestronglyMeasurable |c_tr| (Eventually.of_forall fun p => hbd p.1 p.2)
    rw [IntegrableOn, ← Measure.prod_restrict] at hprod; exact hprod.integral_prod_left
  obtain ⟨hh_int, hh_le⟩ := hC_int0 hL_pos
  have hg_fl_int : (∀ x ∈ D, IntegrableOn (g_fl x) D volume) ∧
      (∀ y ∈ D, IntegrableOn (fun x => g_fl x y) D volume) ∧
      IntegrableOn (fun x => ∫ y in D, g_fl x y) D volume := by
    have hsh_m : Measurable (shortK ((d : ℝ) - 1) L) := measurable_shortK hs_pos hL_pos
    have hm : Measurable (Function.uncurry g_fl) :=
      hsh_m.comp (A.continuous.comp (subCLM (Ed d)).continuous).norm.measurable
    have hpt : ∀ x y : Ed d, x ≠ y → |g_fl x y| ≤ (C_sg * (2 : ℝ) ^ (d - 1)) *
        (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) := fun x y hxy => by
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hbil : (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖A (x - y)‖ := by linarith [(hA_bilip (x - y)).1]
      dsimp [g_fl]; rw [abs_of_nonneg (shortK_nonneg hs_pos hL_pos _)]
      refine (hC_sg L hL_pos _ (by linarith)).trans ?_
      have hrp : ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1)) := by
        have h := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hbil (by linarith)
        rw [Real.mul_rpow (by norm_num) hxy_pos.le] at h
        have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
        rwa [h2] at h
      have hexp : Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * L ^ 2)) ≤ Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : (1 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤ ‖A (x - y)‖ ^ 2 := by nlinarith [norm_nonneg (x - y)]
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      calc C_sg * ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * L ^ 2))
          ≤ C_sg * ((2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrp hC_sg_pos.le) hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    have hy_i : ∀ x ∈ D, IntegrableOn (g_fl x) D volume := fun x _ => by
      have hdom := ((hh_int.comp_sub_left x).const_mul (C_sg * (2 : ℝ) ^ (d - 1))).integrableOn (s := D)
      refine hdom.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D x)] with y hne
      rw [Real.norm_eq_abs]; exact hpt x y (Ne.symm hne)
    have hx_i : ∀ y ∈ D, IntegrableOn (fun x => g_fl x y) D volume := fun y _ => by
      have hdom := ((hh_int.comp_sub_right y).const_mul (C_sg * (2 : ℝ) ^ (d - 1))).integrableOn (s := D)
      refine hdom.mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards [compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D y)] with x hne
      rw [Real.norm_eq_abs]; exact hpt x y hne
    have hd_i : IntegrableOn (fun x => ∫ y in D, g_fl x y) D volume := by
      have hmd : AEStronglyMeasurable (fun x => ∫ y in D, g_fl x y) (volume.restrict D) :=
        (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict D)).aestronglyMeasurable
      refine IntegrableOn.of_bound hD_fin hmd ((C_sg * (2 : ℝ) ^ (d - 1)) * (C_int0 * L)) ?_
      filter_upwards [ae_restrict_mem hDm] with x hx
      rw [Real.norm_eq_abs]
      have hdom := ((hh_int.comp_sub_left x).const_mul (C_sg * (2 : ℝ) ^ (d - 1))).integrableOn (s := D)
      calc |∫ y in D, g_fl x y|
          ≤ ∫ y in D, ‖g_fl x y‖ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := g_fl x)
        _ ≤ ∫ y in D, (C_sg * (2 : ℝ) ^ (d - 1)) * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) := by
            refine integral_mono_ae (hy_i x hx).norm hdom ?_
            filter_upwards [compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D x)] with y hne
            rw [Real.norm_eq_abs]; exact hpt x y (Ne.symm hne)
        _ = (C_sg * (2 : ℝ) ^ (d - 1)) * ∫ y in D, ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) :=
            integral_const_mul _ _
        _ ≤ (C_sg * (2 : ℝ) ^ (d - 1)) * (C_int0 * L) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ∫ y in D, _ ≤ ∫ y : Ed d, _ := setIntegral_le_integral (hh_int.comp_sub_left x)
                    (Eventually.of_forall fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)
              _ = ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2)) :=
                  integral_sub_left_eq_self
                    (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2))) volume x
              _ ≤ C_int0 * L := hh_le
    exact ⟨hy_i, hx_i, hd_i⟩
  -- Rewrite `H_box_deriv + (d - 1) * H_box = bivSignedOffDiag g_tr` via `mul_deriv_shortK`
  have htr_id : H_box_deriv d L A A M pts ρ D + ((d : ℝ) - 1) * H_box d L A M pts ρ D =
      bivSignedOffDiag d M pts ρ D g_tr := by
    have hinj : ∀ p q : Fin M, pts p ∈ D → pts q ∈ D → p ≠ q → pts p ≠ pts q := fun p q _ _ hpq h => by
      have := hsep p q hpq; rw [h, sub_self, norm_zero] at this; linarith
    have hcongr : H_box_deriv d L A A M pts ρ D =
        bivSignedOffDiag d M pts ρ D (fun x y => g_tr x y + (-((d : ℝ) - 1)) * g_fl x y) := by
      unfold H_box_deriv
      refine bivSignedOffDiag_congr (by omega) hDm (fun x _ y _ hxy => ?_) hinj
      simp only [hxy, ↓reduceIte]
      have hr_pos : 0 < ‖A (x - y)‖ := by linarith [(hA_bilip (x - y)).1, norm_pos_iff.mpr (sub_ne_zero.mpr hxy)]
      have hmul := mul_deriv_shortK hs_pos hL_pos hr_pos
      rw [real_inner_self_eq_norm_sq, show shortKDeriv ((d : ℝ) - 1) L ‖A (x - y)‖ / ‖A (x - y)‖ * ‖A (x - y)‖ ^ 2 =
        ‖A (x - y)‖ * shortKDeriv ((d : ℝ) - 1) L ‖A (x - y)‖ by field_simp [hr_pos.ne']]
      rw [hmul]; dsimp [g_tr, g_fl, c_tr]; ring
    have hadd := bivSignedOffDiag_add (M := M) (pts := pts) (ρ := ρ)
      hg_tr_int.1 (fun x hx => (hg_fl_int.1 x hx).const_mul (-((d : ℝ) - 1)))
      hg_tr_int.2.1 (fun y hy => (hg_fl_int.2.1 y hy).const_mul (-((d : ℝ) - 1)))
      hg_tr_int.2.2 (show IntegrableOn (fun x => ∫ y in D, (-((d : ℝ) - 1)) * g_fl x y) D volume by
        simp_rw [integral_const_mul]; exact hg_fl_int.2.2.const_mul (-((d : ℝ) - 1))) hDm
    have hsmul := bivSignedOffDiag_smul (M := M) (pts := pts) (ρ := ρ) (S := D) (-((d : ℝ) - 1)) g_fl
    rw [hcongr, hadd, hsmul]; unfold H_box; ring
  -- Apply `biv_decay_kernel_bound` to `g_tr` at scale `T = L`
  have hc_abs : |c_tr| = 2 * (Real.Gamma (((d : ℝ) - 1) / 2))⁻¹ * L ^ (-((d : ℝ) - 1)) := by
    dsimp [c_tr]; rw [abs_neg, abs_of_pos (by positivity)]
  have hderiv : ∀ k ≤ 4, ∀ x y : Ed d,
      ‖iteratedFDeriv ℝ k (Function.uncurry g_tr) (x, y)‖ ≤
        (C_amp * L ^ (-((d : ℝ) - 1))) * L ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) := by
    intro k hk x y
    have h0 := gauss_trace_deriv_bound (c_tr := c_tr) hC_gu0_pos hC_ep_pos hL_pos hC_gu0 hC_ep
      (fun v => (hA_bilip v).1) hA_norm k hk x y
    refine h0.trans_eq ?_
    rw [hc_abs]; dsimp [C_amp, C_gu]; ring
  have hdW1 : 1 ≤ (d : ℝ) * W := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hbiv := hC_dec M pts hsep R_dom R_max hR_max hC (boxNormals d) (norm_boxNormals d)
    (boxOffsets d z0 W) (boxClosed d) zc L ((d : ℝ) * W) (C_amp * L ^ (-((d : ℝ) - 1)))
    hL1 hdW1 hdW hdom (by positivity)
    (by rw [← hD_poly]; exact hD_sub) g_tr hg_tr_cd hderiv
  rw [← hD_poly] at hbiv
  rw [htr_id]
  have hL1_eq : L ^ (-((d : ℝ) - 1)) * L ^ (d - 2) = L⁻¹ := by
    rw [Real.rpow_neg hL_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast,
      show d - 1 = (d - 2) + 1 by omega, pow_succ]
    field_simp [hL_pos.ne']
  have hL2_le : L ^ (-((d : ℝ) - 1)) ≤ L⁻¹ := by
    rw [Real.rpow_neg hL_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
    exact inv_anti₀ hL_pos (le_self_pow₀ hL1 (by omega))
  have hlog_le : (Real.log (2 * L)) ^ 2 ≤ (Real.log (2 * W)) ^ 2 := by
    have h1 : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith only [hL1])
    have h2 : Real.log (2 * L) ≤ Real.log (2 * W) := Real.log_le_log (by linarith only [hL_pos]) (by linarith only [hLW])
    exact pow_le_pow_left₀ h1 h2 2
  have hone_le : 1 ≤ ((Real.log 2) ^ 2)⁻¹ * (Real.log (2 * W)) ^ 2 := by
    have h2 : Real.log 2 ≤ Real.log (2 * W) := Real.log_le_log (by norm_num) (by linarith only [hW1])
    have hsq : (Real.log 2) ^ 2 ≤ (Real.log (2 * W)) ^ 2 := pow_le_pow_left₀ hlog2_pos.le h2 2
    rw [inv_mul_eq_div, one_le_div (sq_pos_of_pos hlog2_pos)]
    exact hsq
  have hC_amp_nn : 0 ≤ C_amp := by dsimp [C_amp, C_gu]; positivity
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hcoeff_nn : 0 ≤ C_dec * C_amp * (d : ℝ) ^ d * W ^ d :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_dec_pos.le hC_amp_nn) (pow_nonneg hd_pos.le d)) (pow_nonneg hW_pos.le d)
  calc |bivSignedOffDiag d M pts ρ D g_tr|
      ≤ C_dec * ((C_amp * L ^ (-((d : ℝ) - 1))) * ((d : ℝ) * W) ^ d * L ^ (d - 2) * (Real.log (2 * L)) ^ 2 +
          (C_amp * L ^ (-((d : ℝ) - 1))) * ((d : ℝ) * W) ^ d) := hbiv
    _ = C_dec * C_amp * (d : ℝ) ^ d * W ^ d *
          ((L ^ (-((d : ℝ) - 1)) * L ^ (d - 2)) * (Real.log (2 * L)) ^ 2 + L ^ (-((d : ℝ) - 1))) := by
        rw [mul_pow]; ring
    _ ≤ C_dec * C_amp * (d : ℝ) ^ d * W ^ d *
          (L⁻¹ * (Real.log (2 * W)) ^ 2 + L⁻¹ * (((Real.log 2) ^ 2)⁻¹ * (Real.log (2 * W)) ^ 2)) := by
        rw [hL1_eq]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hL_pos.le))
          (hL2_le.trans (le_mul_of_one_le_right (inv_nonneg.mpr hL_pos.le) hone_le))) hcoeff_nn
    _ = C_tr * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by dsimp [C_tr]; ring

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergyFlat
