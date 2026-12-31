import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2bLocalPotential
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszInv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3cBlowupRigidity

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2bLocalPotential
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3cBlowupRigidity

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3dSepAndInitialCount

/-! ### 1. Microscopic Separation and Covering (§5) -/

/-- Natural-scale microscopic separation and covering for all global Riesz minimizers (§5). -/
theorem minimizer_separation_and_covering {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) :
    ∃ (c_sep C_cov : ℝ), 0 < c_sep ∧ 0 < C_cov ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d), IsMinimizer d s N x →
        (∀ i j : Fin N, i ≠ j → c_sep * h0 d N ≤ ‖(x i : Amb d) - (x j : Amb d)‖) ∧
        (∀ z : S d, ∃ i : Fin N, ‖(x i : Amb d) - (z : Amb d)‖ ≤ C_cov * h0 d N) := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨K_max, hK_ge1, hK_bdd⟩ := KAnom_bdd hd hs_gt hsd
  obtain ⟨N₀, hN₀⟩ := hAnom_tendsto_zero hd hs0 hsd (ε := 1 / 16) (by norm_num)
  obtain ⟨Cfb, hCfb, hfar_bd⟩ := Ffar_abs_le_on_ball hd hs_gt hsd
  let B16 : ℝ := Cfb * ((16 : ℝ) ^ d * (1 + 2 * 16 : ℝ) ^ ((d : ℝ) - s) +
    (16 : ℝ) ^ ((d : ℝ) - s - 1) * 4)
  have hB16_nn : 0 ≤ B16 := by positivity
  let I := uniformPotential d s
  have hI_pos : 0 < I := uniformPotential_pos hd hsd
  let c_large : ℝ := min 16 ((K_max * B16 + 1) ^ (-1 / s))
  let c_small : ℝ := ((max N₀ 2 : ℝ) ^ 2 * I + 1) ^ (-1 / s)
  let c_sep : ℝ := min c_large c_small
  let C_cov : ℝ := 2 * K_max ^ ((1 : ℝ) / (d : ℝ))
  refine ⟨c_sep, C_cov, by positivity, by positivity, fun N hN x hmin => ?_⟩
  obtain ⟨hK_le, hh_le⟩ := hK_bdd N hN x hmin
  have hh_pos : 0 < hAnom d N x := hAnom_pos (by omega) x
  have hh0_pos : 0 < h0 d N := h0_pos (by omega)
  have hh0_le_h : h0 d N ≤ hAnom d N x := h0_le_hAnom d N x
  constructor
  · intro i j hij
    by_cases hN_big : N₀ ≤ N
    · have hsmall : hAnom d N x ≤ 1 / 16 := hN₀ N hN_big x hmin
      set h := hAnom d N x
      by_cases hfar_ij : 16 * h < ‖(x i : Amb d) - (x j : Amb d)‖
      · have h1 : c_sep ≤ 16 := le_trans (min_le_left _ _) (min_le_left _ _)
        calc c_sep * h0 d N ≤ 16 * h0 d N := mul_le_mul_of_nonneg_right h1 hh0_pos.le
          _ ≤ 16 * h := mul_le_mul_of_nonneg_left hh0_le_h (by norm_num)
          _ ≤ ‖(x i : Amb d) - (x j : Amb d)‖ := hfar_ij.le
      · push Not at hfar_ij
        let z := x i
        let U := tangentFrame z
        have hU := tangentFrame_ortho z
        have hfar0 : |Ffar d N s x (by omega) z U 16 0| ≤ B16 :=
          hfar_bd N hN x hmin z U hU le_rfl (by norm_num) (by linarith) 0
            (Metric.mem_closedBall_self (by norm_num))
        have hj_near : j ∈ nearIdx d N x z 16 := by
          simp only [nearIdx, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [norm_sub_rev]; exact hfar_ij
        have hi_near : i ∈ nearIdx d N x z 16 := by
          simp only [nearIdx, Finset.mem_filter, Finset.mem_univ, true_and, z, sub_self, norm_zero]
          positivity
        have hU_nonpos : Uscaled s x (by omega) i z ≤ 0 :=
          Uscaled_self_nonpos (by omega) (by omega) x i
        -- Express Uscaled i z = (h^s / K) * ∑_{k ∈ nearIdx \ {i}} ‖z - x k‖^(-s) + Ffar(0)
        have hst0 : stereo z U h 0 = (z : Amb d) := by
          unfold stereo; simp
        have hU_decomp : Uscaled s x (by omega) i z =
            (h ^ s / KAnom d N x) *
              (∑ k ∈ (nearIdx d N x z 16).erase i, ‖(z : Amb d) - (x k : Amb d)‖ ^ (-s)) +
            Ffar d N s x (by omega) z U 16 0 := by
          unfold Uscaled exclPot Ffar
          rw [hst0]
          have hpart : (∑ k ∈ Finset.univ.erase i, ‖(z : Amb d) - (x k : Amb d)‖ ^ (-s)) =
              (∑ k ∈ (nearIdx d N x z 16).erase i, ‖(z : Amb d) - (x k : Amb d)‖ ^ (-s)) +
              (∑ k ∈ farIdx d N x z 16, ‖(z : Amb d) - (x k : Amb d)‖ ^ (-s)) := by
            have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
              (fun k : Fin N => ‖(x k : Amb d) - (z : Amb d)‖ ≤ 16 * h)
              (fun k : Fin N => ‖(z : Amb d) - (x k : Amb d)‖ ^ (-s))).symm
            rw [h1]
            congr 1
            · refine Finset.sum_congr ?_ fun _ _ => rfl
              ext k; simp [nearIdx, Finset.mem_erase, h, and_comm]
            · refine Finset.sum_congr ?_ fun _ _ => rfl
              ext k; simp only [farIdx, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                true_and, and_true, not_le, h]
              constructor
              · exact And.right
              · intro hgt
                refine ⟨?_, hgt⟩
                intro hki; subst hki; rw [sub_self, norm_zero] at hgt; linarith
          rw [hpart]; ring
        have hKpos : 0 < KAnom d N x := KAnom_pos (by omega) (by omega) x
        have hj_in : j ∈ (nearIdx d N x z 16).erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, hj_near⟩
        have hsingle_le : ‖(z : Amb d) - (x j : Amb d)‖ ^ (-s) ≤
            ∑ k ∈ (nearIdx d N x z 16).erase i, ‖(z : Amb d) - (x k : Amb d)‖ ^ (-s) :=
          Finset.single_le_sum (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hj_in
        have hterm_le : (h ^ s / KAnom d N x) * ‖(z : Amb d) - (x j : Amb d)‖ ^ (-s) ≤ B16 := by
          have h1 : (h ^ s / KAnom d N x) * ‖(z : Amb d) - (x j : Amb d)‖ ^ (-s) ≤
              -Ffar d N s x (by omega) z U 16 0 := by
            have h2 := mul_le_mul_of_nonneg_left hsingle_le
              (div_nonneg (Real.rpow_nonneg hh_pos.le s) hKpos.le)
            linarith
          linarith [(abs_le.mp hfar0).1]
        have hd_pos : 0 < ‖(x i : Amb d) - (x j : Amb d)‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (fun heq => hij (hmin.1 (Subtype.ext heq))))
        have hrpow_le : (‖(x i : Amb d) - (x j : Amb d)‖ / h) ^ (-s) ≤ K_max * B16 + 1 := by
          have h1 : (‖(x i : Amb d) - (x j : Amb d)‖ / h) ^ (-s) =
              h ^ s * ‖(z : Amb d) - (x j : Amb d)‖ ^ (-s) := by
            rw [Real.div_rpow hd_pos.le hh_pos.le, Real.rpow_neg hh_pos.le, div_inv_eq_mul, mul_comm]
          rw [h1]
          have h2 : h ^ s * ‖(z : Amb d) - (x j : Amb d)‖ ^ (-s) ≤ KAnom d N x * B16 := by
            have hdiv : h ^ s * ‖(z : Amb d) - (x j : Amb d)‖ ^ (-s) / KAnom d N x ≤ B16 := by
              have hrew : h ^ s * ‖(z : Amb d) - (x j : Amb d)‖ ^ (-s) / KAnom d N x =
                  (h ^ s / KAnom d N x) * ‖(z : Amb d) - (x j : Amb d)‖ ^ (-s) := by ring
              rw [hrew]; exact hterm_le
            linarith [(div_le_iff₀ hKpos).mp hdiv]
          have h3 : KAnom d N x * B16 ≤ K_max * B16 := mul_le_mul_of_nonneg_right hK_le hB16_nn
          linarith
        have hdiv_ge : (K_max * B16 + 1) ^ (-1 / s) ≤ ‖(x i : Amb d) - (x j : Amb d)‖ / h := by
          have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (div_pos hd_pos hh_pos) (-s))
            hrpow_le (show (-1 / s) ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hs0.le)
          rw [← Real.rpow_mul (div_nonneg hd_pos.le hh_pos.le),
            show (-s) * (-1 / s) = 1 by field_simp [hs0.ne'], Real.rpow_one] at hpow
          exact hpow
        have hge_h : (K_max * B16 + 1) ^ (-1 / s) * h ≤ ‖(x i : Amb d) - (x j : Amb d)‖ :=
          (le_div_iff₀ hh_pos).mp hdiv_ge
        have hc_le : c_sep ≤ (K_max * B16 + 1) ^ (-1 / s) :=
          le_trans (min_le_left _ _) (min_le_right _ _)
        calc c_sep * h0 d N ≤ (K_max * B16 + 1) ^ (-1 / s) * h0 d N :=
              mul_le_mul_of_nonneg_right hc_le hh0_pos.le
          _ ≤ (K_max * B16 + 1) ^ (-1 / s) * h :=
              mul_le_mul_of_nonneg_left hh0_le_h (by positivity)
          _ ≤ ‖(x i : Amb d) - (x j : Amb d)‖ := hge_h
    · push Not at hN_big
      have hE := rieszEnergy_le_uniformPotential hd hs0 hsd hN hmin
      have hterm : ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s) ≤ rieszEnergy s x := by
        unfold rieszEnergy
        have h1 : ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s) ≤
            ∑ k : Fin N, if i = k then (0 : ℝ) else ‖(x i : Amb d) - (x k : Amb d)‖ ^ (-s) := by
          have h2 := Finset.single_le_sum (s := Finset.univ)
            (f := fun k : Fin N => if i = k then (0 : ℝ) else ‖(x i : Amb d) - (x k : Amb d)‖ ^ (-s))
            (fun k _ => by split_ifs; exact le_rfl; exact Real.rpow_nonneg (norm_nonneg _) _)
            (Finset.mem_univ j)
          simpa only [hij, ↓reduceIte] using h2
        exact h1.trans (Finset.single_le_sum (s := Finset.univ)
          (f := fun a : Fin N => ∑ b : Fin N, if a = b then (0 : ℝ) else ‖(x a : Amb d) - (x b : Amb d)‖ ^ (-s))
          (fun a _ => Finset.sum_nonneg fun b _ => by
            split_ifs; exact le_rfl; exact Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.mem_univ i))
      have hN_le : (N : ℝ) ≤ (max N₀ 2 : ℝ) := by
        have : N ≤ max N₀ 2 := le_trans hN_big.le (le_max_left _ _)
        exact_mod_cast this
      have hrpow_le : ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s) ≤ (max N₀ 2 : ℝ) ^ 2 * I + 1 := by
        have h1 : (N : ℝ) * ((N : ℝ) - 1) ≤ (max N₀ 2 : ℝ) ^ 2 := by nlinarith
        have h2 : (N : ℝ) * ((N : ℝ) - 1) * I ≤ (max N₀ 2 : ℝ) ^ 2 * I :=
          mul_le_mul_of_nonneg_right h1 hI_pos.le
        linarith
      have hd_pos : 0 < ‖(x i : Amb d) - (x j : Amb d)‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (fun heq => hij (hmin.1 (Subtype.ext heq))))
      have hdist_ge : c_small ≤ ‖(x i : Amb d) - (x j : Amb d)‖ := by
        have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd_pos (-s))
          hrpow_le (show (-1 / s) ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hs0.le)
        rw [← Real.rpow_mul hd_pos.le, show (-s) * (-1 / s) = 1 by field_simp [hs0.ne'],
          Real.rpow_one] at hpow
        exact hpow
      calc c_sep * h0 d N ≤ c_small * 1 :=
            mul_le_mul (min_le_right _ _) (h0_le_one (by omega)) hh0_pos.le (by positivity)
        _ = c_small := mul_one _
        _ ≤ ‖(x i : Amb d) - (x j : Amb d)‖ := hdist_ge
  · intro z
    have hcov := card_closedBall_ge_one_of_gt_hAnom hd (by omega) x z (r := 2 * hAnom d N x) (by linarith)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hcov)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i, hi.trans (by dsimp [C_cov]; linarith)⟩

/-! ### 2. Zero-Mean Rescaled Potential `F0`, Anchor Bound, and Tail Bound (§5, §12) -/

/-- Zero-mean rescaled Riesz potential `F0(y) = h0^s (Φ(y) - N * I)` on `S d` (§12). -/
noncomputable def F0 {d N : ℕ} (s : ℝ) (x : Fin N → S d) (y : S d) : ℝ :=
  (h0 d N) ^ s * (totalPot s x y - (N : ℝ) * uniformPotential d s)

lemma F0_integrable_and_mean_zero {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ))
    {N : ℕ} (x : Fin N → S d) :
    Integrable (F0 s x) (surfMeasure d) ∧ ∫ y : S d, F0 s x y ∂(surfMeasure d) = 0 := by
  have hint_i : ∀ i : Fin N, Integrable (fun y : S d => ‖(y : Amb d) - (x i : Amb d)‖ ^ (-s))
      (surfMeasure d) := fun i => integrable_riesz_surfMeasure hd hs0 hsd (x i)
  have hint_tot : Integrable (totalPot s x) (surfMeasure d) :=
    integrable_finsetSum Finset.univ fun i _ => hint_i i
  have hint_F0 : Integrable (F0 s x) (surfMeasure d) :=
    (hint_tot.sub (integrable_const _)).const_mul _
  refine ⟨hint_F0, ?_⟩
  unfold F0
  rw [integral_const_mul, integral_sub hint_tot (integrable_const _)]
  unfold totalPot
  rw [integral_finsetSum Finset.univ fun i _ => hint_i i]
  have hterm : ∀ i : Fin N,
      ∫ y : S d, ‖(y : Amb d) - (x i : Amb d)‖ ^ (-s) ∂(surfMeasure d) =
        sphereArea d * uniformPotential d s := fun i => by
    have h1 := (integral_riesz_sigma hd hsd (x i)).2
    rw [integral_sigma, smul_eq_mul] at h1
    have hA_ne : sphereArea d ≠ 0 := (sphereArea_pos d).ne'
    have := congr_arg (sphereArea d * ·) h1
    simp only [← mul_assoc, mul_inv_cancel₀ hA_ne, one_mul] at this
    exact this
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [integral_const, smul_eq_mul]
  change (h0 d N) ^ s * ((N : ℝ) * (sphereArea d * uniformPotential d s) -
    sphereArea d * ((N : ℝ) * uniformPotential d s)) = 0
  ring

/-- Helper: constant `C_a` part of the weighted tail integral bound in `F0_anchor_local_and_tail_bounds`. -/
private lemma F0_weighted_tail_const_part {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {α C_a : ℝ}
    (hα0 : 0 < α) (hCa_pos : 0 < C_a) (z : S d) {T : ℝ} (hT : 2 ≤ T) :
    (h0 d N) ^ (-(d : ℝ)) *
      ∫ y in {y : S d | T * h0 d N ≤ ‖(y : Amb d) - (z : Amb d)‖},
        (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * C_a ∂(surfMeasure d) ≤
    (C_a * sphereArea d * (capArea d 2)⁻¹ * (2 / α + 1)) * T ^ (-α) := by
  have hh0_pos : 0 < h0 d N := h0_pos (by omega)
  have hA_pos : 0 < sphereArea d := sphereArea_pos d
  let C_const_tail : ℝ := C_a * sphereArea d * (capArea d 2)⁻¹ * (2 / α + 1)
  have hCconst_pos : 0 < C_const_tail := by
    have hcap2 := capArea_two_pos hd
    dsimp only [C_const_tail]; positivity
  let tail0 : Set (S d) := {y : S d | T * h0 d N ≤ ‖(y : Amb d) - (z : Amb d)‖}
  have htail0_meas : MeasurableSet tail0 :=
    measurableSet_le measurable_const (continuous_subtype_val.sub continuous_const).norm.measurable
  by_cases hTh2 : 2 ≤ T * h0 d N
  · have hsub_shell : tail0 ⊆ {y : S d | ‖(y : Amb d) - (z : Amb d)‖ = 2} := fun y hy =>
      le_antisymm (norm_sub_le_two_on_sphere y z) (hTh2.trans hy)
    have hnull : surfMeasure d tail0 = 0 := by
      have hsig0 := sigma_sphere_shell_eq_zero hd z 2
      rw [sigma_apply] at hsig0
      have hs0' : surfMeasure d {y : S d | ‖(y : Amb d) - (z : Amb d)‖ = 2} = 0 :=
        (mul_eq_zero.mp hsig0).resolve_left
          (ENNReal.ofReal_pos.mpr (inv_pos.mpr hA_pos)).ne'
      exact le_antisymm ((measure_mono hsub_shell).trans hs0'.le) bot_le
    rw [setIntegral_measure_zero _ hnull, mul_zero]
    exact mul_nonneg hCconst_pos.le (Real.rpow_nonneg (by linarith) _)
  · push Not at hTh2
    let g_rad : ℝ → ℝ := fun t => if T * h0 d N ≤ t then (t / h0 d N) ^ (-(d : ℝ) - α) else 0
    have hg_meas : Measurable g_rad :=
      Measurable.ite measurableSet_Ici
        ((measurable_id.div_const (h0 d N)).pow_const _) measurable_const
    have hg_nn : ∀ t ∈ Set.Ioo (0 : ℝ) 2, 0 ≤ g_rad t := fun t ht => by
      dsimp only [g_rad]; split_ifs
      · exact Real.rpow_nonneg (div_nonneg ht.1.le hh0_pos.le) _
      · exact le_rfl
    have hg_int : IntegrableOn (fun t : ℝ => capWeight d t * g_rad t) (Set.Ioo (0 : ℝ) 2) volume := by
      have hbd : ∀ t ∈ Set.Ioo (0 : ℝ) 2, ‖capWeight d t * g_rad t‖ ≤ 2 ^ (d - 1) * T ^ (-(d : ℝ) - α) := by
        intro t ht
        have ht2 : t ^ 2 < 4 := by nlinarith only [ht.1, ht.2]
        have h1mt_nn : 0 ≤ 1 - t ^ 2 / 4 := by linarith
        have h1mt_le : 1 - t ^ 2 / 4 ≤ 1 := by linarith [sq_nonneg t]
        have hcw_nn : 0 ≤ capWeight d t := by
          unfold capWeight; exact mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg h1mt_nn _)
        have hcw_le : capWeight d t ≤ 2 ^ (d - 1) := by
          unfold capWeight
          have hexp : 0 ≤ ((d : ℝ) - 2) / 2 := by
            have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            linarith
          have h1 : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 :=
            Real.rpow_le_one h1mt_nn h1mt_le hexp
          have h2 : t ^ (d - 1) ≤ 2 ^ (d - 1) := pow_le_pow_left₀ ht.1.le ht.2.le _
          calc t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)
              ≤ t ^ (d - 1) * 1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg ht.1.le _)
            _ = t ^ (d - 1) := mul_one _
            _ ≤ 2 ^ (d - 1) := h2
        have hg_le : g_rad t ≤ T ^ (-(d : ℝ) - α) := by
          dsimp only [g_rad]; split_ifs with hcond
          · refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
            rw [le_div_iff₀ hh0_pos]; exact hcond
          · exact Real.rpow_nonneg (by linarith) _
        rw [Real.norm_of_nonneg (mul_nonneg hcw_nn (hg_nn t ht))]
        exact mul_le_mul hcw_le hg_le (hg_nn t ht) (by positivity)
      refine (integrableOn_const (C := 2 ^ (d - 1) * T ^ (-(d : ℝ) - α))
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
      · have hcw_meas : Measurable (capWeight d) := by
          unfold capWeight
          exact (measurable_id.pow_const (d - 1)).mul
            (((measurable_const (a := (1 : ℝ))).sub ((measurable_id.pow_const 2).div_const 4)).pow_const
              (((d : ℝ) - 2) / 2))
        exact (hcw_meas.mul hg_meas).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hbd t ht
    have hrad := (sigma_radial_integral hd z hg_meas hg_nn hg_int).2
    rw [integral_sigma, smul_eq_mul] at hrad
    have hsurf_eq : ∫ y in tail0, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) ∂(surfMeasure d) =
        sphereArea d * (capArea d 2)⁻¹ * ∫ t in Set.Ioo (0 : ℝ) 2, capWeight d t * g_rad t := by
      have h1 : ∫ y : S d, g_rad ‖(y : Amb d) - (z : Amb d)‖ ∂(surfMeasure d) =
          sphereArea d * (capArea d 2)⁻¹ * ∫ t in Set.Ioo (0 : ℝ) 2, capWeight d t * g_rad t := by
        have := congr_arg (sphereArea d * ·) hrad
        simp only [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul] at this
        exact this
      rw [← integral_indicator htail0_meas]
      have hcongr : (fun y : S d => tail0.indicator (fun y =>
          (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α)) y) =
          fun y : S d => g_rad ‖(y : Amb d) - (z : Amb d)‖ := by
        ext y; by_cases hy : y ∈ tail0
        · rw [Set.indicator_of_mem hy]; simp [g_rad, show T * h0 d N ≤ ‖(y : Amb d) - (z : Amb d)‖ from hy]
        · rw [Set.indicator_of_notMem hy]; simp [g_rad, show ¬ T * h0 d N ≤ ‖(y : Amb d) - (z : Amb d)‖ from hy]
      rw [hcongr, h1]
    have h1d_bound : ∫ t in Set.Ioo (0 : ℝ) 2, capWeight d t * g_rad t ≤
        (h0 d N) ^ ((d : ℝ) + α) * ((T * h0 d N) ^ (-α) / α) := by
      have hcont : ContinuousOn (fun t : ℝ => (h0 d N) ^ ((d : ℝ) + α) * t ^ (-1 - α))
          (Set.Icc (T * h0 d N) 2) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht =>
          Or.inl (lt_of_lt_of_le (by positivity) ht.1).ne')
      have hint_icc : IntegrableOn (fun t : ℝ => (h0 d N) ^ ((d : ℝ) + α) * t ^ (-1 - α))
          (Set.Icc (T * h0 d N) 2) volume :=
        hcont.integrableOn_compact isCompact_Icc
      have hdom_1d : IntegrableOn (fun t : ℝ => (Set.Icc (T * h0 d N) 2).indicator
          (fun t => (h0 d N) ^ ((d : ℝ) + α) * t ^ (-1 - α)) t) (Set.Ioo (0 : ℝ) 2) volume :=
        (IntegrableOn.integrable_indicator hint_icc measurableSet_Icc).integrableOn
      have hpt_1d : ∀ t ∈ Set.Ioo (0 : ℝ) 2, capWeight d t * g_rad t ≤
          (Set.Icc (T * h0 d N) 2).indicator (fun t => (h0 d N) ^ ((d : ℝ) + α) * t ^ (-1 - α)) t := by
        intro t ht
        by_cases hcond : T * h0 d N ≤ t
        · rw [Set.indicator_of_mem (show t ∈ Set.Icc (T * h0 d N) 2 from ⟨hcond, ht.2.le⟩)]
          have ht2 : t ^ 2 < 4 := by nlinarith only [ht.1, ht.2]
          have h1mt_nn : 0 ≤ 1 - t ^ 2 / 4 := by linarith
          have h1mt_le : 1 - t ^ 2 / 4 ≤ 1 := by linarith [sq_nonneg t]
          have hcw_le : capWeight d t ≤ t ^ (d - 1) := by
            unfold capWeight
            have hexp : 0 ≤ ((d : ℝ) - 2) / 2 := by
              have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              linarith
            have h1 : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 :=
              Real.rpow_le_one h1mt_nn h1mt_le hexp
            calc t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)
                ≤ t ^ (d - 1) * 1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg ht.1.le _)
              _ = t ^ (d - 1) := mul_one _
          have hg_val : g_rad t = (h0 d N) ^ ((d : ℝ) + α) * t ^ (-(d : ℝ) - α) := by
            dsimp only [g_rad]; simp only [hcond, ↓reduceIte]
            rw [Real.div_rpow ht.1.le hh0_pos.le,
              show -(d : ℝ) - α = -((d : ℝ) + α) by ring, Real.rpow_neg hh0_pos.le, div_inv_eq_mul, mul_comm]
          rw [hg_val]
          have hpow_t : t ^ (d - 1) * t ^ (-(d : ℝ) - α) = t ^ (-1 - α) := by
            rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht.1]
            congr 1; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
          calc capWeight d t * ((h0 d N) ^ ((d : ℝ) + α) * t ^ (-(d : ℝ) - α))
              ≤ t ^ (d - 1) * ((h0 d N) ^ ((d : ℝ) + α) * t ^ (-(d : ℝ) - α)) :=
                mul_le_mul_of_nonneg_right hcw_le
                  (mul_nonneg (Real.rpow_nonneg hh0_pos.le _) (Real.rpow_nonneg ht.1.le _))
            _ = (h0 d N) ^ ((d : ℝ) + α) * (t ^ (d - 1) * t ^ (-(d : ℝ) - α)) := by ring
            _ = (h0 d N) ^ ((d : ℝ) + α) * t ^ (-1 - α) := by rw [hpow_t]
        · rw [Set.indicator_of_notMem (show t ∉ Set.Icc (T * h0 d N) 2 from fun hmem => hcond hmem.1)]
          dsimp only [g_rad]; simp only [hcond, ↓reduceIte, mul_zero]; exact le_rfl
      have hstep1 : ∫ t in Set.Ioo (0 : ℝ) 2, capWeight d t * g_rad t ≤
          ∫ t in Set.Icc (T * h0 d N) 2, (h0 d N) ^ ((d : ℝ) + α) * t ^ (-1 - α) := by
        calc ∫ t in Set.Ioo (0 : ℝ) 2, capWeight d t * g_rad t
            ≤ ∫ t in Set.Ioo (0 : ℝ) 2, (Set.Icc (T * h0 d N) 2).indicator
                (fun t => (h0 d N) ^ ((d : ℝ) + α) * t ^ (-1 - α)) t :=
              setIntegral_mono_on hg_int hdom_1d measurableSet_Ioo hpt_1d
          _ ≤ ∫ t : ℝ, (Set.Icc (T * h0 d N) 2).indicator
                (fun t => (h0 d N) ^ ((d : ℝ) + α) * t ^ (-1 - α)) t :=
              setIntegral_le_integral (IntegrableOn.integrable_indicator hint_icc measurableSet_Icc)
                (ae_of_all _ fun t => Set.indicator_nonneg (s := Set.Icc (T * h0 d N) 2) (fun u hu =>
                  mul_nonneg (Real.rpow_nonneg hh0_pos.le _)
                    (Real.rpow_nonneg (le_trans (mul_nonneg (show 0 ≤ T by linarith) hh0_pos.le) hu.1) _)) t)
          _ = ∫ t in Set.Icc (T * h0 d N) 2, (h0 d N) ^ ((d : ℝ) + α) * t ^ (-1 - α) :=
              integral_indicator measurableSet_Icc
      have hstep2 : ∫ t in Set.Icc (T * h0 d N) 2, (h0 d N) ^ ((d : ℝ) + α) * t ^ (-1 - α) ≤
          (h0 d N) ^ ((d : ℝ) + α) * ((T * h0 d N) ^ (-α) / α) := by
        rw [integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hTh2.le]
        have h0_not : (0 : ℝ) ∉ Set.uIcc (T * h0 d N) 2 := by
          rw [Set.uIcc_of_le hTh2.le]
          intro hmem; linarith [hmem.1, show 0 < T * h0 d N by positivity]
        rw [integral_rpow (Or.inr ⟨by linarith, h0_not⟩),
          show (-1 - α : ℝ) + 1 = -α by ring]
        have hval : ((2 : ℝ) ^ (-α) - (T * h0 d N) ^ (-α)) / (-α) =
            ((T * h0 d N) ^ (-α) - (2 : ℝ) ^ (-α)) / α := by
          field_simp [hα0.ne']; ring
        rw [hval]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_right
          (sub_le_self _ (Real.rpow_nonneg (by norm_num) _)) hα0.le
      exact hstep1.trans hstep2
    have hpow_alg : (h0 d N) ^ (-(d : ℝ)) * ((h0 d N) ^ ((d : ℝ) + α) * ((T * h0 d N) ^ (-α) / α)) =
        T ^ (-α) / α := by
      rw [Real.mul_rpow (by positivity) hh0_pos.le]
      have h1 : (h0 d N) ^ (-(d : ℝ)) * (h0 d N) ^ ((d : ℝ) + α) * (h0 d N) ^ (-α) = 1 := by
        rw [← Real.rpow_add hh0_pos, ← Real.rpow_add hh0_pos,
          show -(d : ℝ) + ((d : ℝ) + α) + (-α) = 0 by ring, Real.rpow_zero]
      calc (h0 d N) ^ (-(d : ℝ)) * ((h0 d N) ^ ((d : ℝ) + α) * (T ^ (-α) * (h0 d N) ^ (-α) / α))
          = ((h0 d N) ^ (-(d : ℝ)) * (h0 d N) ^ ((d : ℝ) + α) * (h0 d N) ^ (-α)) * (T ^ (-α) / α) := by ring
        _ = 1 * (T ^ (-α) / α) := by rw [h1]
        _ = T ^ (-α) / α := one_mul _
    have hC_const_ge : C_a * sphereArea d * (capArea d 2)⁻¹ * (1 / α) ≤ C_const_tail := by
      dsimp only [C_const_tail]
      have h1 : 1 / α ≤ 2 / α + 1 := by
        have : 0 < 1 / α := by positivity
        have : 2 / α = 2 * (1 / α) := by ring
        linarith
      exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hCa_pos.le hA_pos.le)
        (inv_nonneg.mpr (capArea_two_pos hd).le))
    calc (h0 d N) ^ (-(d : ℝ)) * ∫ y in tail0,
          (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * C_a ∂(surfMeasure d)
        = C_a * ((h0 d N) ^ (-(d : ℝ)) * ∫ y in tail0,
            (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) ∂(surfMeasure d)) := by
          rw [integral_mul_const]; ring
      _ = C_a * sphereArea d * (capArea d 2)⁻¹ *
            ((h0 d N) ^ (-(d : ℝ)) * ∫ t in Set.Ioo (0 : ℝ) 2, capWeight d t * g_rad t) := by
          rw [hsurf_eq]; ring
      _ ≤ C_a * sphereArea d * (capArea d 2)⁻¹ * (T ^ (-α) / α) := by
          have h2 := mul_le_mul_of_nonneg_left h1d_bound (Real.rpow_nonneg hh0_pos.le (-(d : ℝ)))
          rw [hpow_alg] at h2
          exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hCa_pos.le hA_pos.le)
            (inv_nonneg.mpr (capArea_two_pos hd).le))
      _ = (C_a * sphereArea d * (capArea d 2)⁻¹ * (1 / α)) * T ^ (-α) := by ring
      _ ≤ C_const_tail * T ^ (-α) :=
          mul_le_mul_of_nonneg_right hC_const_ge (Real.rpow_nonneg (by linarith) _)

/-- Helper: `K_max * Fpot` part of the weighted tail integral bound for large `N`. -/
private lemma F0_weighted_tail_Fpot_part {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) {x : Fin N → S d} (hmin : IsMinimizer d s N x)
    {K_max C_f_loc C_f_tail C_pb : ℝ} (hK_ge1 : 1 ≤ K_max)
    (hCf_loc : 0 < C_f_loc) (hCf_tail : 0 < C_f_tail) (hCpb : 0 < C_pb)
    (hsmall : hAnom d N x ≤ 1 / 16) (hh_le : hAnom d N x ≤ K_max ^ ((1 : ℝ) / (d : ℝ)) * h0 d N)
    (hf_loc_N : ∀ z : S d,
      IntegrableOn (Fpot s x (by omega)) {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ hAnom d N x} (surfMeasure d) ∧
      hAnom d N x ^ (-(d : ℝ)) *
        ∫ y in {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ hAnom d N x}, Fpot s x (by omega) y ∂(surfMeasure d) ≤ C_f_loc)
    (hf_tail_N : ∀ (z : S d) {T' : ℝ}, 2 ≤ T' →
      IntegrableOn (fun y : S d => (‖(y : Amb d) - (z : Amb d)‖ / hAnom d N x) ^ (-(d : ℝ) - ((d : ℝ) - s)) *
        Fpot s x (by omega) y) {y : S d | T' * hAnom d N x ≤ ‖(y : Amb d) - (z : Amb d)‖} (surfMeasure d) ∧
      hAnom d N x ^ (-(d : ℝ)) *
        ∫ y in {y : S d | T' * hAnom d N x ≤ ‖(y : Amb d) - (z : Amb d)‖},
          (‖(y : Amb d) - (z : Amb d)‖ / hAnom d N x) ^ (-(d : ℝ) - ((d : ℝ) - s)) *
            Fpot s x (by omega) y ∂(surfMeasure d) ≤ C_f_tail * T' ^ (-((d : ℝ) - s)))
    (hpb : ∀ (z : S d) (r R : ℝ) (P : Finset (S d)), 0 < r → r ≤ 2 → r ≤ R →
      (∀ p ∈ P, ‖(p : Amb d) - (z : Amb d)‖ ≤ R) →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → r ≤ ‖(p : Amb d) - (q : Amb d)‖) →
      (P.card : ℝ) ≤ C_pb * (R / r) ^ d)
    (z : S d) {T : ℝ} (hT : 2 ≤ T) :
    let α : ℝ := (d : ℝ) - s
    let C_h : ℝ := K_max ^ ((1 : ℝ) / (d : ℝ))
    (h0 d N) ^ (-(d : ℝ)) *
      ∫ y in {y : S d | T * h0 d N ≤ ‖(y : Amb d) - (z : Amb d)‖},
        (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
          (K_max * Fpot s x (by omega) y) ∂(surfMeasure d) ≤
    (K_max * C_h ^ ((d : ℝ) + α) * C_f_tail +
      K_max * C_h ^ d * C_pb * (4 * C_h) ^ d * C_f_loc * (2 * C_h) ^ α) * T ^ (-α) := by
  intro α C_h
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hCh_ge1 : 1 ≤ C_h := Real.one_le_rpow hK_ge1 (by positivity)
  have hh0_pos : 0 < h0 d N := h0_pos (by omega)
  have hA_pos : 0 < sphereArea d := sphereArea_pos d
  set h := hAnom d N x
  have hh_pos : 0 < h := hAnom_pos (by omega) x
  let tail0 : Set (S d) := {y : S d | T * h0 d N ≤ ‖(y : Amb d) - (z : Amb d)‖}
  have htail0_meas : MeasurableSet tail0 :=
    measurableSet_le measurable_const (continuous_subtype_val.sub continuous_const).norm.measurable
  have hwt_le_T : ∀ y ∈ tail0, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) ≤ T ^ (-(d : ℝ) - α) := by
    intro y hy
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    rw [le_div_iff₀ hh0_pos]; exact hy
  have hFpot_ae_nn : ∀ᵐ y ∂(surfMeasure d), 0 ≤ Fpot s x (by omega) y := by
    have hfin : ∀ j : Fin N, ∀ᵐ y ∂(surfMeasure d), y ≠ x j := fun j => by
      rw [ae_iff, show {y : S d | ¬ y ≠ x j} = {x j} by ext y; simp]
      have h1 := sigma_singleton_eq_zero hd (x j)
      rw [sigma_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr hA_pos)).ne'
    exact (ae_all_iff.mpr hfin).mono fun y hy => Fpot_nonneg (by omega) (by omega) hmin hy
  have hFpot_int : Integrable (Fpot s x (by omega)) (surfMeasure d) := by
    unfold Fpot
    exact (((integrable_finsetSum Finset.univ fun i _ =>
      integrable_riesz_surfMeasure hd hs0 hsd (x i)).sub (integrable_const _)).const_mul _).div_const _
  have hwt_Fpot_int : IntegrableOn (fun y : S d =>
      (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y)
      tail0 (surfMeasure d) := by
    have hmeas : Measurable (fun y : S d =>
        (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y) := by
      refine ((((continuous_subtype_val.sub continuous_const).norm.measurable.div_const _).pow_const _)).mul ?_
      unfold Fpot totalPot
      exact (measurable_const.mul ((Finset.measurable_sum _ fun i _ =>
        ((continuous_subtype_val.sub continuous_const).norm.measurable.pow_const (-s))).sub
        measurable_const)).div_const _
    refine (hFpot_int.norm.integrableOn.const_mul (T ^ (-(d : ℝ) - α))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem htail0_meas] with y hy
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hh0_pos.le) _)]
    exact mul_le_mul_of_nonneg_right (hwt_le_T y hy) (norm_nonneg _)
  have hwt_rescale : ∀ y : S d,
      (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) =
      (h0 d N / h) ^ ((d : ℝ) + α) * (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) := fun y => by
    rw [show (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) =
          (h / h0 d N) * (‖(y : Amb d) - (z : Amb d)‖ / h) by field_simp [hh0_pos.ne', hh_pos.ne'],
      Real.mul_rpow (by positivity) (by positivity),
      show -(d : ℝ) - α = -((d : ℝ) + α) by ring,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  have hscale_factor : (h0 d N) ^ (-(d : ℝ)) * (h0 d N / h) ^ ((d : ℝ) + α) =
      (h0 d N / h) ^ α * h ^ (-(d : ℝ)) := by
    rw [Real.div_rpow hh0_pos.le hh_pos.le, Real.div_rpow hh0_pos.le hh_pos.le,
      Real.rpow_add hh0_pos, Real.rpow_add hh_pos, Real.rpow_neg hh_pos.le]
    have h1 : (h0 d N) ^ (-(d : ℝ)) * (h0 d N) ^ (d : ℝ) = 1 := by
      rw [← Real.rpow_add hh0_pos, neg_add_cancel, Real.rpow_zero]
    field_simp [(Real.rpow_pos_of_pos hh_pos (d : ℝ)).ne', (Real.rpow_pos_of_pos hh_pos α).ne']
    exact h1
  have hrat_le1 : (h0 d N / h) ^ α ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hh_pos).mpr (h0_le_hAnom d N x)) hα0.le
  by_cases hcase : 2 * h ≤ T * h0 d N
  · set T' : ℝ := T * (h0 d N / h)
    have hT'_ge2 : 2 ≤ T' := by
      dsimp [T']; rw [show T * (h0 d N / h) = (T * h0 d N) / h by ring, le_div_iff₀ hh_pos]; exact hcase
    have hset_eq : tail0 = {y : S d | T' * h ≤ ‖(y : Amb d) - (z : Amb d)‖} := by
      ext y; simp only [tail0, Set.mem_ofPred_eq, T']
      rw [show T * (h0 d N / h) * h = T * h0 d N by field_simp [hh_pos.ne']]
    have htail_h := (hf_tail_N z hT'_ge2).2
    have hint_eq : (h0 d N) ^ (-(d : ℝ)) * ∫ y in tail0,
          (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
            (K_max * Fpot s x (by omega) y) ∂(surfMeasure d) =
        K_max * (h0 d N / h) ^ α * (h ^ (-(d : ℝ)) *
          ∫ y in {y : S d | T' * h ≤ ‖(y : Amb d) - (z : Amb d)‖},
            (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) *
              Fpot s x (by omega) y ∂(surfMeasure d)) := by
      rw [← hset_eq]
      have hrew : (fun y : S d => (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
            (K_max * Fpot s x (by omega) y)) =
          fun y : S d => (K_max * (h0 d N / h) ^ ((d : ℝ) + α)) *
            ((‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y) := by
        ext y; rw [hwt_rescale y]; ring
      rw [hrew, integral_const_mul]
      calc (h0 d N) ^ (-(d : ℝ)) * (K_max * (h0 d N / h) ^ ((d : ℝ) + α) *
              ∫ y in tail0, (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) *
                Fpot s x (by omega) y ∂(surfMeasure d))
          = K_max * ((h0 d N) ^ (-(d : ℝ)) * (h0 d N / h) ^ ((d : ℝ) + α)) *
              ∫ y in tail0, (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) *
                Fpot s x (by omega) y ∂(surfMeasure d) := by ring
        _ = _ := by rw [hscale_factor]; ring
    have hT'_pow : (h0 d N / h) ^ α * T' ^ (-α) = T ^ (-α) := by
      dsimp [T']
      rw [Real.mul_rpow (by positivity) (by positivity)]
      calc (h0 d N / h) ^ α * (T ^ (-α) * (h0 d N / h) ^ (-α))
          = ((h0 d N / h) ^ α * (h0 d N / h) ^ (-α)) * T ^ (-α) := by ring
        _ = 1 * T ^ (-α) := by rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
        _ = T ^ (-α) := one_mul _
    have hCh_ge1_pow : 1 ≤ C_h ^ ((d : ℝ) + α) := Real.one_le_rpow hCh_ge1 (by positivity)
    calc (h0 d N) ^ (-(d : ℝ)) * ∫ y in tail0,
          (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
            (K_max * Fpot s x (by omega) y) ∂(surfMeasure d)
        = K_max * (h0 d N / h) ^ α * (h ^ (-(d : ℝ)) *
            ∫ y in {y : S d | T' * h ≤ ‖(y : Amb d) - (z : Amb d)‖},
              (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) *
                Fpot s x (by omega) y ∂(surfMeasure d)) := hint_eq
      _ ≤ K_max * (h0 d N / h) ^ α * (C_f_tail * T' ^ (-α)) := by gcongr
      _ = K_max * C_f_tail * ((h0 d N / h) ^ α * T' ^ (-α)) := by ring
      _ = K_max * C_f_tail * T ^ (-α) := by rw [hT'_pow]
      _ ≤ K_max * C_h ^ ((d : ℝ) + α) * C_f_tail * T ^ (-α) := by
          have hK_le' : K_max * C_f_tail ≤ K_max * C_h ^ ((d : ℝ) + α) * C_f_tail := by
            calc K_max * C_f_tail = K_max * 1 * C_f_tail := by ring
              _ ≤ K_max * C_h ^ ((d : ℝ) + α) * C_f_tail :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hCh_ge1_pow (by positivity)) hCf_tail.le
          exact mul_le_mul_of_nonneg_right hK_le' (by positivity)
      _ ≤ (K_max * C_h ^ ((d : ℝ) + α) * C_f_tail +
            K_max * C_h ^ d * C_pb * (4 * C_h) ^ d * C_f_loc * (2 * C_h) ^ α) * T ^ (-α) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · push Not at hcase
    have hT_lt : T < 2 * C_h := by
      have : T * h0 d N < (2 * C_h) * h0 d N := lt_of_lt_of_le hcase (by linarith)
      exact lt_of_mul_lt_mul_right this hh0_pos.le
    have hone_le_T : 1 ≤ (2 * C_h) ^ α * T ^ (-α) := by
      have hT_pos : 0 < T := by linarith
      have h1 : T ^ α ≤ (2 * C_h) ^ α := Real.rpow_le_rpow hT_pos.le hT_lt.le hα0.le
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hT_pos.le (-α))
      rw [← Real.rpow_add hT_pos, add_neg_cancel, Real.rpow_zero] at h2
      exact h2
    let tail_in : Set (S d) := {y : S d | T * h0 d N ≤ ‖(y : Amb d) - (z : Amb d)‖ ∧
      ‖(y : Amb d) - (z : Amb d)‖ < 2 * h}
    let tail_out : Set (S d) := {y : S d | 2 * h ≤ ‖(y : Amb d) - (z : Amb d)‖}
    have hsplit : tail0 = tail_in ∪ tail_out := by
      ext y; simp only [tail0, tail_in, tail_out, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro h1; by_cases h2 : ‖(y : Amb d) - (z : Amb d)‖ < 2 * h
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (not_lt.mp h2)
      · rintro (⟨h1, _⟩ | h2); exact h1; exact hcase.le.trans h2
    have hdisj : Disjoint tail_in tail_out := Set.disjoint_left.mpr fun y hy1 hy2 =>
      not_lt.mpr hy2 hy1.2
    have hout_m : MeasurableSet tail_out :=
      measurableSet_le measurable_const (continuous_subtype_val.sub continuous_const).norm.measurable
    have hin_sub : tail_in ⊆ tail0 := fun y hy => hy.1
    have hout_sub : tail_out ⊆ tail0 := fun y hy => hcase.le.trans hy
    have hsplit_int : ∫ y in tail0, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
          (K_max * Fpot s x (by omega) y) ∂(surfMeasure d) =
        (∫ y in tail_in, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
          (K_max * Fpot s x (by omega) y) ∂(surfMeasure d)) +
        (∫ y in tail_out, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
          (K_max * Fpot s x (by omega) y) ∂(surfMeasure d)) := by
      have hKint : IntegrableOn (fun y : S d =>
          (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
            (K_max * Fpot s x (by omega) y)) tail0 (surfMeasure d) := by
        have hrew : (fun y : S d => (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
            (K_max * Fpot s x (by omega) y)) =
            fun y : S d => K_max * ((‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
              Fpot s x (by omega) y) := by ext y; ring
        rw [hrew]; exact hwt_Fpot_int.const_mul K_max
      rw [hsplit, setIntegral_union hdisj hout_m (hKint.mono_set hin_sub) (hKint.mono_set hout_sub)]
    have hout_bound : (h0 d N) ^ (-(d : ℝ)) * ∫ y in tail_out,
          (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
            (K_max * Fpot s x (by omega) y) ∂(surfMeasure d) ≤
        K_max * C_h ^ ((d : ℝ) + α) * C_f_tail * T ^ (-α) := by
      have htail2 := (hf_tail_N z (le_refl 2)).2
      have hrew : (fun y : S d => (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
            (K_max * Fpot s x (by omega) y)) =
          fun y : S d => (K_max * (h0 d N / h) ^ ((d : ℝ) + α)) *
            ((‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y) := by
        ext y; rw [hwt_rescale y]; ring
      rw [hrew, integral_const_mul]
      have h2a_le : (2 : ℝ) ^ (-α) * (2 * C_h) ^ α = C_h ^ α := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        calc (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ α * C_h ^ α)
            = ((2 : ℝ) ^ (-α) * (2 : ℝ) ^ α) * C_h ^ α := by ring
          _ = C_h ^ α := by rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_mul]
      have hCh_mon : C_h ^ α ≤ C_h ^ ((d : ℝ) + α) :=
        Real.rpow_le_rpow_of_exponent_le hCh_ge1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
      have hout_nn : 0 ≤ h ^ (-(d : ℝ)) * ∫ y in tail_out,
          (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) *
            Fpot s x (by omega) y ∂(surfMeasure d) :=
        mul_nonneg (Real.rpow_nonneg hh_pos.le _)
          (integral_nonneg_of_ae (ae_restrict_of_ae
            (hFpot_ae_nn.mono fun y hy => mul_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hh_pos.le) _) hy)))
      calc (h0 d N) ^ (-(d : ℝ)) * (K_max * (h0 d N / h) ^ ((d : ℝ) + α) *
              ∫ y in tail_out, (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) *
                Fpot s x (by omega) y ∂(surfMeasure d))
          = K_max * (h0 d N / h) ^ α * (h ^ (-(d : ℝ)) *
              ∫ y in tail_out, (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) *
                Fpot s x (by omega) y ∂(surfMeasure d)) := by
            calc _ = K_max * ((h0 d N) ^ (-(d : ℝ)) * (h0 d N / h) ^ ((d : ℝ) + α)) *
                  ∫ y in tail_out, (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) *
                    Fpot s x (by omega) y ∂(surfMeasure d) := by ring
              _ = _ := by rw [hscale_factor]; ring
        _ ≤ K_max * 1 * (C_f_tail * (2 : ℝ) ^ (-α)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrat_le1 (by positivity)) htail2 hout_nn (by positivity)
        _ = K_max * C_f_tail * (2 : ℝ) ^ (-α) * 1 := by ring
        _ ≤ K_max * C_f_tail * (2 : ℝ) ^ (-α) * ((2 * C_h) ^ α * T ^ (-α)) :=
            mul_le_mul_of_nonneg_left hone_le_T (by positivity)
        _ = K_max * C_f_tail * ((2 : ℝ) ^ (-α) * (2 * C_h) ^ α) * T ^ (-α) := by ring
        _ = K_max * C_h ^ α * C_f_tail * T ^ (-α) := by rw [h2a_le]; ring
        _ ≤ K_max * C_h ^ ((d : ℝ) + α) * C_f_tail * T ^ (-α) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCh_mon (by positivity)) hCf_tail.le)
              (Real.rpow_nonneg (by linarith) _)
    have hin_bound : (h0 d N) ^ (-(d : ℝ)) * ∫ y in tail_in,
          (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
            (K_max * Fpot s x (by omega) y) ∂(surfMeasure d) ≤
        K_max * C_h ^ d * C_pb * (4 * C_h) ^ d * C_f_loc * (2 * C_h) ^ α * T ^ (-α) := by
      let ball2h : Set (S d) := {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ 2 * h}
      obtain ⟨Q, hQ_sub, hQ_sep, hQ_cov⟩ := exists_maximal_net hd ball2h hh_pos (by linarith)
      have hQ_card : (Q.card : ℝ) ≤ C_pb * (2 : ℝ) ^ d := by
        have h1 := hpb z h (2 * h) Q hh_pos (by linarith) (by linarith) hQ_sub hQ_sep
        rwa [mul_div_cancel_right₀ _ hh_pos.ne'] at h1
      have hcov_2h : ball2h ⊆ ⋃ p ∈ Q, {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h} := by
        intro y hy
        obtain ⟨p, hp, hd'⟩ := hQ_cov y hy
        exact Set.mem_biUnion hp (by simpa [Subtype.dist_eq, dist_eq_norm] using hd'.le)
      have hball2h_int : h ^ (-(d : ℝ)) * ∫ y in ball2h, Fpot s x (by omega) y ∂(surfMeasure d) ≤
          C_pb * (2 : ℝ) ^ d * C_f_loc := by
        have h1 : ∫ y in ball2h, Fpot s x (by omega) y ∂(surfMeasure d) ≤
            ∑ p ∈ Q, ∫ y in {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h},
              Fpot s x (by omega) y ∂(surfMeasure d) := by
          have hs1 := setIntegral_mono_set hFpot_int.integrableOn (ae_restrict_of_ae hFpot_ae_nn)
            (Filter.Eventually.of_forall hcov_2h)
          refine hs1.trans ?_
          clear hs1 hcov_2h hQ_sub hQ_sep hQ_cov hQ_card
          induction Q using Finset.induction_on with
          | empty => simp
          | insert a R ha ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
            let Sa : Set (S d) := {y : S d | ‖(y : Amb d) - (a : Amb d)‖ ≤ h}
            let SR : Set (S d) := ⋃ p ∈ R, {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h}
            have hSa_m : MeasurableSet Sa :=
              measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
            have hSR_m : MeasurableSet SR := Finset.measurableSet_biUnion R fun p _ =>
              measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
            have huni : Sa ∪ SR = Sa ∪ (SR \ Sa) := by ext y; simp
            rw [huni, setIntegral_union disjoint_sdiff_self_right (hSR_m.diff hSa_m)
                hFpot_int.integrableOn hFpot_int.integrableOn]
            have hle := setIntegral_mono_set (s := SR \ Sa) (t := SR)
              hFpot_int.integrableOn (ae_restrict_of_ae hFpot_ae_nn) (Filter.Eventually.of_forall Set.sdiff_subset)
            exact add_le_add le_rfl (hle.trans ih)
        calc h ^ (-(d : ℝ)) * ∫ y in ball2h, Fpot s x (by omega) y ∂(surfMeasure d)
            ≤ h ^ (-(d : ℝ)) * ∑ p ∈ Q, ∫ y in {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h},
                Fpot s x (by omega) y ∂(surfMeasure d) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hh_pos.le _)
          _ = ∑ p ∈ Q, h ^ (-(d : ℝ)) * ∫ y in {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h},
                Fpot s x (by omega) y ∂(surfMeasure d) := Finset.mul_sum _ _ _
          _ ≤ ∑ _p ∈ Q, C_f_loc := Finset.sum_le_sum fun p _ => (hf_loc_N p).2
          _ = (Q.card : ℝ) * C_f_loc := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ C_pb * (2 : ℝ) ^ d * C_f_loc := by gcongr
      have hin_m : MeasurableSet tail_in :=
        (measurableSet_le measurable_const (continuous_subtype_val.sub continuous_const).norm.measurable).inter
          (measurableSet_lt (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const)
      have hwt_le1_in : ∀ y ∈ tail_in, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) ≤ 1 := fun y hy =>
        (hwt_le_T y hy.1).trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
      have hKint_in : IntegrableOn (fun y : S d =>
          (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
            (K_max * Fpot s x (by omega) y)) tail_in (surfMeasure d) := by
        have hrew : (fun y : S d => (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
            (K_max * Fpot s x (by omega) y)) =
            fun y : S d => K_max * ((‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
              Fpot s x (by omega) y) := by ext y; ring
        rw [hrew]; exact (hwt_Fpot_int.mono_set hin_sub).const_mul K_max
      have hint_in_le : ∫ y in tail_in, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
            (K_max * Fpot s x (by omega) y) ∂(surfMeasure d) ≤
          K_max * ∫ y in ball2h, Fpot s x (by omega) y ∂(surfMeasure d) := by
        have hstep1 : ∫ y in tail_in, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
              (K_max * Fpot s x (by omega) y) ∂(surfMeasure d) ≤
            ∫ y in tail_in, K_max * Fpot s x (by omega) y ∂(surfMeasure d) := by
          refine setIntegral_mono_ae_restrict hKint_in (hFpot_int.integrableOn.const_mul K_max) ?_
          filter_upwards [ae_restrict_mem hin_m, ae_restrict_of_ae hFpot_ae_nn] with y hy hyF
          exact mul_le_of_le_one_left (mul_nonneg (by positivity) hyF) (hwt_le1_in y hy)
        have hstep2 : ∫ y in tail_in, K_max * Fpot s x (by omega) y ∂(surfMeasure d) ≤
            ∫ y in ball2h, K_max * Fpot s x (by omega) y ∂(surfMeasure d) :=
          setIntegral_mono_set (hFpot_int.integrableOn.const_mul K_max)
            (ae_restrict_of_ae (hFpot_ae_nn.mono fun y hy => mul_nonneg (by positivity) hy))
            (Filter.Eventually.of_forall fun y hy => hy.2.le)
        exact (hstep1.trans hstep2).trans_eq (integral_const_mul K_max _)
      have hratio_d : (h0 d N) ^ (-(d : ℝ)) * h ^ d ≤ C_h ^ d := by
        rw [Real.rpow_neg hh0_pos.le, Real.rpow_natCast]
        have hpow : h ^ d ≤ (C_h * h0 d N) ^ d := pow_le_pow_left₀ hh_pos.le hh_le d
        rw [mul_pow] at hpow
        calc ((h0 d N) ^ d)⁻¹ * h ^ d ≤ ((h0 d N) ^ d)⁻¹ * (C_h ^ d * (h0 d N) ^ d) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = C_h ^ d := by field_simp [(pow_pos hh0_pos d).ne']
      have h2le4 : (2 : ℝ) ^ d ≤ (4 * C_h) ^ d :=
        pow_le_pow_left₀ (by norm_num) (by linarith) d
      have hball2h_nn : 0 ≤ h ^ (-(d : ℝ)) * ∫ y in ball2h, Fpot s x (by omega) y ∂(surfMeasure d) :=
        mul_nonneg (Real.rpow_nonneg hh_pos.le _)
          (integral_nonneg_of_ae (ae_restrict_of_ae hFpot_ae_nn))
      calc (h0 d N) ^ (-(d : ℝ)) * ∫ y in tail_in,
            (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
              (K_max * Fpot s x (by omega) y) ∂(surfMeasure d)
          ≤ (h0 d N) ^ (-(d : ℝ)) * (K_max * ∫ y in ball2h, Fpot s x (by omega) y ∂(surfMeasure d)) :=
            mul_le_mul_of_nonneg_left hint_in_le (Real.rpow_nonneg hh0_pos.le _)
        _ = K_max * ((h0 d N) ^ (-(d : ℝ)) * h ^ d) *
              (h ^ (-(d : ℝ)) * ∫ y in ball2h, Fpot s x (by omega) y ∂(surfMeasure d)) := by
            have h1 : h ^ d * h ^ (-(d : ℝ)) = 1 := by
              rw [← Real.rpow_natCast h d, ← Real.rpow_add hh_pos, add_neg_cancel, Real.rpow_zero]
            calc (h0 d N) ^ (-(d : ℝ)) * (K_max * ∫ y in ball2h, Fpot s x (by omega) y ∂(surfMeasure d))
                = K_max * ((h0 d N) ^ (-(d : ℝ)) * (h ^ d * h ^ (-(d : ℝ))) *
                    ∫ y in ball2h, Fpot s x (by omega) y ∂(surfMeasure d)) := by rw [h1]; ring
              _ = _ := by ring
        _ ≤ K_max * C_h ^ d * (C_pb * (2 : ℝ) ^ d * C_f_loc) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hratio_d (by positivity)) hball2h_int hball2h_nn (by positivity)
        _ ≤ K_max * C_h ^ d * (C_pb * (4 * C_h) ^ d * C_f_loc) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2le4 hCpb.le) hCf_loc.le) (by positivity)
        _ = K_max * C_h ^ d * C_pb * (4 * C_h) ^ d * C_f_loc * 1 := by ring
        _ ≤ K_max * C_h ^ d * C_pb * (4 * C_h) ^ d * C_f_loc * ((2 * C_h) ^ α * T ^ (-α)) :=
            mul_le_mul_of_nonneg_left hone_le_T (by positivity)
        _ = K_max * C_h ^ d * C_pb * (4 * C_h) ^ d * C_f_loc * (2 * C_h) ^ α * T ^ (-α) := by ring
    rw [hsplit_int, mul_add]
    linarith

/-- Uniform bound on `(h0 d N)^s * |anchorPot - N * I|` and local/tail `L^1` bounds on `|F0|` (§5, §12). -/
theorem F0_anchor_local_and_tail_bounds {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) :
    ∃ (C_a C_loc C_tail : ℝ), 0 < C_a ∧ 0 < C_loc ∧ 0 < C_tail ∧
      ∀ (N : ℕ) (hN : 2 ≤ N) (x : Fin N → S d), IsMinimizer d s N x →
        |(h0 d N) ^ s * (anchorPot s x (by omega) - (N : ℝ) * uniformPotential d s)| ≤ C_a ∧
        (∀ z : S d,
          (h0 d N) ^ (-(d : ℝ)) *
            ∫ y in {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ h0 d N},
              |F0 s x y| ∂(surfMeasure d) ≤ C_loc) ∧
        (∀ (z : S d) {T : ℝ}, 2 ≤ T →
          IntegrableOn (fun y : S d =>
            (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - ((d : ℝ) - s)) * |F0 s x y|)
            {y : S d | T * h0 d N ≤ ‖(y : Amb d) - (z : Amb d)‖} (surfMeasure d) ∧
          (h0 d N) ^ (-(d : ℝ)) *
            ∫ y in {y : S d | T * h0 d N ≤ ‖(y : Amb d) - (z : Amb d)‖},
              (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - ((d : ℝ) - s)) *
                |F0 s x y| ∂(surfMeasure d) ≤ C_tail * T ^ (-((d : ℝ) - s))) := by
  let α : ℝ := (d : ℝ) - s
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hα0 : 0 < α := by dsimp [α]; linarith
  obtain ⟨K_max, hK_ge1, hK_bdd⟩ := KAnom_bdd hd hs_gt hsd
  let C_h : ℝ := K_max ^ ((1 : ℝ) / (d : ℝ))
  have hCh_ge1 : 1 ≤ C_h := Real.one_le_rpow hK_ge1 (by positivity)
  obtain ⟨N₀, hN₀⟩ := hAnom_tendsto_zero hd hs0 hsd (ε := 1 / 16) (by norm_num)
  obtain ⟨C_f_loc, hCf_loc, hf_loc⟩ := Fpot_unit_ball_integral_le hd hs_gt hsd
  obtain ⟨C_f_tail, hCf_tail, hf_tail⟩ := Fpot_weighted_tail_le hd hs_gt hsd
  obtain ⟨C_pb, hCpb, hpb⟩ := packing_card_le_ball hd
  obtain ⟨_, c₂, _, hc₂, hcap⟩ := capArea_bounds hd
  have hA_pos : 0 < sphereArea d := sphereArea_pos d
  have hI_pos : 0 < uniformPotential d s := uniformPotential_pos hd hsd
  -- Step 1: Uniform bound C_a on |(h0 d N)^s * (anchorPot - N * I)|
  let C_a_big : ℝ := K_max * (C_pb * (2 : ℝ) ^ d * C_f_loc) / sphereArea d + 1
  let C_a_small : ℝ := 2 * (max N₀ 2 : ℝ) * uniformPotential d s + 1
  let C_a : ℝ := max C_a_big C_a_small
  have hCa_pos : 0 < C_a := by positivity
  have hanchor : ∀ (N : ℕ) (hN : 2 ≤ N) (x : Fin N → S d), IsMinimizer d s N x →
      |(h0 d N) ^ s * (anchorPot s x (by omega) - (N : ℝ) * uniformPotential d s)| ≤ C_a := by
    intro N hN x hmin
    have hh0_pos : 0 < h0 d N := h0_pos (by omega)
    have hh0_le1 : h0 d N ≤ 1 := h0_le_one (by omega)
    by_cases hN_big : N₀ ≤ N
    · have hsmall : hAnom d N x ≤ 1 / 16 := hN₀ N hN_big x hmin
      obtain ⟨hK_le, _⟩ := hK_bdd N hN x hmin
      set h := hAnom d N x
      have hh_pos : 0 < h := hAnom_pos (by omega) x
      have hK_pos : 0 < KAnom d N x := KAnom_pos (by omega) (by omega) x
      -- Cover S d by a maximal h-net P of size ≤ C_pb * (2 / h)^d
      obtain ⟨P, _, hP_sep, hP_cov⟩ := exists_maximal_net hd (Set.univ : Set (S d)) hh_pos (by linarith)
      have hP_card : (P.card : ℝ) ≤ C_pb * (2 / h) ^ d :=
        hpb (northPole d) h 2 P hh_pos (by linarith) (by linarith)
          (fun p _ => norm_sub_le_two_on_sphere p (northPole d)) hP_sep
      have hFpot_ae_nn : ∀ᵐ y ∂(surfMeasure d), 0 ≤ Fpot s x (by omega) y := by
        have hfin : ∀ j : Fin N, ∀ᵐ y ∂(surfMeasure d), y ≠ x j := fun j => by
          rw [ae_iff, show {y : S d | ¬ y ≠ x j} = {x j} by ext y; simp]
          have h1 := sigma_singleton_eq_zero hd (x j)
          rw [sigma_apply] at h1
          exact (mul_eq_zero.mp h1).resolve_left
            (ENNReal.ofReal_pos.mpr (inv_pos.mpr hA_pos)).ne'
        exact (ae_all_iff.mpr hfin).mono fun y hy => Fpot_nonneg (by omega) (by omega) hmin hy
      have hFpot_int : Integrable (Fpot s x (by omega)) (surfMeasure d) := by
        unfold Fpot
        exact (((integrable_finsetSum Finset.univ fun i _ =>
          integrable_riesz_surfMeasure hd hs0 hsd (x i)).sub (integrable_const _)).const_mul _).div_const _
      have hcov_univ : (Set.univ : Set (S d)) ⊆ ⋃ p ∈ P, {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h} := by
        intro y _
        obtain ⟨p, hp, hd'⟩ := hP_cov y (Set.mem_univ y)
        exact Set.mem_biUnion hp (by simpa [Subtype.dist_eq, dist_eq_norm] using hd'.le)
      have hsum_P : ∫ y : S d, Fpot s x (by omega) y ∂(surfMeasure d) ≤
          ∑ p ∈ P, ∫ y in {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h},
            Fpot s x (by omega) y ∂(surfMeasure d) := by
        rw [← setIntegral_univ]
        have h1 : ∫ y in (Set.univ : Set (S d)), Fpot s x (by omega) y ∂(surfMeasure d) ≤
            ∫ y in ⋃ p ∈ P, {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h},
              Fpot s x (by omega) y ∂(surfMeasure d) :=
          setIntegral_mono_set hFpot_int.integrableOn (ae_restrict_of_ae hFpot_ae_nn)
            (Filter.Eventually.of_forall hcov_univ)
        refine h1.trans ?_
        clear h1 hcov_univ hP_sep hP_cov hP_card
        induction P using Finset.induction_on with
        | empty => simp
        | insert a Q ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          let Sa : Set (S d) := {y : S d | ‖(y : Amb d) - (a : Amb d)‖ ≤ h}
          let SQ : Set (S d) := ⋃ p ∈ Q, {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h}
          have hSa_m : MeasurableSet Sa :=
            measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
          have hSQ_m : MeasurableSet SQ := Finset.measurableSet_biUnion Q fun p _ =>
            measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
          have huni : Sa ∪ SQ = Sa ∪ (SQ \ Sa) := by ext y; simp
          rw [huni, setIntegral_union disjoint_sdiff_self_right (hSQ_m.diff hSa_m)
              hFpot_int.integrableOn hFpot_int.integrableOn]
          have hle := setIntegral_mono_set (s := SQ \ Sa) (t := SQ)
            hFpot_int.integrableOn (ae_restrict_of_ae hFpot_ae_nn) (Filter.Eventually.of_forall Set.sdiff_subset)
          exact add_le_add le_rfl (hle.trans (ih (fun _ _ => Set.mem_univ _)))
      have hint_Fpot_le : ∫ y : S d, Fpot s x (by omega) y ∂(surfMeasure d) ≤
          C_pb * (2 : ℝ) ^ d * C_f_loc := by
        have h1 : ∑ p ∈ P, ∫ y in {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h},
              Fpot s x (by omega) y ∂(surfMeasure d) ≤ (P.card : ℝ) * (h ^ d * C_f_loc) := by
          calc _ ≤ ∑ _p ∈ P, (h ^ d * C_f_loc) := Finset.sum_le_sum fun p _ => by
                have hloc_p := (hf_loc N hN x hmin hsmall p).2
                have hmul := mul_le_mul_of_nonneg_left hloc_p (pow_nonneg hh_pos.le d)
                rw [← mul_assoc, ← Real.rpow_natCast h d, ← Real.rpow_add hh_pos, add_neg_cancel,
                  Real.rpow_zero, one_mul, Real.rpow_natCast] at hmul
                exact hmul
            _ = (P.card : ℝ) * (h ^ d * C_f_loc) := by rw [Finset.sum_const, nsmul_eq_mul]
        calc ∫ y : S d, Fpot s x (by omega) y ∂(surfMeasure d)
            ≤ (P.card : ℝ) * (h ^ d * C_f_loc) := hsum_P.trans h1
          _ ≤ (C_pb * (2 / h) ^ d) * (h ^ d * C_f_loc) := by gcongr
          _ = C_pb * (2 : ℝ) ^ d * C_f_loc := by rw [div_pow]; field_simp [(pow_pos hh_pos d).ne']
      -- Evaluate ∫ Fpot ∂surfMeasure = sphereArea * h^s * (N * I - anchorPot) / K
      have hint_Fpot_eval : ∫ y : S d, Fpot s x (by omega) y ∂(surfMeasure d) =
          sphereArea d * (h ^ s * ((N : ℝ) * uniformPotential d s - anchorPot s x (by omega)) / KAnom d N x) := by
        have hmean := (F0_integrable_and_mean_zero hd hs0 hsd x).2
        have hrew : ∀ y : S d, Fpot s x (by omega) y =
            (h ^ s / ((h0 d N) ^ s * KAnom d N x)) * F0 s x y +
            h ^ s * ((N : ℝ) * uniformPotential d s - anchorPot s x (by omega)) / KAnom d N x := fun y => by
          unfold Fpot F0
          have hh0s_ne : (h0 d N) ^ s ≠ 0 := (Real.rpow_pos_of_pos hh0_pos s).ne'
          field_simp [hh0s_ne, hK_pos.ne']; ring
        rw [integral_congr_ae (ae_of_all _ hrew),
          integral_add ((F0_integrable_and_mean_zero hd hs0 hsd x).1.const_mul _) (integrable_const _),
          integral_const_mul, hmean, mul_zero, zero_add, integral_const, smul_eq_mul]; rfl
      have hdiff_nn : 0 ≤ h ^ s * ((N : ℝ) * uniformPotential d s - anchorPot s x (by omega)) / KAnom d N x := by
        have h0 : 0 ≤ ∫ y : S d, Fpot s x (by omega) y ∂(surfMeasure d) := integral_nonneg_of_ae hFpot_ae_nn
        rw [hint_Fpot_eval] at h0
        exact nonneg_of_mul_nonneg_right h0 hA_pos
      have hdiff_le : h ^ s * ((N : ℝ) * uniformPotential d s - anchorPot s x (by omega)) / KAnom d N x ≤
          C_pb * (2 : ℝ) ^ d * C_f_loc / sphereArea d := by
        rw [le_div_iff₀ hA_pos, mul_comm]; linarith
      have hh0_le_hs : (h0 d N) ^ s ≤ h ^ s := Real.rpow_le_rpow hh0_pos.le (h0_le_hAnom d N x) hs0.le
      have hNI_ge : 0 ≤ (N : ℝ) * uniformPotential d s - anchorPot s x (by omega) := by
        have h1 : 0 ≤ (h ^ s / KAnom d N x) * ((N : ℝ) * uniformPotential d s - anchorPot s x (by omega)) := by
          linarith [show h ^ s * ((N : ℝ) * uniformPotential d s - anchorPot s x (by omega)) / KAnom d N x =
            (h ^ s / KAnom d N x) * ((N : ℝ) * uniformPotential d s - anchorPot s x (by omega)) by ring]
        exact nonneg_of_mul_nonneg_right h1 (div_pos (Real.rpow_pos_of_pos hh_pos s) hK_pos)
      rw [show (h0 d N) ^ s * (anchorPot s x (by omega) - (N : ℝ) * uniformPotential d s) =
          -((h0 d N) ^ s * ((N : ℝ) * uniformPotential d s - anchorPot s x (by omega))) by ring,
        abs_neg, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hh0_pos.le s) hNI_ge)]
      calc (h0 d N) ^ s * ((N : ℝ) * uniformPotential d s - anchorPot s x (by omega))
          ≤ h ^ s * ((N : ℝ) * uniformPotential d s - anchorPot s x (by omega)) :=
            mul_le_mul_of_nonneg_right hh0_le_hs hNI_ge
        _ = KAnom d N x * (h ^ s * ((N : ℝ) * uniformPotential d s - anchorPot s x (by omega)) / KAnom d N x) := by
            field_simp [hK_pos.ne']
        _ ≤ K_max * (C_pb * (2 : ℝ) ^ d * C_f_loc / sphereArea d) :=
            mul_le_mul hK_le hdiff_le hdiff_nn (by positivity)
        _ ≤ C_a_big := by dsimp [C_a_big]; ring_nf; linarith
        _ ≤ C_a := le_max_left _ _
    · push Not at hN_big
      have hN_le : (N : ℝ) ≤ (max N₀ 2 : ℝ) := by
        have : N ≤ max N₀ 2 := le_trans hN_big.le (le_max_left _ _)
        exact_mod_cast this
      have ha_nn : 0 ≤ anchorPot s x (by omega) := by
        obtain ⟨i, hi⟩ := exists_eq_anchorPot s x (by omega)
        rw [← hi]; unfold exclPot; exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
      have ha_le : anchorPot s x (by omega) ≤ 2 * (N : ℝ) * uniformPotential d s := by
        have h1 := anchorPot_le_mul_uniformPotential hd hs0 hsd (by omega) hmin
        have h2 : (N : ℝ) * uniformPotential d s ≥ 0 := by positivity
        linarith
      have hdiff_abs : |anchorPot s x (by omega) - (N : ℝ) * uniformPotential d s| ≤
          2 * (max N₀ 2 : ℝ) * uniformPotential d s := by
        rw [abs_le]
        constructor <;> nlinarith
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh0_pos s)]
      have hh0s_le1 : (h0 d N) ^ s ≤ 1 := Real.rpow_le_one hh0_pos.le hh0_le1 hs0.le
      calc (h0 d N) ^ s * |anchorPot s x (by omega) - (N : ℝ) * uniformPotential d s|
          ≤ 1 * (2 * (max N₀ 2 : ℝ) * uniformPotential d s) :=
            mul_le_mul hh0s_le1 hdiff_abs (abs_nonneg _) zero_le_one
        _ ≤ C_a_small := by dsimp [C_a_small]; linarith
        _ ≤ C_a := le_max_right _ _
  -- Step 2: Uniform constants C_loc and C_tail
  let C_loc_big : ℝ := K_max * C_h ^ d * C_f_loc + C_a * sphereArea d * c₂ + 1
  let C_loc_small : ℝ := (max N₀ 2 : ℝ) ^ 2 * (2 * sphereArea d * uniformPotential d s) + 1
  let C_loc : ℝ := max C_loc_big C_loc_small
  let C_const_tail : ℝ := C_a * sphereArea d * (capArea d 2)⁻¹ * (2 / α + 1)
  let C_tail_big : ℝ := K_max * C_h ^ ((d : ℝ) + α) * C_f_tail +
    K_max * C_h ^ d * C_pb * (4 * C_h) ^ d * C_f_loc * (2 * C_h) ^ α +
    C_const_tail + 1
  let C_tail_small : ℝ := (max N₀ 2 : ℝ) ^ 2 * (2 * sphereArea d * uniformPotential d s) *
    (2 * (max N₀ 2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ α + 1
  let C_tail : ℝ := max C_tail_big C_tail_small
  refine ⟨C_a, C_loc, C_tail, hCa_pos, by positivity, by positivity, fun N hN x hmin => ?_⟩
  have hanch := hanchor N hN x hmin
  have hh0_pos : 0 < h0 d N := h0_pos (by omega)
  have hh0_le1 : h0 d N ≤ 1 := h0_le_one (by omega)
  have hF0_int := (F0_integrable_and_mean_zero hd hs0 hsd x).1
  -- Global L^1 bound on F0 (used for small N < N₀): ∫ |F0| ≤ 2 * N * sphereArea * I
  have hF0_L1_crude : ∫ y : S d, |F0 s x y| ∂(surfMeasure d) ≤
      2 * (N : ℝ) * sphereArea d * uniformPotential d s := by
    have hpt : ∀ y : S d, |F0 s x y| ≤ totalPot s x y + (N : ℝ) * uniformPotential d s := fun y => by
      unfold F0
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh0_pos s)]
      have hh0s : (h0 d N) ^ s ≤ 1 := Real.rpow_le_one hh0_pos.le hh0_le1 hs0.le
      have htri : |totalPot s x y - (N : ℝ) * uniformPotential d s| ≤
          totalPot s x y + (N : ℝ) * uniformPotential d s := by
        have htot_nn : 0 ≤ totalPot s x y :=
          Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
        rw [abs_le]; constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hI_pos.le]
      calc (h0 d N) ^ s * |totalPot s x y - (N : ℝ) * uniformPotential d s|
          ≤ 1 * (totalPot s x y + (N : ℝ) * uniformPotential d s) :=
            mul_le_mul hh0s htri (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hint_rhs : Integrable (fun y : S d => totalPot s x y + (N : ℝ) * uniformPotential d s)
        (surfMeasure d) :=
      (integrable_finsetSum Finset.univ fun i _ =>
        integrable_riesz_surfMeasure hd hs0 hsd (x i)).add (integrable_const _)
    calc ∫ y : S d, |F0 s x y| ∂(surfMeasure d)
        ≤ ∫ y : S d, (totalPot s x y + (N : ℝ) * uniformPotential d s) ∂(surfMeasure d) :=
          integral_mono hF0_int.abs hint_rhs hpt
      _ = (∫ y : S d, totalPot s x y ∂(surfMeasure d)) +
            sphereArea d * ((N : ℝ) * uniformPotential d s) := by
          have hint_tot : Integrable (totalPot s x) (surfMeasure d) :=
            integrable_finsetSum Finset.univ fun i _ => integrable_riesz_surfMeasure hd hs0 hsd (x i)
          rw [integral_add hint_tot (integrable_const _), integral_const, smul_eq_mul]; rfl
      _ = 2 * (N : ℝ) * sphereArea d * uniformPotential d s := by
          unfold totalPot
          rw [integral_finsetSum Finset.univ fun i _ => integrable_riesz_surfMeasure hd hs0 hsd (x i)]
          have hterm : ∀ i : Fin N,
              ∫ y : S d, ‖(y : Amb d) - (x i : Amb d)‖ ^ (-s) ∂(surfMeasure d) =
                sphereArea d * uniformPotential d s := fun i => by
            have h1 := (integral_riesz_sigma hd hsd (x i)).2
            rw [integral_sigma, smul_eq_mul] at h1
            have := congr_arg (sphereArea d * ·) h1
            simp only [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul] at this
            exact this
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- Pointwise a.e. domination |F0 y| ≤ K_max * Fpot y + C_a
  have hF0_dom_Fpot : ∀ᵐ y ∂(surfMeasure d), |F0 s x y| ≤ K_max * Fpot s x (by omega) y + C_a := by
    obtain ⟨hK_le, _⟩ := hK_bdd N hN x hmin
    have hFpot_ae_nn : ∀ᵐ y ∂(surfMeasure d), 0 ≤ Fpot s x (by omega) y := by
      have hfin : ∀ j : Fin N, ∀ᵐ y ∂(surfMeasure d), y ≠ x j := fun j => by
        rw [ae_iff, show {y : S d | ¬ y ≠ x j} = {x j} by ext y; simp]
        have h1 := sigma_singleton_eq_zero hd (x j)
        rw [sigma_apply] at h1
        exact (mul_eq_zero.mp h1).resolve_left
          (ENNReal.ofReal_pos.mpr (inv_pos.mpr hA_pos)).ne'
      exact (ae_all_iff.mpr hfin).mono fun y hy => Fpot_nonneg (by omega) (by omega) hmin hy
    filter_upwards [hFpot_ae_nn] with y hy_nn
    set h := hAnom d N x
    have hh_pos : 0 < h := hAnom_pos (by omega) x
    have hK_pos : 0 < KAnom d N x := KAnom_pos (by omega) (by omega) x
    have hrew : F0 s x y = ((h0 d N / h) ^ s * KAnom d N x) * Fpot s x (by omega) y +
        (h0 d N) ^ s * (anchorPot s x (by omega) - (N : ℝ) * uniformPotential d s) := by
      unfold F0 Fpot
      rw [Real.div_rpow hh0_pos.le hh_pos.le]
      field_simp [(Real.rpow_pos_of_pos hh_pos s).ne', hK_pos.ne']; ring
    have hrat_le1 : (h0 d N / h) ^ s ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hh_pos).mpr (h0_le_hAnom d N x)) hs0.le
    rw [hrew]
    calc |((h0 d N / h) ^ s * KAnom d N x) * Fpot s x (by omega) y +
            (h0 d N) ^ s * (anchorPot s x (by omega) - (N : ℝ) * uniformPotential d s)|
        ≤ |((h0 d N / h) ^ s * KAnom d N x) * Fpot s x (by omega) y| +
            |(h0 d N) ^ s * (anchorPot s x (by omega) - (N : ℝ) * uniformPotential d s)| := abs_add_le _ _
      _ = ((h0 d N / h) ^ s * KAnom d N x) * Fpot s x (by omega) y +
            |(h0 d N) ^ s * (anchorPot s x (by omega) - (N : ℝ) * uniformPotential d s)| := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hK_pos.le) hy_nn)]
      _ ≤ (1 * K_max) * Fpot s x (by omega) y + C_a := by gcongr
      _ = K_max * Fpot s x (by omega) y + C_a := by rw [one_mul]
  refine ⟨hanch, ?_, ?_⟩
  · -- Local ball integral bound on |F0|
    intro z
    by_cases hN_big : N₀ ≤ N
    · have hsmall : hAnom d N x ≤ 1 / 16 := hN₀ N hN_big x hmin
      obtain ⟨_, hh_le⟩ := hK_bdd N hN x hmin
      set h := hAnom d N x
      have hh_pos : 0 < h := hAnom_pos (by omega) x
      let cap0 : Set (S d) := {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ h0 d N}
      let caph : Set (S d) := {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ h}
      have hsub : cap0 ⊆ caph := fun y hy => hy.trans (h0_le_hAnom d N x)
      have hcap0_meas : MeasurableSet cap0 :=
        measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
      have hFpot_int : IntegrableOn (Fpot s x (by omega)) caph (surfMeasure d) :=
        (hf_loc N hN x hmin hsmall z).1
      have hFpot_le := (hf_loc N hN x hmin hsmall z).2
      have hdom_cap : ∫ y in cap0, |F0 s x y| ∂(surfMeasure d) ≤
          K_max * (∫ y in cap0, Fpot s x (by omega) y ∂(surfMeasure d)) +
          C_a * (surfMeasure d cap0).toReal := by
        have h1 := setIntegral_mono_ae_restrict hF0_int.abs.integrableOn
          (((hFpot_int.mono_set hsub).const_mul K_max).add (integrableOn_const (measure_ne_top _ _)))
          (ae_restrict_of_ae hF0_dom_Fpot)
        change ∫ y in cap0, |F0 s x y| ∂(surfMeasure d) ≤
          ∫ y in cap0, (K_max * Fpot s x (by omega) y + C_a) ∂(surfMeasure d) at h1
        rw [integral_add ((hFpot_int.mono_set hsub).const_mul K_max) (integrableOn_const (measure_ne_top _ _)),
          integral_const_mul, setIntegral_const, smul_eq_mul, measureReal_def, mul_comm _ C_a] at h1
        exact h1
      have hFpot_ae_nn : ∀ᵐ y ∂(surfMeasure d), 0 ≤ Fpot s x (by omega) y := by
        have hfin : ∀ j : Fin N, ∀ᵐ y ∂(surfMeasure d), y ≠ x j := fun j => by
          rw [ae_iff, show {y : S d | ¬ y ≠ x j} = {x j} by ext y; simp]
          have h1 := sigma_singleton_eq_zero hd (x j)
          rw [sigma_apply] at h1
          exact (mul_eq_zero.mp h1).resolve_left
            (ENNReal.ofReal_pos.mpr (inv_pos.mpr hA_pos)).ne'
        exact (ae_all_iff.mpr hfin).mono fun y hy => Fpot_nonneg (by omega) (by omega) hmin hy
      have hmono_cap : ∫ y in cap0, Fpot s x (by omega) y ∂(surfMeasure d) ≤
          ∫ y in caph, Fpot s x (by omega) y ∂(surfMeasure d) :=
        setIntegral_mono_set hFpot_int (ae_restrict_of_ae hFpot_ae_nn) (Filter.Eventually.of_forall hsub)
      have hvol_cap0 : (surfMeasure d cap0).toReal ≤ sphereArea d * c₂ * (h0 d N) ^ d := by
        have hcb : cap0 = Metric.closedBall z (h0 d N) := by
          ext y; simp [cap0, Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
        rw [hcb]
        have hsig := sigma_closedBall_eq_capArea' hd z hh0_pos.le (by linarith)
        rw [sigma_apply] at hsig
        have h1 : surfMeasure d (Metric.closedBall z (h0 d N)) =
            ENNReal.ofReal (sphereArea d * (capArea d (h0 d N) / capArea d 2)) := by
          rw [ENNReal.ofReal_mul hA_pos.le, ← hsig, ← mul_assoc,
            ← ENNReal.ofReal_mul hA_pos.le, mul_inv_cancel₀ hA_pos.ne', ENNReal.ofReal_one, one_mul]
        rw [h1, ENNReal.toReal_ofReal (mul_nonneg hA_pos.le
          (div_nonneg (capArea_nonneg hd hh0_pos.le (by linarith)) (capArea_two_pos hd).le))]
        have hcap_le := (hcap (h0 d N) hh0_pos.le (by linarith)).2
        nlinarith
      have hratio_d : (h0 d N) ^ (-(d : ℝ)) * h ^ d ≤ C_h ^ d := by
        rw [Real.rpow_neg hh0_pos.le, Real.rpow_natCast]
        have hpow : h ^ d ≤ (C_h * h0 d N) ^ d := pow_le_pow_left₀ hh_pos.le hh_le d
        rw [mul_pow] at hpow
        calc ((h0 d N) ^ d)⁻¹ * h ^ d ≤ ((h0 d N) ^ d)⁻¹ * (C_h ^ d * (h0 d N) ^ d) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = C_h ^ d := by field_simp [(pow_pos hh0_pos d).ne']
      have hFpot_int_nn : 0 ≤ ∫ y in caph, Fpot s x (by omega) y ∂(surfMeasure d) :=
        integral_nonneg_of_ae (ae_restrict_of_ae hFpot_ae_nn)
      calc (h0 d N) ^ (-(d : ℝ)) * ∫ y in cap0, |F0 s x y| ∂(surfMeasure d)
          ≤ (h0 d N) ^ (-(d : ℝ)) * (K_max * (∫ y in caph, Fpot s x (by omega) y ∂(surfMeasure d)) +
              C_a * (sphereArea d * c₂ * (h0 d N) ^ d)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh0_pos.le _)
            exact hdom_cap.trans (add_le_add
              (mul_le_mul_of_nonneg_left hmono_cap (by positivity))
              (mul_le_mul_of_nonneg_left hvol_cap0 hCa_pos.le))
        _ = K_max * ((h0 d N) ^ (-(d : ℝ)) * h ^ d) * (h ^ (-(d : ℝ)) *
              ∫ y in caph, Fpot s x (by omega) y ∂(surfMeasure d)) +
            C_a * sphereArea d * c₂ * ((h0 d N) ^ (-(d : ℝ)) * (h0 d N) ^ d) := by
            have h1 : h ^ d * h ^ (-(d : ℝ)) = 1 := by
              rw [← Real.rpow_natCast h d, ← Real.rpow_add hh_pos, add_neg_cancel, Real.rpow_zero]
            calc (h0 d N) ^ (-(d : ℝ)) * (K_max * (∫ y in caph, Fpot s x (by omega) y ∂(surfMeasure d)) +
                    C_a * (sphereArea d * c₂ * (h0 d N) ^ d))
                = K_max * ((h0 d N) ^ (-(d : ℝ)) * (h ^ d * h ^ (-(d : ℝ))) *
                    ∫ y in caph, Fpot s x (by omega) y ∂(surfMeasure d)) +
                  C_a * sphereArea d * c₂ * ((h0 d N) ^ (-(d : ℝ)) * (h0 d N) ^ d) := by rw [h1]; ring
              _ = _ := by ring
        _ ≤ K_max * C_h ^ d * C_f_loc + C_a * sphereArea d * c₂ * 1 := by
            have hcancel : (h0 d N) ^ (-(d : ℝ)) * (h0 d N) ^ d = 1 := by
              rw [← Real.rpow_natCast (h0 d N) d, ← Real.rpow_add hh0_pos, neg_add_cancel, Real.rpow_zero]
            rw [hcancel]
            refine add_le_add ?_ le_rfl
            have hterm_nn : 0 ≤ h ^ (-(d : ℝ)) * ∫ y in caph, Fpot s x (by omega) y ∂(surfMeasure d) :=
              mul_nonneg (Real.rpow_nonneg hh_pos.le _) hFpot_int_nn
            exact mul_le_mul (mul_le_mul_of_nonneg_left hratio_d (by positivity)) hFpot_le hterm_nn (by positivity)
        _ ≤ C_loc_big := by dsimp [C_loc_big]; linarith
        _ ≤ C_loc := le_max_left _ _
    · push Not at hN_big
      have hN_le : (N : ℝ) ≤ (max N₀ 2 : ℝ) := by
        have : N ≤ max N₀ 2 := le_trans hN_big.le (le_max_left _ _)
        exact_mod_cast this
      have hhd_eq : (h0 d N) ^ (-(d : ℝ)) = (N : ℝ) := by
        rw [Real.rpow_neg hh0_pos.le, Real.rpow_natCast, h0_pow_d (by omega) (by omega), inv_inv]
      calc (h0 d N) ^ (-(d : ℝ)) * ∫ y in {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ h0 d N},
              |F0 s x y| ∂(surfMeasure d)
          ≤ (N : ℝ) * ∫ y : S d, |F0 s x y| ∂(surfMeasure d) := by
            rw [hhd_eq]
            exact mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hF0_int.abs (ae_of_all _ fun _ => abs_nonneg _)) (Nat.cast_nonneg N)
        _ ≤ (N : ℝ) * (2 * (N : ℝ) * sphereArea d * uniformPotential d s) :=
            mul_le_mul_of_nonneg_left hF0_L1_crude (Nat.cast_nonneg N)
        _ ≤ (max N₀ 2 : ℝ) ^ 2 * (2 * sphereArea d * uniformPotential d s) := by
            have h1 : (N : ℝ) * (N : ℝ) ≤ (max N₀ 2 : ℝ) ^ 2 := by nlinarith
            have h2 : 0 ≤ 2 * sphereArea d * uniformPotential d s := by positivity
            nlinarith
        _ ≤ C_loc_small := by dsimp [C_loc_small]; linarith
        _ ≤ C_loc := le_max_right _ _
  · -- Weighted tail integral bound on |F0|
    intro z T hT
    let tail0 : Set (S d) := {y : S d | T * h0 d N ≤ ‖(y : Amb d) - (z : Amb d)‖}
    have htail0_meas : MeasurableSet tail0 :=
      measurableSet_le measurable_const (continuous_subtype_val.sub continuous_const).norm.measurable
    -- Integrability is automatic because weight ≤ T^(-d - α) on tail0 and F0 is globally integrable!
    have hwt_le_T : ∀ y ∈ tail0, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) ≤ T ^ (-(d : ℝ) - α) := by
      intro y hy
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      rw [le_div_iff₀ hh0_pos]; exact hy
    have hprod_int : IntegrableOn (fun y : S d =>
        (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * |F0 s x y|) tail0 (surfMeasure d) := by
      have hmeas : Measurable (fun y : S d =>
          (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * |F0 s x y|) := by
        refine ((((continuous_subtype_val.sub continuous_const).norm.measurable.div_const _).pow_const _)).mul ?_
        unfold F0 totalPot
        exact (measurable_const.mul ((Finset.measurable_sum _ fun i _ =>
          ((continuous_subtype_val.sub continuous_const).norm.measurable.pow_const (-s))).sub
          measurable_const)).abs
      refine (hF0_int.abs.integrableOn.const_mul (T ^ (-(d : ℝ) - α))).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem htail0_meas] with y hy
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hh0_pos.le) _),
        Real.norm_of_nonneg (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hwt_le_T y hy) (abs_nonneg _)
    refine ⟨hprod_int, ?_⟩
    by_cases hN_big : N₀ ≤ N
    · have hsmall : hAnom d N x ≤ 1 / 16 := hN₀ N hN_big x hmin
      obtain ⟨_, hh_le⟩ := hK_bdd N hN x hmin
      set h := hAnom d N x
      have hh_pos : 0 < h := hAnom_pos (by omega) x
      -- Bound the constant C_a part via F0_weighted_tail_const_part!
      have hconst_part : (h0 d N) ^ (-(d : ℝ)) *
          ∫ y in tail0, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * C_a ∂(surfMeasure d) ≤
          C_const_tail * T ^ (-α) :=
        F0_weighted_tail_const_part hd hN hα0 hCa_pos z hT
      -- Bound the K_max * Fpot part using Fpot_weighted_tail_le (and local cover if T * h0 < 2 * h)
      have hFpot_ae_nn : ∀ᵐ y ∂(surfMeasure d), 0 ≤ Fpot s x (by omega) y := by
        have hfin : ∀ j : Fin N, ∀ᵐ y ∂(surfMeasure d), y ≠ x j := fun j => by
          rw [ae_iff, show {y : S d | ¬ y ≠ x j} = {x j} by ext y; simp]
          have h1 := sigma_singleton_eq_zero hd (x j)
          rw [sigma_apply] at h1
          exact (mul_eq_zero.mp h1).resolve_left
            (ENNReal.ofReal_pos.mpr (inv_pos.mpr hA_pos)).ne'
        exact (ae_all_iff.mpr hfin).mono fun y hy => Fpot_nonneg (by omega) (by omega) hmin hy
      have hFpot_int : Integrable (Fpot s x (by omega)) (surfMeasure d) := by
        unfold Fpot
        exact (((integrable_finsetSum Finset.univ fun i _ =>
          integrable_riesz_surfMeasure hd hs0 hsd (x i)).sub (integrable_const _)).const_mul _).div_const _
      have hwt_Fpot_int : IntegrableOn (fun y : S d =>
          (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y)
          tail0 (surfMeasure d) := by
        have hmeas : Measurable (fun y : S d =>
            (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * Fpot s x (by omega) y) := by
          refine ((((continuous_subtype_val.sub continuous_const).norm.measurable.div_const _).pow_const _)).mul ?_
          unfold Fpot totalPot
          exact (measurable_const.mul ((Finset.measurable_sum _ fun i _ =>
            ((continuous_subtype_val.sub continuous_const).norm.measurable.pow_const (-s))).sub
            measurable_const)).div_const _
        refine (hFpot_int.norm.integrableOn.const_mul (T ^ (-(d : ℝ) - α))).mono' hmeas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem htail0_meas] with y hy
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hh0_pos.le) _)]
        exact mul_le_mul_of_nonneg_right (hwt_le_T y hy) (norm_nonneg _)
      have hwt_const_int : IntegrableOn (fun y : S d =>
          (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * C_a) tail0 (surfMeasure d) := by
        have hmeas : Measurable (fun y : S d =>
            (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * C_a) :=
          ((((continuous_subtype_val.sub continuous_const).norm.measurable.div_const _).pow_const _)).mul measurable_const
        refine (integrableOn_const (measure_ne_top (surfMeasure d) tail0) (C := T ^ (-(d : ℝ) - α) * C_a)).mono'
          hmeas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem htail0_meas] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hh0_pos.le) _) hCa_pos.le)]
        exact mul_le_mul_of_nonneg_right (hwt_le_T y hy) hCa_pos.le
      have hFpot_part : (h0 d N) ^ (-(d : ℝ)) *
          ∫ y in tail0, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
            (K_max * Fpot s x (by omega) y) ∂(surfMeasure d) ≤
          (K_max * C_h ^ ((d : ℝ) + α) * C_f_tail +
            K_max * C_h ^ d * C_pb * (4 * C_h) ^ d * C_f_loc * (2 * C_h) ^ α) * T ^ (-α) :=
        F0_weighted_tail_Fpot_part hd hN hs0 hsd hmin hK_ge1 hCf_loc hCf_tail hCpb hsmall hh_le
          (hf_loc N hN x hmin hsmall) (fun z' {T'} hT' => hf_tail N hN x hmin hsmall z' hT')
          hpb z hT
      -- Combine hFpot_part and hconst_part via hF0_dom_Fpot
      have hcomb_int : ∫ y in tail0, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * |F0 s x y|
            ∂(surfMeasure d) ≤
          (∫ y in tail0, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
            (K_max * Fpot s x (by omega) y) ∂(surfMeasure d)) +
          (∫ y in tail0, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * C_a ∂(surfMeasure d)) := by
        have hKint : IntegrableOn (fun y : S d =>
            (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
              (K_max * Fpot s x (by omega) y)) tail0 (surfMeasure d) := by
          have hrew : (fun y : S d => (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
              (K_max * Fpot s x (by omega) y)) =
              fun y : S d => K_max * ((‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
                Fpot s x (by omega) y) := by ext y; ring
          rw [hrew]; exact hwt_Fpot_int.const_mul K_max
        rw [← integral_add hKint hwt_const_int]
        refine setIntegral_mono_ae_restrict hprod_int (hKint.add hwt_const_int) ?_
        filter_upwards [ae_restrict_of_ae hF0_dom_Fpot] with y hy
        change (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * |F0 s x y| ≤
          (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * (K_max * Fpot s x (by omega) y) +
            (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * C_a
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hh0_pos.le) _)
      calc (h0 d N) ^ (-(d : ℝ)) * ∫ y in tail0,
            (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * |F0 s x y| ∂(surfMeasure d)
          ≤ (h0 d N) ^ (-(d : ℝ)) *
              ((∫ y in tail0, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
                (K_max * Fpot s x (by omega) y) ∂(surfMeasure d)) +
              (∫ y in tail0, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * C_a ∂(surfMeasure d))) :=
            mul_le_mul_of_nonneg_left hcomb_int (Real.rpow_nonneg hh0_pos.le _)
        _ = ((h0 d N) ^ (-(d : ℝ)) * ∫ y in tail0,
              (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) *
                (K_max * Fpot s x (by omega) y) ∂(surfMeasure d)) +
            ((h0 d N) ^ (-(d : ℝ)) * ∫ y in tail0,
              (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * C_a ∂(surfMeasure d)) := mul_add _ _ _
        _ ≤ (K_max * C_h ^ ((d : ℝ) + α) * C_f_tail +
              K_max * C_h ^ d * C_pb * (4 * C_h) ^ d * C_f_loc * (2 * C_h) ^ α) * T ^ (-α) +
            C_const_tail * T ^ (-α) := by linarith
        _ = (K_max * C_h ^ ((d : ℝ) + α) * C_f_tail +
              K_max * C_h ^ d * C_pb * (4 * C_h) ^ d * C_f_loc * (2 * C_h) ^ α +
              C_const_tail) * T ^ (-α) := by ring
        _ ≤ C_tail_big * T ^ (-α) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp [C_tail_big]; linarith
        _ ≤ C_tail * T ^ (-α) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · -- Small N < N₀
      push Not at hN_big
      have hN_le : (N : ℝ) ≤ (max N₀ 2 : ℝ) := by
        have : N ≤ max N₀ 2 := le_trans hN_big.le (le_max_left _ _)
        exact_mod_cast this
      by_cases hTh2 : 2 < T * h0 d N
      · have hempty : tail0 = ∅ := by
          ext y; simp only [tail0, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact lt_of_le_of_lt (norm_sub_le_two_on_sphere y z) hTh2
        change (h0 d N) ^ (-(d : ℝ)) *
          ∫ y in tail0, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * |F0 s x y| ∂(surfMeasure d) ≤
          C_tail * T ^ (-α)
        rw [hempty, setIntegral_empty, mul_zero]; positivity
      · push Not at hTh2
        have hT_le : T ≤ 2 * (max N₀ 2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
          have h1 : T ≤ 2 * (h0 d N)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hh0_pos]; exact hTh2
          have hinv : (h0 d N)⁻¹ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
            unfold h0; rw [← Real.rpow_neg (Nat.cast_nonneg N)]; congr 1; ring
          rw [hinv] at h1
          have h2 : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (max N₀ 2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by positivity)
          linarith
        have hTα_ge : (2 * (max N₀ 2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ (-α) ≤ T ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hT_le (by linarith)
        have hhd_eq : (h0 d N) ^ (-(d : ℝ)) = (N : ℝ) := by
          rw [Real.rpow_neg hh0_pos.le, Real.rpow_natCast, h0_pow_d (by omega) (by omega), inv_inv]
        have hwt_le1 : ∀ y ∈ tail0, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) ≤ 1 := fun y hy =>
          (hwt_le_T y hy).trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
        have hint_le : ∫ y in tail0, (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * |F0 s x y|
            ∂(surfMeasure d) ≤ ∫ y : S d, |F0 s x y| ∂(surfMeasure d) := by
          calc _ ≤ ∫ y in tail0, |F0 s x y| ∂(surfMeasure d) :=
                setIntegral_mono_on hprod_int hF0_int.abs.integrableOn htail0_meas fun y hy =>
                  mul_le_of_le_one_left (abs_nonneg _) (hwt_le1 y hy)
            _ ≤ ∫ y : S d, |F0 s x y| ∂(surfMeasure d) :=
                setIntegral_le_integral hF0_int.abs (ae_of_all _ fun _ => abs_nonneg _)
        calc (h0 d N) ^ (-(d : ℝ)) * ∫ y in tail0,
              (‖(y : Amb d) - (z : Amb d)‖ / h0 d N) ^ (-(d : ℝ) - α) * |F0 s x y| ∂(surfMeasure d)
            ≤ (N : ℝ) * (2 * (N : ℝ) * sphereArea d * uniformPotential d s) := by
              rw [hhd_eq]; exact mul_le_mul_of_nonneg_left (hint_le.trans hF0_L1_crude) (Nat.cast_nonneg N)
          _ ≤ (max N₀ 2 : ℝ) ^ 2 * (2 * sphereArea d * uniformPotential d s) := by
              have h1 : (N : ℝ) * (N : ℝ) ≤ (max N₀ 2 : ℝ) ^ 2 := by
                rw [sq]; exact mul_le_mul hN_le hN_le (Nat.cast_nonneg N) (by positivity)
              have h2 : 0 ≤ 2 * sphereArea d * uniformPotential d s := by positivity
              calc (N : ℝ) * (2 * (N : ℝ) * sphereArea d * uniformPotential d s)
                  = ((N : ℝ) * (N : ℝ)) * (2 * sphereArea d * uniformPotential d s) := by ring
                _ ≤ (max N₀ 2 : ℝ) ^ 2 * (2 * sphereArea d * uniformPotential d s) :=
                  mul_le_mul_of_nonneg_right h1 h2
          _ = ((max N₀ 2 : ℝ) ^ 2 * (2 * sphereArea d * uniformPotential d s) *
                (2 * (max N₀ 2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ α) *
              (2 * (max N₀ 2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ (-α) := by
              rw [mul_assoc ((max N₀ 2 : ℝ) ^ 2 * (2 * sphereArea d * uniformPotential d s)),
                ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
          _ ≤ C_tail_small * T ^ (-α) := by
              refine mul_le_mul (by dsimp [C_tail_small]; linarith) hTα_ge (by positivity) (by positivity)
          _ ≤ C_tail * T ^ (-α) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3dSepAndInitialCount
