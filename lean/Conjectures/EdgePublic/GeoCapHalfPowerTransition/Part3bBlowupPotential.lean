import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2bLocalPotential
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszInv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal CompactlySupported
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2bLocalPotential
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bBlowupPotential

/-! ### 4. Smooth-Cutoff Potential Split, Far-Field Limit, and Local `L^1` Convergence (§3) -/

/-- Smooth-cutoff near-field potential at window scale `L` along a blow-up sequence. -/
noncomputable def FnearChi {d : ℕ} {s : ℝ} (B : BlowupSeq d s) (n : ℕ) (L : ℝ) (u : Ed d) : ℝ :=
  (KAnom d (B.N n) (B.x n))⁻¹ *
    ∑ i : Fin (B.N n), radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) *
      ((hAnom d (B.N n) (B.x n)) ^ s *
        ‖stereo (B.z n) (tangentFrame (B.z n)) (hAnom d (B.N n) (B.x n)) u - (B.x n i : Amb d)‖ ^ (-s))

/-- Smooth-cutoff far-field potential (including the subtracted anchor `-a`) at window scale `L`. -/
noncomputable def FfarChi {d : ℕ} {s : ℝ} (B : BlowupSeq d s) (n : ℕ) (L : ℝ) (u : Ed d) : ℝ :=
  Fpot s (B.x n) (by have := B.hN n; omega)
    (stereoS (B.z n) (tangentFrame (B.z n)) (tangentFrame_ortho (B.z n))
      (hAnom d (B.N n) (B.x n)) u) - FnearChi B n L u

/-- Helper: `1 ≤ stereoWeight h u` for all `h` and `u`. -/
private lemma one_le_stereoWeight {d : ℕ} (h : ℝ) (u : Ed d) : 1 ≤ stereoWeight h u := by
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ stereoWeight h u := Real.sqrt_le_sqrt (by
        have hnn : 0 ≤ h ^ 2 * ‖u‖ ^ 2 / 4 := by positivity
        linarith)

/-- Helper: 1D Lipschitz bound for `t ↦ t^(-s)` on `[a, ∞)` (`a > 0`, `s > 0`). -/
private lemma abs_rpow_neg_sub_le {s a x y : ℝ} (hs0 : 0 < s) (ha : 0 < a)
    (hx : a ≤ x) (hy : a ≤ y) :
    |x ^ (-s) - y ^ (-s)| ≤ s * a ^ (-s - 1) * |x - y| := by
  have hdiff : ∀ t ∈ Set.Ici a,
      HasDerivAt (fun r : ℝ => r ^ (-s)) ((-s) * t ^ (-s - 1)) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le ha ht
    exact Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have hnorm : ∀ t ∈ Set.Ici a, ‖(-s) * t ^ (-s - 1)‖ ≤ s * a ^ (-s - 1) := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le ha ht
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hs0,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha ht (by linarith)) hs0.le
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hdiff t ht).hasDerivWithinAt) hnorm (convex_Ici a) hy hx
  simpa only [Real.norm_eq_abs] using hlip

/-- Uniform boundedness and Lipschitz bound of `FfarChi B n L` on `closedBall 0 L`. -/
lemma FfarChi_bdd_and_lip {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s) {L : ℝ} (hL : 4 ≤ L) :
    ∃ M_L : ℝ, 0 < M_L ∧ ∀ᶠ n in atTop,
      (∀ u ∈ Metric.closedBall (0 : Ed d) L, |FfarChi B n L u| ≤ M_L) ∧
      (∀ u ∈ Metric.closedBall (0 : Ed d) L, ∀ v ∈ Metric.closedBall (0 : Ed d) L,
        |FfarChi B n L u - FfarChi B n L v| ≤ M_L * ‖u - v‖) := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨Cfl, hCfl, hlip⟩ := Ffar_lipschitz_on_ball hd hs_gt
  obtain ⟨Cfb, hCfb, hfar⟩ := Ffar_abs_le_on_ball hd hs_gt hsd
  obtain ⟨Cp, hCp, hpack⟩ := card_closedBall_le_of_hAnom hd
  let B_far : ℝ := Cfb * ((5 * L) ^ d * (1 + 2 * (5 * L)) ^ ((d : ℝ) - s) +
    (5 * L) ^ ((d : ℝ) - s - 1) * L)
  let L_far : ℝ := Cfl * (5 * L) ^ ((d : ℝ) - s - 1)
  let B_ann : ℝ := Cp * (5 * L) ^ d * (2 * L) ^ (-s)
  let L_ann : ℝ := Cp * (5 * L) ^ d * (s * (2 * L) ^ (-s - 1))
  let M_L : ℝ := max (B_far + B_ann) (L_far + L_ann) + 1
  refine ⟨M_L, by positivity, ?_⟩
  have hsmall : ∀ᶠ n in atTop, 5 * L * hAnom d (B.N n) (B.x n) ≤ 1 / 2 := by
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp B.hh_zero) ((1 / 2 : ℝ) / (5 * L)) (by positivity)
    rw [Filter.eventually_atTop]
    refine ⟨n₀, fun n hn => ?_⟩
    have hlt := hn₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hAnom_pos (by have := B.hN n; omega) (B.x n))] at hlt
    have := (lt_div_iff₀ (by positivity : 0 < 5 * L)).mp hlt
    linarith
  filter_upwards [hsmall] with n hn
  set h := hAnom d (B.N n) (B.x n)
  have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
  have hKpos : 0 < KAnom d (B.N n) (B.x n) :=
    KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n)
  let U := tangentFrame (B.z n)
  have hU := tangentFrame_ortho (B.z n)
  -- Express FfarChi = Ffar(R_cut = 5 * L) + annulus sum over i ∈ nearIdx(5 * L) with 1 - χ(pt_i) ≠ 0
  let Rcut : ℝ := 5 * L
  have hRcut_h : Rcut * h ≤ 1 := by dsimp [Rcut]; linarith
  have hLh : h * L ≤ 2 := by nlinarith
  -- If ‖blowupPt B n i‖ ≤ 5*L then i ∈ nearIdx(5*L)
  have hsupp_in_near : ∀ i : Fin (B.N n),
      radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) ≠ 0 →
      i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut := by
    intro i hi
    have hnorm_lt : ‖blowupPt B n i‖ < 5 * L := by
      by_contra hge; push Not at hge
      exact hi (radBump_eq_zero (0 : Ed d) (by linarith) (by simpa using hge))
    simp only [nearIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := stereo_dist_center (B.z n) U hU hh (blowupPt B n i)
    have hst_i : stereo (B.z n) U h (blowupPt B n i) = (B.x n i : Amb d) :=
      stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
    rw [hst_i] at h1
    have hbw1 : 1 ≤ stereoWeight h (blowupPt B n i) := one_le_stereoWeight h (blowupPt B n i)
    have hdiv : ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ / h ≤ ‖blowupPt B n i‖ := by
      rw [h1]; exact div_le_self (norm_nonneg _) hbw1
    exact ((div_le_iff₀ hh).mp (hdiv.trans hnorm_lt.le))
  -- Also if i ∈ nearIdx(5*L) and 1 - radBump ≠ 0, then ‖x_i - z_n‖ ≥ 3 * L * h
  have hann_dist : ∀ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut,
      1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) ≠ 0 →
      3 * L * h ≤ ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ := by
    intro i hi hne
    have hnorm_gt : 4 * L < ‖blowupPt B n i‖ := by
      by_contra hle; push Not at hle
      have h1 := radBump_eq_one (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith) (by simpa using hle)
      exact hne (by linarith)
    simp only [nearIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h1 := stereo_dist_center (B.z n) U hU hh (blowupPt B n i)
    have hst_i : stereo (B.z n) U h (blowupPt B n i) = (B.x n i : Amb d) :=
      stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
    rw [hst_i] at h1
    -- Since ‖x_i - z_n‖ ≤ 5*L*h ≤ 1/2, stereoWeight ≤ 4/3
    have hbw_le : stereoWeight h (blowupPt B n i) ≤ 4 / 3 := by
      have hws := stereoWeight_stereoInv (B.z n) U hU hh (B.hanti n i)
      have hsq := norm_sub_sq_on_sphere (B.x n i) (B.z n)
      have h1c : 1 + ⟪(B.x n i : Amb d), (B.z n : Amb d)⟫ =
          2 - ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ^ 2 / 2 := by linarith
      have hle_half : ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ≤ 1 / 2 := hi.trans hn
      have hsq_le : ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle_half 2
      have hden_ge : 2 - (1 / 2 : ℝ) ^ 2 / 2 ≤ 1 + ⟪(B.x n i : Amb d), (B.z n : Amb d)⟫ := by
        rw [h1c]; linarith
      have hfrac_le : 2 / (1 + ⟪(B.x n i : Amb d), (B.z n : Amb d)⟫) ≤ (4 / 3 : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      change stereoWeight h (stereoInv (B.z n) U h (B.x n i : Amb d)) ≤ 4 / 3
      rw [hws]
      calc Real.sqrt (2 / (1 + ⟪(B.x n i : Amb d), (B.z n : Amb d)⟫))
          ≤ Real.sqrt ((4 / 3 : ℝ) ^ 2) := Real.sqrt_le_sqrt hfrac_le
        _ = 4 / 3 := Real.sqrt_sq (by norm_num)
    have hge : 3 * L ≤ ‖blowupPt B n i‖ / stereoWeight h (blowupPt B n i) := by
      rw [le_div_iff₀ (stereoWeight_pos h _)]
      nlinarith
    rw [← h1, le_div_iff₀ hh] at hge
    exact hge
  -- Decomposition: FfarChi = Ffar + annSum
  let annSum : Ed d → ℝ := fun u =>
    (KAnom d (B.N n) (B.x n))⁻¹ *
      ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut,
        (1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i)) *
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))
  have hdecomp : ∀ u : Ed d,
      FfarChi B n L u = Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut u + annSum u := by
    intro u
    unfold FfarChi FnearChi annSum
    rw [Fpot_stereo_eq_near_add_far s (by have := B.hN n; omega) (B.x n) (B.z n) U hU Rcut u]
    have hsum_near : ∑ i : Fin (B.N n), radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) *
        (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) =
        ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut,
          radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) *
            (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have h0 : radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) = 0 := by
        by_contra hne; exact hi (hsupp_in_near i hne)
      rw [h0, zero_mul]
    rw [hsum_near]
    unfold Fnear
    have hadd : (KAnom d (B.N n) (B.x n))⁻¹ *
        ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut,
          radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) *
            (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) +
      (KAnom d (B.N n) (B.x n))⁻¹ *
        ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut,
          (1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i)) *
            (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) =
      h ^ s / KAnom d (B.N n) (B.x n) *
        ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut,
          ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hsimp : ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut,
          (radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) *
              (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) +
            (1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i)) *
              (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) =
          h ^ s * ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut,
            ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsimp]; ring
    linarith
  have hcard : ((nearIdx d (B.N n) (B.x n) (B.z n) Rcut).card : ℝ) ≤
      Cp * KAnom d (B.N n) (B.x n) * (5 * L) ^ d :=
    hpack (B.N n) (by have := B.hN n; omega) (B.x n) (B.z n) (by linarith)
  constructor
  · intro u hu
    rw [hdecomp u]
    have hfar_u := hfar (B.N n) (B.hN n) (B.x n) (B.hmin n) (B.z n) U hU hL (by linarith) hRcut_h u hu
    have hann_u : |annSum u| ≤ B_ann := by
      unfold annSum
      rw [abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
      have hterm_bd : ∀ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut,
          |(1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i)) *
            (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))| ≤ (2 * L) ^ (-s) := by
        intro i hi
        by_cases h0 : 1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) = 0
        · rw [h0, zero_mul, abs_zero]; exact Real.rpow_nonneg (by linarith) _
        · have hdi : 3 * L * h ≤ ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ := hann_dist i hi h0
          have hu_z : ‖stereo (B.z n) U h u - (B.z n : Amb d)‖ ≤ L * h := by
            have h1 := stereo_dist_center (B.z n) U hU hh u
            have hbw1 : 1 ≤ stereoWeight h u := one_le_stereoWeight h u
            have huL : ‖u‖ ≤ L := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
            exact (div_le_iff₀ hh).mp (h1 ▸ (div_le_self (norm_nonneg _) hbw1).trans huL)
          have hdist_ge : 2 * L * h ≤ ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ := by
            have htri : ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ≤
                ‖(B.x n i : Amb d) - stereo (B.z n) U h u‖ +
                  ‖stereo (B.z n) U h u - (B.z n : Amb d)‖ := by
              have := norm_add_le ((B.x n i : Amb d) - stereo (B.z n) U h u)
                (stereo (B.z n) U h u - (B.z n : Amb d))
              simpa using this
            rw [norm_sub_rev (B.x n i : Amb d) (stereo (B.z n) U h u)] at htri; linarith
          have h1m_nn : 0 ≤ 1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) :=
            sub_nonneg.mpr (radBump_le_one _ _ _ _)
          have h1m_le1 : 1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) ≤ 1 := by
            linarith [radBump_nonneg (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i)]
          rw [abs_of_nonneg (mul_nonneg h1m_nn (mul_nonneg (Real.rpow_nonneg hh.le _)
            (Real.rpow_nonneg (norm_nonneg _) _)))]
          calc (1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i)) *
                (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))
              ≤ 1 * (h ^ s * (2 * L * h) ^ (-s)) :=
                mul_le_mul h1m_le1
                  (mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith) hh) hdist_ge (by linarith))
                    (Real.rpow_nonneg hh.le _))
                  (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg (norm_nonneg _) _))
                  zero_le_one
            _ = (2 * L) ^ (-s) := by
                rw [one_mul, Real.mul_rpow (by positivity) hh.le, ← mul_assoc,
                  mul_comm (h ^ s), mul_assoc, ← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero, mul_one]
      calc (KAnom d (B.N n) (B.x n))⁻¹ *
            |∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut,
              (1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i)) *
                (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))|
          ≤ (KAnom d (B.N n) (B.x n))⁻¹ *
              ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut, (2 * L) ^ (-s) :=
            mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bd))
              (inv_nonneg.mpr hKpos.le)
        _ = (KAnom d (B.N n) (B.x n))⁻¹ *
              (((nearIdx d (B.N n) (B.x n) (B.z n) Rcut).card : ℝ) * (2 * L) ^ (-s)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (KAnom d (B.N n) (B.x n))⁻¹ *
              ((Cp * KAnom d (B.N n) (B.x n) * (5 * L) ^ d) * (2 * L) ^ (-s)) := by gcongr
        _ = B_ann := by dsimp [B_ann]; field_simp [hKpos.ne']
    calc |Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut u + annSum u|
        ≤ |Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut u| + |annSum u| :=
          abs_add_le _ _
      _ ≤ B_far + B_ann := add_le_add hfar_u hann_u
      _ ≤ M_L := by dsimp [M_L]; linarith [le_max_left (B_far + B_ann) (L_far + L_ann)]
  · intro u hu v hv
    rw [hdecomp u, hdecomp v]
    have hfar_lip := hlip (B.N n) (by have := B.hN n; omega) (B.x n) (B.z n) U hU
      (L := L) (R_cut := Rcut) (by linarith) (by dsimp [Rcut]; linarith) hLh u hu v hv
    have hann_lip : |annSum u - annSum v| ≤ L_ann * ‖u - v‖ := by
      unfold annSum
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
      have hterm_lip : ∀ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut,
          |(1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i)) *
              (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) -
            (1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i)) *
              (h ^ s * ‖stereo (B.z n) U h v - (B.x n i : Amb d)‖ ^ (-s))| ≤
          s * (2 * L) ^ (-s - 1) * ‖u - v‖ := by
        intro i hi
        rw [← mul_sub, ← mul_sub]
        by_cases h0 : 1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) = 0
        · rw [h0, zero_mul, abs_zero]
          exact mul_nonneg (mul_nonneg hs0.le (Real.rpow_nonneg (by linarith) _)) (norm_nonneg _)
        · have hdi : 3 * L * h ≤ ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ := hann_dist i hi h0
          have hdist_ge_w : ∀ w ∈ Metric.closedBall (0 : Ed d) L,
              2 * L * h ≤ ‖stereo (B.z n) U h w - (B.x n i : Amb d)‖ := fun w hw => by
            have hw_z : ‖stereo (B.z n) U h w - (B.z n : Amb d)‖ ≤ L * h := by
              have h1 := stereo_dist_center (B.z n) U hU hh w
              have hbw1 : 1 ≤ stereoWeight h w := one_le_stereoWeight h w
              have hwL : ‖w‖ ≤ L := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
              exact (div_le_iff₀ hh).mp (h1 ▸ (div_le_self (norm_nonneg _) hbw1).trans hwL)
            have htri : ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ≤
                ‖(B.x n i : Amb d) - stereo (B.z n) U h w‖ +
                  ‖stereo (B.z n) U h w - (B.z n : Amb d)‖ := by
              have := norm_add_le ((B.x n i : Amb d) - stereo (B.z n) U h w)
                (stereo (B.z n) U h w - (B.z n : Amb d))
              simpa using this
            rw [norm_sub_rev (B.x n i : Amb d) (stereo (B.z n) U h w)] at htri; linarith
          have hdu : 2 * L * h ≤ ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ := hdist_ge_w u hu
          have hdv : 2 * L * h ≤ ‖stereo (B.z n) U h v - (B.x n i : Amb d)‖ := hdist_ge_w v hv
          have hst_lip : |‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ -
              ‖stereo (B.z n) U h v - (B.x n i : Amb d)‖| ≤ h * ‖u - v‖ := by
            have hrev := abs_norm_sub_norm_le
              (stereo (B.z n) U h u - (B.x n i : Amb d))
              (stereo (B.z n) U h v - (B.x n i : Amb d))
            have hsub_eq : (stereo (B.z n) U h u - (B.x n i : Amb d)) -
                (stereo (B.z n) U h v - (B.x n i : Amb d)) =
                stereo (B.z n) U h u - stereo (B.z n) U h v := by abel
            rw [hsub_eq] at hrev
            have hch := stereo_chord_dist (B.z n) U hU hh u v
            have hbw_ge1 : 1 ≤ stereoWeight h u * stereoWeight h v :=
              one_le_mul_of_one_le_of_one_le (one_le_stereoWeight h u) (one_le_stereoWeight h v)
            have hnorm_st : ‖stereo (B.z n) U h u - stereo (B.z n) U h v‖ ≤ h * ‖u - v‖ := by
              rw [← div_le_iff₀' hh, hch]
              exact div_le_self (norm_nonneg _) hbw_ge1
            exact hrev.trans hnorm_st
          have hlip_i : |‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
              ‖stereo (B.z n) U h v - (B.x n i : Amb d)‖ ^ (-s)| ≤
              s * (2 * L * h) ^ (-s - 1) * h * ‖u - v‖ := by
            calc _ ≤ s * (2 * L * h) ^ (-s - 1) *
                  |‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ -
                    ‖stereo (B.z n) U h v - (B.x n i : Amb d)‖| :=
                  abs_rpow_neg_sub_le hs0 (mul_pos (by linarith) hh) hdu hdv
              _ ≤ s * (2 * L * h) ^ (-s - 1) * (h * ‖u - v‖) :=
                  mul_le_mul_of_nonneg_left hst_lip (mul_nonneg hs0.le (Real.rpow_nonneg (by positivity) _))
              _ = s * (2 * L * h) ^ (-s - 1) * h * ‖u - v‖ := by ring
          have h1m_nn : 0 ≤ 1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) :=
            sub_nonneg.mpr (radBump_le_one _ _ _ _)
          have h1m_le1 : 1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) ≤ 1 := by
            linarith [radBump_nonneg (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i)]
          rw [abs_mul, abs_of_nonneg h1m_nn]
          calc (1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i)) *
                |h ^ s * (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
                  ‖stereo (B.z n) U h v - (B.x n i : Amb d)‖ ^ (-s))|
              ≤ 1 * |h ^ s * (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
                  ‖stereo (B.z n) U h v - (B.x n i : Amb d)‖ ^ (-s))| :=
                mul_le_mul_of_nonneg_right h1m_le1 (abs_nonneg _)
            _ = h ^ s * |‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
                  ‖stereo (B.z n) U h v - (B.x n i : Amb d)‖ ^ (-s)| := by
                rw [one_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh s)]
            _ ≤ s * (2 * L) ^ (-s - 1) * ‖u - v‖ := by
                have h2 : h ^ s * (s * (2 * L * h) ^ (-s - 1) * h * ‖u - v‖) =
                    s * (2 * L) ^ (-s - 1) * ‖u - v‖ := by
                  rw [Real.mul_rpow (by linarith) hh.le]
                  have hp : h ^ s * h ^ (-s - 1) * h = 1 := by
                    calc h ^ s * h ^ (-s - 1) * h
                        = h ^ s * (h ^ (-s - 1) * h ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
                      _ = h ^ s * h ^ (-s) := by rw [← Real.rpow_add hh]; congr 2; ring
                      _ = 1 := by rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
                  calc h ^ s * (s * ((2 * L) ^ (-s - 1) * h ^ (-s - 1)) * h * ‖u - v‖)
                      = (h ^ s * h ^ (-s - 1) * h) * (s * (2 * L) ^ (-s - 1) * ‖u - v‖) := by ring
                    _ = s * (2 * L) ^ (-s - 1) * ‖u - v‖ := by rw [hp, one_mul]
                calc h ^ s * |‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
                        ‖stereo (B.z n) U h v - (B.x n i : Amb d)‖ ^ (-s)|
                    ≤ h ^ s * (s * (2 * L * h) ^ (-s - 1) * h * ‖u - v‖) :=
                      mul_le_mul_of_nonneg_left hlip_i (Real.rpow_nonneg hh.le _)
                  _ = s * (2 * L) ^ (-s - 1) * ‖u - v‖ := h2
      calc (KAnom d (B.N n) (B.x n))⁻¹ *
            |∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut,
              ((1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i)) *
                  (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) -
                (1 - radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i)) *
                  (h ^ s * ‖stereo (B.z n) U h v - (B.x n i : Amb d)‖ ^ (-s)))|
          ≤ (KAnom d (B.N n) (B.x n))⁻¹ *
              ∑ _i ∈ nearIdx d (B.N n) (B.x n) (B.z n) Rcut, (s * (2 * L) ^ (-s - 1) * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_lip))
              (inv_nonneg.mpr hKpos.le)
        _ = (KAnom d (B.N n) (B.x n))⁻¹ *
              (((nearIdx d (B.N n) (B.x n) (B.z n) Rcut).card : ℝ) *
                (s * (2 * L) ^ (-s - 1) * ‖u - v‖)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (KAnom d (B.N n) (B.x n))⁻¹ *
              ((Cp * KAnom d (B.N n) (B.x n) * (5 * L) ^ d) *
                (s * (2 * L) ^ (-s - 1) * ‖u - v‖)) := by gcongr
        _ = L_ann * ‖u - v‖ := by dsimp [L_ann]; field_simp [hKpos.ne']
    have htri : |(Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut u + annSum u) -
        (Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut v + annSum v)| ≤
        |Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut u -
          Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut v| +
        |annSum u - annSum v| := by
      have heq : (Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut u + annSum u) -
          (Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut v + annSum v) =
          (Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut u -
            Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut v) +
          (annSum u - annSum v) := by ring
      rw [heq]; exact abs_add_le _ _
    have hM_ge : L_far + L_ann ≤ M_L := by
      dsimp [M_L]; linarith [le_max_right (B_far + B_ann) (L_far + L_ann)]
    have hfar_lip' : |Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut u -
        Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut v| ≤ L_far * ‖u - v‖ :=
      hfar_lip
    calc |(Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut u + annSum u) -
            (Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut v + annSum v)|
        ≤ |Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut u -
            Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U Rcut v| +
          |annSum u - annSum v| := htri
      _ ≤ L_far * ‖u - v‖ + L_ann * ‖u - v‖ := add_le_add hfar_lip' hann_lip
      _ = (L_far + L_ann) * ‖u - v‖ := by ring
      _ ≤ M_L * ‖u - v‖ := mul_le_mul_of_nonneg_right hM_ge (norm_nonneg _)

/-- Pointwise `blowupUF`-limit of `FfarChi B n L` on `closedBall 0 L` (zero outside). -/
noncomputable def FfarLim {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s)
    {L : ℝ} (hL : 4 ≤ L) (u : Ed d) : ℝ := by
  classical
  exact if hu : u ∈ Metric.closedBall (0 : Ed d) L then
    Classical.choose (exists_tendsto_of_bdd_uf (blowupUF_le_atTop
      ((FfarChi_bdd_and_lip hd hs_gt hsd B hL).choose_spec.2.mono fun _ hn => hn.1 u hu)))
  else 0

lemma tendsto_FfarChi_pt {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s)
    {L : ℝ} (hL : 4 ≤ L) {u : Ed d} (hu : u ∈ Metric.closedBall (0 : Ed d) L) :
    Tendsto (fun n => FfarChi B n L u) (blowupUF : Filter ℕ)
      (nhds (FfarLim hd hs_gt hsd B hL u)) := by
  have hval : FfarLim hd hs_gt hsd B hL u =
      Classical.choose (exists_tendsto_of_bdd_uf (blowupUF_le_atTop
        ((FfarChi_bdd_and_lip hd hs_gt hsd B hL).choose_spec.2.mono fun _ hn => hn.1 u hu))) := by
    unfold FfarLim; simp only [hu, ↓reduceDIte]
  rw [hval]
  exact Classical.choose_spec (exists_tendsto_of_bdd_uf (blowupUF_le_atTop
    ((FfarChi_bdd_and_lip hd hs_gt hsd B hL).choose_spec.2.mono fun _ hn => hn.1 u hu)))

/-- Uniform convergence and Lipschitz continuity of `FfarLim` on `closedBall 0 L`. -/
lemma FfarLim_lip_and_uniform {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s)
    {L : ℝ} (hL : 4 ≤ L) :
    (∃ M_L : ℝ, 0 < M_L ∧
      (∀ u ∈ Metric.closedBall (0 : Ed d) L, |FfarLim hd hs_gt hsd B hL u| ≤ M_L) ∧
      (∀ u ∈ Metric.closedBall (0 : Ed d) L, ∀ v ∈ Metric.closedBall (0 : Ed d) L,
        |FfarLim hd hs_gt hsd B hL u - FfarLim hd hs_gt hsd B hL v| ≤ M_L * ‖u - v‖)) ∧
    ContinuousOn (FfarLim hd hs_gt hsd B hL) (Metric.closedBall (0 : Ed d) L) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in (blowupUF : Filter ℕ),
      ∀ u ∈ Metric.closedBall (0 : Ed d) L,
        |FfarChi B n L u - FfarLim hd hs_gt hsd B hL u| ≤ ε) := by
  obtain ⟨M_L, hML_pos, hev⟩ := FfarChi_bdd_and_lip hd hs_gt hsd B hL
  have hbd : ∀ u ∈ Metric.closedBall (0 : Ed d) L, |FfarLim hd hs_gt hsd B hL u| ≤ M_L := by
    intro u hu
    have ht := (tendsto_FfarChi_pt hd hs_gt hsd B hL hu).abs
    exact le_of_tendsto ht (blowupUF_le_atTop (hev.mono fun n hn => hn.1 u hu))
  have hlip : ∀ u ∈ Metric.closedBall (0 : Ed d) L, ∀ v ∈ Metric.closedBall (0 : Ed d) L,
      |FfarLim hd hs_gt hsd B hL u - FfarLim hd hs_gt hsd B hL v| ≤ M_L * ‖u - v‖ := by
    intro u hu v hv
    have ht := ((tendsto_FfarChi_pt hd hs_gt hsd B hL hu).sub
      (tendsto_FfarChi_pt hd hs_gt hsd B hL hv)).abs
    exact le_of_tendsto ht (blowupUF_le_atTop (hev.mono fun n hn => hn.2 u hu v hv))
  have hcont : ContinuousOn (FfarLim hd hs_gt hsd B hL) (Metric.closedBall (0 : Ed d) L) := by
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    refine ⟨ε / M_L, div_pos hε hML_pos, fun v hv hdist => ?_⟩
    rw [dist_eq_norm] at hdist
    rw [Real.dist_eq]
    calc |FfarLim hd hs_gt hsd B hL v - FfarLim hd hs_gt hsd B hL u|
        ≤ M_L * ‖v - u‖ := hlip v hv u hu
      _ < M_L * (ε / M_L) := mul_lt_mul_of_pos_left hdist hML_pos
      _ = ε := mul_div_cancel₀ ε hML_pos.ne'
  refine ⟨⟨M_L, hML_pos, hbd, hlip⟩, hcont, fun ε hε => ?_⟩
  let δ : ℝ := ε / (3 * M_L)
  have hδ : 0 < δ := by positivity
  have hcov_ball : Metric.closedBall (0 : Ed d) L ⊆
      ⋃ x ∈ Metric.closedBall (0 : Ed d) L, Metric.ball x δ :=
    fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self hδ)
  obtain ⟨Tset, hT_sub, hT_fin, hT_cov⟩ := (isCompact_closedBall (0 : Ed d) L).elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball (x := x) (ε := δ)) hcov_ball
  let Tfin : Finset (Ed d) := hT_fin.toFinset
  have hT_sub_f : ∀ p ∈ Tfin, p ∈ Metric.closedBall (0 : Ed d) L :=
    fun p hp => hT_sub (hT_fin.mem_toFinset.mp hp)
  have hall_pt : ∀ᶠ n in (blowupUF : Filter ℕ),
      ∀ p ∈ Tfin, |FfarChi B n L p - FfarLim hd hs_gt hsd B hL p| ≤ ε / 3 := by
    rw [Filter.eventually_all_finset]
    intro p hp
    have ht := tendsto_FfarChi_pt hd hs_gt hsd B hL (hT_sub_f p hp)
    have hmem := (Metric.tendsto_nhds.mp ht) (ε / 3) (by positivity)
    exact hmem.mono fun n hn => by rw [Real.dist_eq] at hn; exact hn.le
  filter_upwards [blowupUF_le_atTop hev, hall_pt] with n hn hpt u hu
  obtain ⟨p, hpS, hup⟩ := Set.mem_iUnion₂.mp (hT_cov hu)
  have hp : p ∈ Tfin := hT_fin.mem_toFinset.mpr hpS
  have hdist : ‖u - p‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hup
  have h1 := hn.2 u hu p (hT_sub_f p hp)
  have h2 := hpt p hp
  have h3 := hlip p (hT_sub_f p hp) u hu
  rw [norm_sub_rev] at h3
  have hMd : M_L * ‖u - p‖ ≤ ε / 3 := by
    have : M_L * δ = ε / 3 := by dsimp [δ]; field_simp [hML_pos.ne']
    nlinarith
  have htri : |FfarChi B n L u - FfarLim hd hs_gt hsd B hL u| ≤
      |FfarChi B n L u - FfarChi B n L p| +
        |FfarChi B n L p - FfarLim hd hs_gt hsd B hL p| +
        |FfarLim hd hs_gt hsd B hL p - FfarLim hd hs_gt hsd B hL u| := by
    calc |FfarChi B n L u - FfarLim hd hs_gt hsd B hL u|
        = |(FfarChi B n L u - FfarChi B n L p) +
            ((FfarChi B n L p - FfarLim hd hs_gt hsd B hL p) +
              (FfarLim hd hs_gt hsd B hL p - FfarLim hd hs_gt hsd B hL u))| := by ring_nf
      _ ≤ |FfarChi B n L u - FfarChi B n L p| +
            |(FfarChi B n L p - FfarLim hd hs_gt hsd B hL p) +
              (FfarLim hd hs_gt hsd B hL p - FfarLim hd hs_gt hsd B hL u)| := abs_add_le _ _
      _ ≤ |FfarChi B n L u - FfarChi B n L p| +
            (|FfarChi B n L p - FfarLim hd hs_gt hsd B hL p| +
              |FfarLim hd hs_gt hsd B hL p - FfarLim hd hs_gt hsd B hL u|) := by
          gcongr
          exact abs_add_le _ _
      _ = _ := by ring
  linarith

/-- Extended-nonnegative limit near-field potential at window scale `L`. -/
noncomputable def FnearLimENN {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (B : BlowupSeq d s)
    (L : ℝ) (u : Ed d) : ℝ≥0∞ :=
  ∫⁻ w : Ed d, ENNReal.ofReal (radBump (0 : Ed d) (4 * L) (5 * L) w) *
    (ENNReal.ofReal ‖u - w‖) ^ (-s) ∂(blowupMeasure hd B)

/-- Limit potential representative at window scale `L`: `(FnearLimENN B L u).toReal + FfarLim B L u`. -/
noncomputable def F_lim {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s)
    {L : ℝ} (hL : 4 ≤ L) (u : Ed d) : ℝ :=
  (FnearLimENN hd B L u).toReal + FfarLim hd hs_gt hsd B hL u

/-- Helper: translated Euclidean ball integral of `‖u - w‖^(-s)`. -/
private lemma integrable_and_integral_norm_sub_rpow_ball {d : ℕ} {s : ℝ}
    (hsd : s < (d : ℝ)) {r : ℝ} (hr : 0 < r) (w : Ed d) :
    IntegrableOn (fun u : Ed d => ‖u - w‖ ^ (-s)) (Metric.ball w r) volume ∧
    ∫ u in Metric.ball w r, ‖u - w‖ ^ (-s) =
      r ^ ((d : ℝ) - s) * ∫ v in Metric.ball (0 : Ed d) 1, ‖v‖ ^ (-s) := by
  have heq_ind : ((Metric.ball (0 : Ed d) r).indicator fun v : Ed d => ‖v‖ ^ (-s)) ∘
      (fun u : Ed d => u - w) =
      (Metric.ball w r).indicator (fun u : Ed d => ‖u - w‖ ^ (-s)) := by
    ext u
    by_cases hu : ‖u - w‖ < r
    · have h1 : u - w ∈ Metric.ball (0 : Ed d) r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      have h2 : u ∈ Metric.ball w r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      simp [h1, h2]
    · have h1 : u - w ∉ Metric.ball (0 : Ed d) r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      have h2 : u ∉ Metric.ball w r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      simp [h1, h2]
  have hint : IntegrableOn (fun u : Ed d => ‖u - w‖ ^ (-s)) (Metric.ball w r) volume := by
    have h0 : Integrable ((Metric.ball (0 : Ed d) r).indicator fun v : Ed d => ‖v‖ ^ (-s)) volume :=
      (Part3aFracOp.integrableOn_norm_rpow_ball (d := d) (p := s) hsd hr).integrable_indicator measurableSet_ball
    have hcomp := ((measurePreserving_sub_right volume w).integrable_comp_emb
      (measurableEmbedding_subRight w)).mpr h0
    rw [heq_ind] at hcomp
    exact (integrable_indicator_iff measurableSet_ball).mp hcomp
  refine ⟨hint, ?_⟩
  rw [← integral_indicator measurableSet_ball, ← heq_ind]
  have hmp := (measurePreserving_sub_right volume w).integral_comp (measurableEmbedding_subRight w)
    ((Metric.ball (0 : Ed d) r).indicator fun v : Ed d => ‖v‖ ^ (-s))
  simp only [Function.comp_apply] at hmp ⊢
  rw [hmp, integral_indicator measurableSet_ball]
  exact Part3aFracOp.setIntegral_norm_rpow_ball (d := d) (p := s) hr

/-- Helper part 1 of `FnearLim_integrable_and_trunc_le`: a.e. finiteness and `L^1` integrability. -/
private lemma FnearLim_ae_fin_and_integrable {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hsd : s < (d : ℝ)) (B : BlowupSeq d s) {L : ℝ} (hL : 4 ≤ L) :
    (∀ᵐ u ∂(volume.restrict (Metric.ball (0 : Ed d) L)), FnearLimENN hd B L u ≠ ⊤) ∧
    IntegrableOn (fun u : Ed d => (FnearLimENN hd B L u).toReal) (Metric.ball (0 : Ed d) L) volume := by
  have : (blowupMeasure hd B).Regular := blowupMeasure_regular hd B
  have : SigmaFinite (blowupMeasure hd B) := inferInstance
  obtain ⟨Cμ, hCμ, hμ_ball⟩ := blowupMeasure_closedBall_le hd B
  let μ := blowupMeasure hd B
  let χ : Ed d → ℝ := radBump (0 : Ed d) (4 * L) (5 * L)
  have hμ5 : μ (Metric.closedBall (0 : Ed d) (5 * L)) ≤ ENNReal.ofReal (Cμ * (5 * L) ^ d) :=
    hμ_ball 0 (by linarith)
  let I1 : ℝ := ∫ v in Metric.ball (0 : Ed d) 1, ‖v‖ ^ (-s)
  have hu_int_w : ∀ w : Ed d, ‖w‖ ≤ 5 * L →
      ∫⁻ u in Metric.ball (0 : Ed d) L, (ENNReal.ofReal ‖u - w‖) ^ (-s) ∂volume ≤
        ENNReal.ofReal ((6 * L) ^ ((d : ℝ) - s) * I1) := by
    intro w hw
    have hsub : Metric.ball (0 : Ed d) L ⊆ Metric.ball w (6 * L) := fun u hu => by
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hu ⊢
      calc ‖u - w‖ ≤ ‖u‖ + ‖w‖ := norm_sub_le u w
        _ < L + 5 * L := by linarith
        _ = 6 * L := by ring
    have h6L : 0 < 6 * L := by positivity
    have hae_ne : ∀ᵐ u ∂(volume.restrict (Metric.ball w (6 * L))), u ≠ w := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff, show {u : Ed d | ¬ u ≠ w} = {w} by ext u; simp]
      exact Part3aFracOp.volume_singleton_ed (d := d) (by omega) w
    have heq_e : ∫⁻ u in Metric.ball w (6 * L), (ENNReal.ofReal ‖u - w‖) ^ (-s) ∂volume =
        ∫⁻ u in Metric.ball w (6 * L), ENNReal.ofReal (‖u - w‖ ^ (-s)) ∂volume :=
      lintegral_congr_ae (hae_ne.mono fun u hu =>
        ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu)))
    obtain ⟨hint_6L, heval⟩ := integrable_and_integral_norm_sub_rpow_ball hsd h6L w
    calc ∫⁻ u in Metric.ball (0 : Ed d) L, (ENNReal.ofReal ‖u - w‖) ^ (-s) ∂volume
        ≤ ∫⁻ u in Metric.ball w (6 * L), (ENNReal.ofReal ‖u - w‖) ^ (-s) ∂volume :=
          lintegral_mono_set hsub
      _ = ∫⁻ u in Metric.ball w (6 * L), ENNReal.ofReal (‖u - w‖ ^ (-s)) ∂volume := heq_e
      _ = ENNReal.ofReal (∫ u in Metric.ball w (6 * L), ‖u - w‖ ^ (-s)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_6L (ae_of_all _ fun _ =>
            Real.rpow_nonneg (norm_nonneg _) _)).symm
      _ = ENNReal.ofReal ((6 * L) ^ ((d : ℝ) - s) * I1) := by rw [heval]
  have hmeas_kern : Measurable (fun p : Ed d × Ed d =>
      ENNReal.ofReal (χ p.2) * (ENNReal.ofReal ‖p.1 - p.2‖) ^ (-s)) :=
    (ENNReal.measurable_ofReal.comp ((continuous_radBump _ _ _).measurable.comp measurable_snd)).mul
      ((ENNReal.measurable_ofReal.comp (continuous_fst.sub continuous_snd).norm.measurable).pow_const (-s))
  have hton : ∫⁻ u in Metric.ball (0 : Ed d) L, FnearLimENN hd B L u ∂volume < ⊤ := by
    have hswap := MeasureTheory.lintegral_lintegral_swap
      (μ := volume.restrict (Metric.ball (0 : Ed d) L)) (ν := μ)
      (f := fun u w => ENNReal.ofReal (χ w) * (ENNReal.ofReal ‖u - w‖) ^ (-s))
      hmeas_kern.aemeasurable
    change ∫⁻ u in Metric.ball (0 : Ed d) L,
        ∫⁻ w : Ed d, ENNReal.ofReal (χ w) * (ENNReal.ofReal ‖u - w‖) ^ (-s) ∂μ ∂volume < ⊤
    rw [hswap]
    have hbd_w : ∀ w : Ed d,
        ∫⁻ u in Metric.ball (0 : Ed d) L, ENNReal.ofReal (χ w) * (ENNReal.ofReal ‖u - w‖) ^ (-s) ∂volume ≤
          (Metric.closedBall (0 : Ed d) (5 * L)).indicator
            (fun _ => ENNReal.ofReal ((6 * L) ^ ((d : ℝ) - s) * I1)) w := by
      intro w
      have hmeas_u : Measurable (fun u : Ed d => (ENNReal.ofReal ‖u - w‖) ^ (-s)) :=
        (ENNReal.measurable_ofReal.comp (continuous_id.sub continuous_const).norm.measurable).pow_const (-s)
      rw [lintegral_const_mul _ hmeas_u]
      by_cases hw : w ∈ Metric.closedBall (0 : Ed d) (5 * L)
      · rw [Set.indicator_of_mem hw]
        have hw5 : ‖w‖ ≤ 5 * L := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        have hχ1 : ENNReal.ofReal (χ w) ≤ 1 := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (radBump_le_one _ _ _ _)
        calc ENNReal.ofReal (χ w) *
              ∫⁻ u in Metric.ball (0 : Ed d) L, (ENNReal.ofReal ‖u - w‖) ^ (-s) ∂volume
            ≤ 1 * ENNReal.ofReal ((6 * L) ^ ((d : ℝ) - s) * I1) :=
              mul_le_mul' hχ1 (hu_int_w w hw5)
          _ = ENNReal.ofReal ((6 * L) ^ ((d : ℝ) - s) * I1) := one_mul _
      · rw [Set.indicator_of_notMem hw]
        have hgt : 5 * L < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hw
        have hχ0 : χ w = 0 := radBump_eq_zero (0 : Ed d) (by linarith) (by simpa using hgt.le)
        rw [hχ0, ENNReal.ofReal_zero, zero_mul]
    calc ∫⁻ w : Ed d, ∫⁻ u in Metric.ball (0 : Ed d) L,
            ENNReal.ofReal (χ w) * (ENNReal.ofReal ‖u - w‖) ^ (-s) ∂volume ∂μ
        ≤ ∫⁻ w : Ed d, (Metric.closedBall (0 : Ed d) (5 * L)).indicator
            (fun _ => ENNReal.ofReal ((6 * L) ^ ((d : ℝ) - s) * I1)) w ∂μ :=
          lintegral_mono hbd_w
      _ = ENNReal.ofReal ((6 * L) ^ ((d : ℝ) - s) * I1) * μ (Metric.closedBall (0 : Ed d) (5 * L)) := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
      _ ≤ ENNReal.ofReal ((6 * L) ^ ((d : ℝ) - s) * I1) * ENNReal.ofReal (Cμ * (5 * L) ^ d) :=
          mul_le_mul' le_rfl hμ5
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ u ∂(volume.restrict (Metric.ball (0 : Ed d) L)), FnearLimENN hd B L u ≠ ⊤ :=
    ae_lt_top (Measurable.lintegral_prod_right' hmeas_kern) hton.ne |>.mono fun _ h => h.ne
  have hmeas_Fnear : Measurable (fun u : Ed d => (FnearLimENN hd B L u).toReal) :=
    (Measurable.lintegral_prod_right' hmeas_kern).ennreal_toReal
  have hint_Fnear : IntegrableOn (fun u : Ed d => (FnearLimENN hd B L u).toReal)
      (Metric.ball (0 : Ed d) L) volume := by
    refine ⟨hmeas_Fnear.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ u in Metric.ball (0 : Ed d) L, ‖(FnearLimENN hd B L u).toReal‖ₑ ∂volume
        ≤ ∫⁻ u in Metric.ball (0 : Ed d) L, FnearLimENN hd B L u ∂volume := by
          refine lintegral_mono fun u => ?_
          rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le
      _ < ⊤ := hton
  exact ⟨hae_fin, hint_Fnear⟩

/-- High-cut truncation bound on `FnearLimENN` in `L^1(ball 0 L)` (Tonelli on `μ × volume`). -/
lemma FnearLim_integrable_and_trunc_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s) {L : ℝ} (hL : 4 ≤ L) :
    (∀ᵐ u ∂(volume.restrict (Metric.ball (0 : Ed d) L)), FnearLimENN hd B L u ≠ ⊤) ∧
    IntegrableOn (fun u : Ed d => (FnearLimENN hd B L u).toReal) (Metric.ball (0 : Ed d) L) volume ∧
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ H : ℝ, 0 < H →
      ∫ u in Metric.ball (0 : Ed d) L,
        |(FnearLimENN hd B L u).toReal -
          ∫ w : Ed d, radBump (0 : Ed d) (4 * L) (5 * L) w *
            Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂(blowupMeasure hd B)| ≤
        C_L * H ^ (-((d : ℝ) - s) / s) := by
  have : (blowupMeasure hd B).Regular := blowupMeasure_regular hd B
  have : SigmaFinite (blowupMeasure hd B) := inferInstance
  obtain ⟨hae_fin, hint_Fnear⟩ := FnearLim_ae_fin_and_integrable hd hsd B hL
  obtain ⟨Cμ, hCμ, hμ_ball⟩ := blowupMeasure_closedBall_le hd B
  let μ := blowupMeasure hd B
  let χ : Ed d → ℝ := radBump (0 : Ed d) (4 * L) (5 * L)
  have hμ5 : μ (Metric.closedBall (0 : Ed d) (5 * L)) ≤ ENNReal.ofReal (Cμ * (5 * L) ^ d) :=
    hμ_ball 0 (by linarith)
  let I1 : ℝ := ∫ v in Metric.ball (0 : Ed d) 1, ‖v‖ ^ (-s)
  have hI1_nn : 0 ≤ I1 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨hae_fin, hint_Fnear, Cμ * (5 * L) ^ d * (I1 + 1), by positivity, fun H hH => ?_⟩
  let rH : ℝ := H ^ (-1 / s)
  have hrH_pos : 0 < rH := by positivity
  let diffK : Ed d → Ed d → ℝ≥0∞ := fun u w =>
    ENNReal.ofReal (χ w) * ((ENNReal.ofReal ‖u - w‖) ^ (-s) -
      ENNReal.ofReal (Part3aRieszInv.rieszTrunc H s ‖u - w‖))
  have hct_tr_prod : Continuous (fun p : Ed d × Ed d => Part3aRieszInv.rieszTrunc H s ‖p.1 - p.2‖) := by
    have heq : (fun p : Ed d × Ed d => Part3aRieszInv.rieszTrunc H s ‖p.1 - p.2‖) =
        (fun r : ℝ => Part3aRieszInv.rieszTrunc H s |r|) ∘ (fun p : Ed d × Ed d => ‖p.1 - p.2‖) :=
      funext fun p => by simp [abs_of_nonneg (norm_nonneg _)]
    rw [heq]
    exact (Part3aRieszInv.continuous_rieszTrunc hH hs0).comp (continuous_fst.sub continuous_snd).norm
  have hmeas_diff : Measurable (fun p : Ed d × Ed d => diffK p.1 p.2) :=
    (ENNReal.measurable_ofReal.comp ((continuous_radBump _ _ _).measurable.comp measurable_snd)).mul
      (((ENNReal.measurable_ofReal.comp (continuous_fst.sub continuous_snd).norm.measurable).pow_const (-s)).sub
        (ENNReal.measurable_ofReal.comp hct_tr_prod.measurable))
  have htr_le_enn : ∀ u w : Ed d,
      ENNReal.ofReal (Part3aRieszInv.rieszTrunc H s ‖u - w‖) ≤ (ENNReal.ofReal ‖u - w‖) ^ (-s) := by
    intro u w
    rcases eq_or_lt_of_le (norm_nonneg (u - w)) with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]; exact le_top
    · rw [ENNReal.ofReal_rpow_of_pos hpos]
      exact ENNReal.ofReal_le_ofReal (by
        unfold Part3aRieszInv.rieszTrunc; simp only [not_le.mpr hpos, ↓reduceIte]; exact min_le_right _ _)
  have hct_tr_u : ∀ u : Ed d, Continuous (fun w : Ed d => Part3aRieszInv.rieszTrunc H s ‖u - w‖) := fun u => by
    have heq : (fun w : Ed d => Part3aRieszInv.rieszTrunc H s ‖u - w‖) =
        (fun r : ℝ => Part3aRieszInv.rieszTrunc H s |r|) ∘ (fun w : Ed d => ‖u - w‖) :=
      funext fun w => by simp [abs_of_nonneg (norm_nonneg _)]
    rw [heq]
    exact (Part3aRieszInv.continuous_rieszTrunc hH hs0).comp (continuous_const.sub continuous_id).norm
  have htr_int_u : ∀ u : Ed d,
      Integrable (fun w : Ed d => χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖) μ := by
    intro u
    have hct : Continuous (fun w : Ed d => χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖) :=
      (continuous_radBump _ _ _).mul (hct_tr_u u)
    have hcs : HasCompactSupport (fun w : Ed d => χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖) :=
      (hasCompactSupport_radBump (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith)).mul_right
    exact hct.integrable_of_hasCompactSupport hcs
  have htr_nonneg : ∀ u w : Ed d, 0 ≤ χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ := fun u w => by
    refine mul_nonneg (radBump_nonneg _ _ _ _) ?_
    unfold Part3aRieszInv.rieszTrunc
    split_ifs
    · exact hH.le
    · exact le_min hH.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hpt_diff : ∀ᵐ u ∂(volume.restrict (Metric.ball (0 : Ed d) L)),
      ENNReal.ofReal |(FnearLimENN hd B L u).toReal -
          ∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂μ| ≤
        ∫⁻ w : Ed d, diffK u w ∂μ := by
    filter_upwards [hae_fin] with u hu_fin
    have htr_enn : ENNReal.ofReal (∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂μ) =
        ∫⁻ w : Ed d, ENNReal.ofReal (χ w) * ENNReal.ofReal (Part3aRieszInv.rieszTrunc H s ‖u - w‖) ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal (htr_int_u u) (ae_of_all _ (htr_nonneg u))]
      refine lintegral_congr fun w => ENNReal.ofReal_mul (radBump_nonneg _ _ _ _)
    have htr_le_F : ∫⁻ w : Ed d, ENNReal.ofReal (χ w) *
          ENNReal.ofReal (Part3aRieszInv.rieszTrunc H s ‖u - w‖) ∂μ ≤ FnearLimENN hd B L u :=
      lintegral_mono fun w => mul_le_mul' le_rfl (htr_le_enn u w)
    have htr_fin : ∫⁻ w : Ed d, ENNReal.ofReal (χ w) *
          ENNReal.ofReal (Part3aRieszInv.rieszTrunc H s ‖u - w‖) ∂μ ≠ ⊤ :=
      (lt_of_le_of_lt htr_le_F hu_fin.lt_top).ne
    have hge_real : ∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂μ ≤
        (FnearLimENN hd B L u).toReal := by
      rw [← ENNReal.toReal_ofReal (integral_nonneg (htr_nonneg u)), htr_enn]
      exact ENNReal.toReal_mono hu_fin htr_le_F
    rw [abs_of_nonneg (sub_nonneg.mpr hge_real)]
    have hsub_enn : ENNReal.ofReal ((FnearLimENN hd B L u).toReal -
          ∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂μ) =
        FnearLimENN hd B L u -
          ∫⁻ w : Ed d, ENNReal.ofReal (χ w) * ENNReal.ofReal (Part3aRieszInv.rieszTrunc H s ‖u - w‖) ∂μ := by
      rw [ENNReal.ofReal_sub _ (integral_nonneg (htr_nonneg u)), ENNReal.ofReal_toReal hu_fin, htr_enn]
    rw [hsub_enn]
    have hmeas_du : Measurable (fun w : Ed d => diffK u w) :=
      (ENNReal.measurable_ofReal.comp (continuous_radBump _ _ _).measurable).mul
        (((ENNReal.measurable_ofReal.comp (continuous_const.sub continuous_id).norm.measurable).pow_const (-s)).sub
          (ENNReal.measurable_ofReal.comp (hct_tr_u u).measurable))
    have hadd : FnearLimENN hd B L u =
        (∫⁻ w : Ed d, diffK u w ∂μ) +
        (∫⁻ w : Ed d, ENNReal.ofReal (χ w) * ENNReal.ofReal (Part3aRieszInv.rieszTrunc H s ‖u - w‖) ∂μ) := by
      rw [← lintegral_add_left hmeas_du]
      refine lintegral_congr fun w => ?_
      dsimp [diffK]
      rw [← mul_add, tsub_add_cancel_of_le (htr_le_enn u w)]
    rw [hadd, ENNReal.add_sub_cancel_right htr_fin]
  -- Bound the Tonelli double lintegral of diffK
  have hdiff_ton : ∫⁻ u in Metric.ball (0 : Ed d) L, ∫⁻ w : Ed d, diffK u w ∂μ ∂volume ≤
      ENNReal.ofReal (Cμ * (5 * L) ^ d * (H ^ (-((d : ℝ) - s) / s) * I1)) := by
    have hswap := MeasureTheory.lintegral_lintegral_swap
      (μ := volume.restrict (Metric.ball (0 : Ed d) L)) (ν := μ) (f := diffK) hmeas_diff.aemeasurable
    rw [hswap]
    have hinner_w : ∀ w : Ed d,
        ∫⁻ u in Metric.ball (0 : Ed d) L, diffK u w ∂volume ≤
          (Metric.closedBall (0 : Ed d) (5 * L)).indicator
            (fun _ => ENNReal.ofReal (H ^ (-((d : ℝ) - s) / s) * I1)) w := by
      intro w
      by_cases hw : w ∈ Metric.closedBall (0 : Ed d) (5 * L)
      · rw [Set.indicator_of_mem hw]
        have hdom_u : ∀ u : Ed d, diffK u w ≤
            (Metric.ball w rH).indicator (fun u => (ENNReal.ofReal ‖u - w‖) ^ (-s)) u := by
          intro u
          by_cases hub : u ∈ Metric.ball w rH
          · rw [Set.indicator_of_mem hub]
            have hχ1 : ENNReal.ofReal (χ w) ≤ 1 := by
              rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (radBump_le_one _ _ _ _)
            calc diffK u w
                ≤ 1 * ((ENNReal.ofReal ‖u - w‖) ^ (-s) - 0) :=
                  mul_le_mul' hχ1 (tsub_le_tsub_left bot_le _)
              _ = (ENNReal.ofReal ‖u - w‖) ^ (-s) := by simp
          · rw [Set.indicator_of_notMem hub]
            have hge : rH ≤ ‖u - w‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hub
            have hpos : 0 < ‖u - w‖ := lt_of_lt_of_le hrH_pos hge
            have hle_H : ‖u - w‖ ^ (-s) ≤ H := by
              calc ‖u - w‖ ^ (-s)
                  ≤ rH ^ (-s) := Real.rpow_le_rpow_of_nonpos hrH_pos hge (by linarith)
                _ = H := by
                    dsimp [rH]; rw [← Real.rpow_mul hH.le,
                      show (-1 / s) * (-s) = 1 by field_simp [hs0.ne'], Real.rpow_one]
            have heq : ENNReal.ofReal (Part3aRieszInv.rieszTrunc H s ‖u - w‖) =
                (ENNReal.ofReal ‖u - w‖) ^ (-s) := by
              rw [ENNReal.ofReal_rpow_of_pos hpos]
              congr 1; unfold Part3aRieszInv.rieszTrunc
              simp only [not_le.mpr hpos, ↓reduceIte, min_eq_right hle_H]
            dsimp [diffK]; rw [heq, tsub_self, mul_zero]
        have hae_ne : ∀ᵐ u ∂(volume.restrict (Metric.ball w rH)), u ≠ w := by
          refine ae_restrict_of_ae ?_
          rw [ae_iff, show {u : Ed d | ¬ u ≠ w} = {w} by ext u; simp]
          exact Part3aFracOp.volume_singleton_ed (d := d) (by omega) w
        obtain ⟨hint_rH, heval_rH0⟩ := integrable_and_integral_norm_sub_rpow_ball hsd hrH_pos w
        have heval_rH : ∫ u in Metric.ball w rH, ‖u - w‖ ^ (-s) =
            H ^ (-((d : ℝ) - s) / s) * I1 := by
          rw [heval_rH0]
          congr 1; dsimp [rH]; rw [← Real.rpow_mul hH.le]; congr 1; ring
        calc ∫⁻ u in Metric.ball (0 : Ed d) L, diffK u w ∂volume
            ≤ ∫⁻ u : Ed d, (Metric.ball w rH).indicator (fun u => (ENNReal.ofReal ‖u - w‖) ^ (-s)) u ∂volume :=
              (lintegral_mono hdom_u).trans (setLIntegral_le_lintegral _ _)
          _ = ∫⁻ u in Metric.ball w rH, (ENNReal.ofReal ‖u - w‖) ^ (-s) ∂volume :=
              lintegral_indicator measurableSet_ball _
          _ = ∫⁻ u in Metric.ball w rH, ENNReal.ofReal (‖u - w‖ ^ (-s)) ∂volume :=
              lintegral_congr_ae (hae_ne.mono fun u hu =>
                ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu)))
          _ = ENNReal.ofReal (∫ u in Metric.ball w rH, ‖u - w‖ ^ (-s)) :=
              (ofReal_integral_eq_lintegral_ofReal hint_rH (ae_of_all _ fun _ =>
                Real.rpow_nonneg (norm_nonneg _) _)).symm
          _ = ENNReal.ofReal (H ^ (-((d : ℝ) - s) / s) * I1) := by rw [heval_rH]
      · rw [Set.indicator_of_notMem hw]
        have hgt : 5 * L < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hw
        have hχ0 : χ w = 0 := radBump_eq_zero (0 : Ed d) (by linarith) (by simpa using hgt.le)
        simp [diffK, hχ0]
    calc ∫⁻ w : Ed d, ∫⁻ u in Metric.ball (0 : Ed d) L, diffK u w ∂volume ∂μ
        ≤ ∫⁻ w : Ed d, (Metric.closedBall (0 : Ed d) (5 * L)).indicator
            (fun _ => ENNReal.ofReal (H ^ (-((d : ℝ) - s) / s) * I1)) w ∂μ :=
          lintegral_mono hinner_w
      _ = ENNReal.ofReal (H ^ (-((d : ℝ) - s) / s) * I1) * μ (Metric.closedBall (0 : Ed d) (5 * L)) := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
      _ ≤ ENNReal.ofReal (H ^ (-((d : ℝ) - s) / s) * I1) * ENNReal.ofReal (Cμ * (5 * L) ^ d) :=
          mul_le_mul' le_rfl hμ5
      _ = ENNReal.ofReal (Cμ * (5 * L) ^ d * (H ^ (-((d : ℝ) - s) / s) * I1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  -- Convert ENNReal integral bound back to real integral bound
  have htr_u_int : IntegrableOn (fun u : Ed d =>
      ∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂μ)
      (Metric.ball (0 : Ed d) L) volume := by
    have hcont_u : Continuous (fun u : Ed d =>
        ∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂μ) := by
      refine continuous_of_dominated
        (bound := fun w : Ed d => (Metric.closedBall (0 : Ed d) (5 * L)).indicator (fun _ => H) w)
        (fun u => (htr_int_u u).aestronglyMeasurable)
        (fun u => ae_of_all _ fun w => ?_)
        ((integrableOn_const (hs := (lt_of_le_of_lt hμ5 ENNReal.ofReal_lt_top).ne)).integrable_indicator
          measurableSet_closedBall)
        (ae_of_all _ fun w => ?_)
      · rw [Real.norm_of_nonneg (htr_nonneg u w)]
        by_cases hw : w ∈ Metric.closedBall (0 : Ed d) (5 * L)
        · rw [Set.indicator_of_mem hw]
          have htr_leH : Part3aRieszInv.rieszTrunc H s ‖u - w‖ ≤ H := by
            unfold Part3aRieszInv.rieszTrunc
            split_ifs
            · exact le_rfl
            · exact min_le_left _ _
          have htr_nn_u : 0 ≤ Part3aRieszInv.rieszTrunc H s ‖u - w‖ := by
            unfold Part3aRieszInv.rieszTrunc
            split_ifs
            · exact hH.le
            · exact le_min hH.le (Real.rpow_nonneg (norm_nonneg _) _)
          have hχ1 : χ w ≤ 1 := radBump_le_one _ _ _ _
          calc χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ≤ 1 * H :=
                mul_le_mul hχ1 htr_leH htr_nn_u zero_le_one
            _ = H := one_mul _
        · rw [Set.indicator_of_notMem hw]
          have hgt : 5 * L < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hw
          dsimp only [χ]
          rw [radBump_eq_zero (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith)
            (by rw [sub_zero]; exact hgt.le), zero_mul]
      · have h2 : Continuous (fun u : Ed d => Part3aRieszInv.rieszTrunc H s ‖u - w‖) := by
          have heq : (fun u : Ed d => Part3aRieszInv.rieszTrunc H s ‖u - w‖) =
              (fun r : ℝ => Part3aRieszInv.rieszTrunc H s |r|) ∘ (fun u : Ed d => ‖u - w‖) :=
            funext fun u => by simp [abs_of_nonneg (norm_nonneg _)]
          rw [heq]
          exact (Part3aRieszInv.continuous_rieszTrunc hH hs0).comp (continuous_id.sub continuous_const).norm
        exact continuous_const.mul h2
    exact (hcont_u.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Ed d) L)).mono_set
      Metric.ball_subset_closedBall
  have hdiff_int : IntegrableOn (fun u : Ed d =>
      |(FnearLimENN hd B L u).toReal -
        ∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂μ|)
      (Metric.ball (0 : Ed d) L) volume := (hint_Fnear.sub htr_u_int).abs
  have hofReal_le : ENNReal.ofReal (∫ u in Metric.ball (0 : Ed d) L,
        |(FnearLimENN hd B L u).toReal -
          ∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂μ|) ≤
      ENNReal.ofReal (Cμ * (5 * L) ^ d * (H ^ (-((d : ℝ) - s) / s) * I1)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun _ => abs_nonneg _)]
    exact (lintegral_mono_ae hpt_diff).trans hdiff_ton
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal_le
  calc ∫ u in Metric.ball (0 : Ed d) L,
        |(FnearLimENN hd B L u).toReal -
          ∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂μ|
      ≤ Cμ * (5 * L) ^ d * (H ^ (-((d : ℝ) - s) / s) * I1) := hreal_le
    _ ≤ Cμ * (5 * L) ^ d * (I1 + 1) * H ^ (-((d : ℝ) - s) / s) := by
        have : 0 ≤ Cμ * (5 * L) ^ d * H ^ (-((d : ℝ) - s) / s) := by positivity
        nlinarith

/-- Uniform convergence on `closedBall 0 L` of the height-`H` truncated smooth-cutoff near field. -/
lemma tendsto_FnearChi_trunc_uniform {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (B : BlowupSeq d s) {L H : ℝ} (hL : 4 ≤ L) (hH : 0 < H) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (blowupUF : Filter ℕ),
      ∀ u ∈ Metric.closedBall (0 : Ed d) L,
        |(KAnom d (B.N n) (B.x n))⁻¹ *
            ∑ i : Fin (B.N n), radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) *
              Part3aRieszInv.rieszTrunc H s
                (‖stereo (B.z n) (tangentFrame (B.z n)) (hAnom d (B.N n) (B.x n)) u -
                  (B.x n i : Amb d)‖ / hAnom d (B.N n) (B.x n)) -
          ∫ w : Ed d, radBump (0 : Ed d) (4 * L) (5 * L) w *
            Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂(blowupMeasure hd B)| ≤ ε := by
  intro ε hε
  obtain ⟨Cp, hCp, hball⟩ := blowupPt_card_ball_le hd B
  obtain ⟨Cμ, hCμ, hμ_ball⟩ := blowupMeasure_closedBall_le hd B
  let χ : Ed d → ℝ := radBump (0 : Ed d) (4 * L) (5 * L)
  let tr : ℝ → ℝ := fun r => Part3aRieszInv.rieszTrunc H s |r|
  have htr_cont : Continuous tr := Part3aRieszInv.continuous_rieszTrunc hH hs0
  -- Uniform continuity of (u, w) ↦ tr ‖u - w‖ on closedBall 0 L × closedBall 0 (5*L)
  let Kprod : Set (Ed d × Ed d) :=
    Metric.closedBall (0 : Ed d) L ×ˢ Metric.closedBall (0 : Ed d) (5 * L)
  have hKprod : IsCompact Kprod := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have htr_uc : UniformContinuousOn (fun p : Ed d × Ed d => tr ‖p.1 - p.2‖) Kprod :=
    hKprod.uniformContinuousOn_of_continuous
      (htr_cont.comp (continuous_fst.sub continuous_snd).norm).continuousOn
  let Mmass : ℝ := max (Cp * (5 * L) ^ d) (Cμ * (5 * L) ^ d) + 1
  have hMmass_pos : 0 < Mmass := by positivity
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp htr_uc (ε / (6 * Mmass)) (by positivity)
  -- Finite δ-cover of closedBall 0 L
  have hcov_ball : Metric.closedBall (0 : Ed d) L ⊆
      ⋃ p ∈ Metric.closedBall (0 : Ed d) L, Metric.ball p δ :=
    fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self hδ_pos)
  obtain ⟨Tset, hT_sub, hT_fin, hT_cov⟩ := (isCompact_closedBall (0 : Ed d) L).elim_finite_subcover_image
    (fun p _ => Metric.isOpen_ball (x := p) (ε := δ)) hcov_ball
  let Tfin : Finset (Ed d) := hT_fin.toFinset
  have hT_sub_f : ∀ p ∈ Tfin, p ∈ Metric.closedBall (0 : Ed d) L :=
    fun p hp => hT_sub (hT_fin.mem_toFinset.mp hp)
  -- For each p ∈ Tfin, empirical sum of w ↦ χ w * tr ‖p - w‖ converges along blowupUF to μ-integral
  have hpt_conv : ∀ᶠ n in (blowupUF : Filter ℕ),
      ∀ p ∈ Tfin,
        |blowupEmpSum B n (fun w => χ w * Part3aRieszInv.rieszTrunc H s ‖p - w‖) -
          ∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖p - w‖ ∂(blowupMeasure hd B)| ≤ ε / 6 := by
    rw [Filter.eventually_all_finset]
    intro p _
    let fp : C_c(Ed d, ℝ) :=
      ⟨⟨fun w => χ w * Part3aRieszInv.rieszTrunc H s ‖p - w‖,
        (continuous_radBump _ _ _).mul (by
          rw [show (fun w : Ed d => Part3aRieszInv.rieszTrunc H s ‖p - w‖) =
              fun w => tr ‖p - w‖ from funext fun w => by simp [tr, abs_of_nonneg (norm_nonneg _)]]
          exact htr_cont.comp (continuous_const.sub continuous_id).norm)⟩,
        (hasCompactSupport_radBump (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith)).mul_right⟩
    have ht := tendsto_blowupEmpSum hd B fp
    exact ((Metric.tendsto_nhds.mp ht) (ε / 6) (by positivity)).mono fun n hn => by
      rw [Real.dist_eq] at hn; exact hn.le
  -- Also for n large, b_n(u)^s * b_n(w)^s - 1 ≤ ε / (6 * H * Mmass) for ‖u‖ ≤ L, ‖w‖ ≤ 5*L
  have hbw_small : ∀ᶠ n in atTop,
      ((1 + (hAnom d (B.N n) (B.x n)) ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * H * Mmass ≤ ε / 6 := by
    have ht : Tendsto (fun t : ℝ => ((1 + t ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * H * Mmass)
        (nhds 0) (nhds 0) := by
      have hc : Continuous (fun t : ℝ => ((1 + t ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * H * Mmass) :=
        ((((continuous_const.add ((continuous_id.pow 2).mul continuous_const |>.div_const 4)).rpow_const
          fun t => Or.inl (by positivity : 1 + t ^ 2 * (5 * L) ^ 2 / 4 ≠ 0)).sub continuous_const).mul
          continuous_const).mul continuous_const
      simpa using hc.tendsto 0
    have hcomp := ht.comp B.hh_zero
    exact ((Metric.tendsto_nhds.mp hcomp) (ε / 6) (by positivity)).mono fun n hn => by
      rw [Real.dist_eq, sub_zero] at hn
      exact (le_abs_self _).trans hn.le
  filter_upwards [blowupUF_le_atTop (hball 0 (by linarith : 1 ≤ 5 * L)),
    blowupUF_le_atTop hbw_small, hpt_conv] with n hcard_n hbw_n hpt_n u hu
  set h := hAnom d (B.N n) (B.x n)
  have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
  have hKpos : 0 < KAnom d (B.N n) (B.x n) :=
    KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n)
  let U := tangentFrame (B.z n)
  have hU := tangentFrame_ortho (B.z n)
  obtain ⟨p, hpS, hup⟩ := Set.mem_iUnion₂.mp (hT_cov hu)
  have hp : p ∈ Tfin := hT_fin.mem_toFinset.mpr hpS
  have hup_lt : dist u p < δ := by simpa [Metric.mem_ball] using hup
  let S5 := Finset.univ.filter (fun i : Fin (B.N n) => ‖blowupPt B n i - 0‖ ≤ 5 * L)
  have hcard_le : (S5.card : ℝ) / KAnom d (B.N n) (B.x n) ≤ Mmass := by
    rw [div_le_iff₀ hKpos]
    calc (S5.card : ℝ) ≤ Cp * KAnom d (B.N n) (B.x n) * (5 * L) ^ d := hcard_n
      _ = (Cp * (5 * L) ^ d) * KAnom d (B.N n) (B.x n) := by ring
      _ ≤ Mmass * KAnom d (B.N n) (B.x n) := by
          gcongr; dsimp [Mmass]; linarith [le_max_left (Cp * (5 * L) ^ d) (Cμ * (5 * L) ^ d)]
  -- Step A: replace sphere chordal distance with Euclidean distance in truncated sum (error ≤ ε/6)
  have hstepA : |(KAnom d (B.N n) (B.x n))⁻¹ *
        ∑ i : Fin (B.N n), χ (blowupPt B n i) *
          Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h) -
      blowupEmpSum B n (fun w => χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖)| ≤ ε / 6 := by
    unfold blowupEmpSum
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
    have hsub : ∑ i : Fin (B.N n),
        (χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h) -
          χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s ‖u - blowupPt B n i‖) =
        ∑ i ∈ S5,
        (χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h) -
          χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s ‖u - blowupPt B n i‖) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero, not_le] at hi
      have h0 : χ (blowupPt B n i) = 0 := radBump_eq_zero (0 : Ed d) (by linarith) (by simpa using hi.le)
      rw [h0, zero_mul, zero_mul, sub_self]
    rw [hsub]
    have hterm_A : ∀ i ∈ S5,
        |χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h) -
          χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s ‖u - blowupPt B n i‖| ≤
        ((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * H := by
      intro i hi
      simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero] at hi
      set wi := blowupPt B n i
      rw [← mul_sub, abs_mul, abs_of_nonneg (radBump_nonneg _ _ _ _)]
      have hbw_u_le : stereoWeight h u ≤ Real.sqrt (1 + h ^ 2 * (5 * L) ^ 2 / 4) := by
        unfold stereoWeight
        have huL : ‖u‖ ≤ L := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        have hu_sq : ‖u‖ ^ 2 ≤ (5 * L) ^ 2 := by nlinarith [norm_nonneg u]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h])
      have hbw_w_le : stereoWeight h wi ≤ Real.sqrt (1 + h ^ 2 * (5 * L) ^ 2 / 4) := by
        unfold stereoWeight
        have hwi_sq : ‖wi‖ ^ 2 ≤ (5 * L) ^ 2 := by nlinarith [norm_nonneg wi]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h])
      have hprod_ge1 : 1 ≤ (stereoWeight h u * stereoWeight h wi) ^ s :=
        Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (one_le_stereoWeight h u) (one_le_stereoWeight h wi)) hs0.le
      have hprod_le : (stereoWeight h u * stereoWeight h wi) ^ s ≤
          (1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s := by
        have hmul : stereoWeight h u * stereoWeight h wi ≤ 1 + h ^ 2 * (5 * L) ^ 2 / 4 := by
          calc stereoWeight h u * stereoWeight h wi
              ≤ Real.sqrt (1 + h ^ 2 * (5 * L) ^ 2 / 4) * Real.sqrt (1 + h ^ 2 * (5 * L) ^ 2 / 4) :=
                mul_le_mul hbw_u_le hbw_w_le (stereoWeight_pos h wi).le (Real.sqrt_nonneg _)
            _ = 1 + h ^ 2 * (5 * L) ^ 2 / 4 := Real.mul_self_sqrt (by positivity)
        exact Real.rpow_le_rpow (mul_pos (stereoWeight_pos h u) (stereoWeight_pos h wi)).le hmul hs0.le
      have hch := stereo_chord_dist (B.z n) U hU hh u wi
      have hst_i : stereo (B.z n) U h wi = (B.x n i : Amb d) :=
        stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
      rw [hst_i] at hch
      have hdiff_le : |Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h) -
            Part3aRieszInv.rieszTrunc H s ‖u - wi‖| ≤
          ((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * H := by
        rw [hch]
        rcases eq_or_lt_of_le (norm_nonneg (u - wi)) with h0 | hpos
        · rw [← h0, zero_div, sub_self, abs_zero]
          exact mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hs0.le)) hH.le
        · have hdiv_pos : 0 < ‖u - wi‖ / (stereoWeight h u * stereoWeight h wi) :=
            div_pos hpos (mul_pos (stereoWeight_pos h u) (stereoWeight_pos h wi))
          unfold Part3aRieszInv.rieszTrunc
          simp only [not_le.mpr hdiv_pos, not_le.mpr hpos, ↓reduceIte]
          have hrpow : (‖u - wi‖ / (stereoWeight h u * stereoWeight h wi)) ^ (-s) =
              (stereoWeight h u * stereoWeight h wi) ^ s * ‖u - wi‖ ^ (-s) := by
            rw [Real.div_rpow hpos.le (mul_pos (stereoWeight_pos h u) (stereoWeight_pos h wi)).le,
              Real.rpow_neg (mul_pos (stereoWeight_pos h u) (stereoWeight_pos h wi)).le,
              div_inv_eq_mul, mul_comm]
          rw [hrpow]
          set q := (stereoWeight h u * stereoWeight h wi) ^ s
          set r := ‖u - wi‖ ^ (-s)
          have hr_nn : 0 ≤ r := Real.rpow_nonneg hpos.le _
          have hge : min H r ≤ min H (q * r) :=
            min_le_min_left H (le_mul_of_one_le_left hr_nn hprod_ge1)
          have hle : min H (q * r) ≤ q * min H r := by
            rcases le_total H r with hHr | hrH
            · rw [min_eq_left hHr]
              exact (min_le_left H (q * r)).trans (le_mul_of_one_le_left hH.le hprod_ge1)
            · rw [min_eq_right hrH]; exact min_le_right H (q * r)
          rw [abs_of_nonneg (sub_nonneg.mpr hge)]
          calc min H (q * r) - min H r
              ≤ (q - 1) * min H r := by linarith
            _ ≤ ((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * H := by
                have hmin_nn : 0 ≤ min H r := le_min hH.le hr_nn
                exact mul_le_mul (by linarith) (min_le_left H r) hmin_nn (by linarith)
      calc χ wi * |Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h) -
              Part3aRieszInv.rieszTrunc H s ‖u - wi‖|
          ≤ 1 * (((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * H) :=
            mul_le_mul (radBump_le_one _ _ _ _) hdiff_le (abs_nonneg _) zero_le_one
        _ = ((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * H := one_mul _
    calc (KAnom d (B.N n) (B.x n))⁻¹ *
          |∑ i ∈ S5, (χ (blowupPt B n i) *
              Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h) -
            χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s ‖u - blowupPt B n i‖)|
        ≤ (KAnom d (B.N n) (B.x n))⁻¹ *
            ∑ _i ∈ S5, (((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * H) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_A))
            (inv_nonneg.mpr hKpos.le)
      _ = ((S5.card : ℝ) / KAnom d (B.N n) (B.x n)) * (((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * H) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ Mmass * (((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * H) :=
          mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hs0.le)) hH.le)
      _ ≤ ε / 6 := by linarith
  -- Step B: uniform continuity on empirical sum from u to p (error ≤ ε/6)
  have hstepB : |blowupEmpSum B n (fun w => χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖) -
      blowupEmpSum B n (fun w => χ w * Part3aRieszInv.rieszTrunc H s ‖p - w‖)| ≤ ε / 6 := by
    unfold blowupEmpSum
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
    have hsub : ∑ i : Fin (B.N n),
        (χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s ‖u - blowupPt B n i‖ -
          χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s ‖p - blowupPt B n i‖) =
        ∑ i ∈ S5,
        (χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s ‖u - blowupPt B n i‖ -
          χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s ‖p - blowupPt B n i‖) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero, not_le] at hi
      dsimp only [χ]
      rw [radBump_eq_zero (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith)
        (by rw [sub_zero]; exact hi.le), zero_mul, zero_mul, sub_self]
    rw [hsub]
    have hterm_B : ∀ i ∈ S5,
        |χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s ‖u - blowupPt B n i‖ -
          χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s ‖p - blowupPt B n i‖| ≤ ε / (6 * Mmass) := by
      intro i hi
      simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero] at hi
      set wi := blowupPt B n i
      rw [← mul_sub, abs_mul, abs_of_nonneg (radBump_nonneg _ _ _ _)]
      have hwi_mem : wi ∈ Metric.closedBall (0 : Ed d) (5 * L) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hi
      have hd_prod : dist (u, wi) (p, wi) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hup_lt
      have huc_i := hδ_uc (u, wi) ⟨hu, hwi_mem⟩ (p, wi) ⟨hT_sub_f p hp, hwi_mem⟩ hd_prod
      simp only [Real.dist_eq, tr, abs_of_nonneg (norm_nonneg _)] at huc_i
      calc χ wi * |Part3aRieszInv.rieszTrunc H s ‖u - wi‖ - Part3aRieszInv.rieszTrunc H s ‖p - wi‖|
          ≤ 1 * (ε / (6 * Mmass)) := mul_le_mul (radBump_le_one _ _ _ _) huc_i.le (abs_nonneg _) zero_le_one
        _ = ε / (6 * Mmass) := one_mul _
    calc (KAnom d (B.N n) (B.x n))⁻¹ *
          |∑ i ∈ S5, (χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s ‖u - blowupPt B n i‖ -
            χ (blowupPt B n i) * Part3aRieszInv.rieszTrunc H s ‖p - blowupPt B n i‖)|
        ≤ (KAnom d (B.N n) (B.x n))⁻¹ * ∑ _i ∈ S5, (ε / (6 * Mmass)) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_B))
            (inv_nonneg.mpr hKpos.le)
      _ = ((S5.card : ℝ) / KAnom d (B.N n) (B.x n)) * (ε / (6 * Mmass)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ Mmass * (ε / (6 * Mmass)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ε / 6 := by field_simp [hMmass_pos.ne']
  -- Step C: uniform continuity on μ-integral from p to u (error ≤ ε/6)
  have hstepC : |(∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖p - w‖ ∂(blowupMeasure hd B)) -
      ∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂(blowupMeasure hd B)| ≤ ε / 6 := by
    have : (blowupMeasure hd B).Regular := blowupMeasure_regular hd B
    have hint_q : ∀ q : Ed d,
        Integrable (fun w : Ed d => χ w * Part3aRieszInv.rieszTrunc H s ‖q - w‖) (blowupMeasure hd B) := fun q => by
      have hct : Continuous (fun w : Ed d => χ w * Part3aRieszInv.rieszTrunc H s ‖q - w‖) :=
        (continuous_radBump _ _ _).mul (by
          rw [show (fun w : Ed d => Part3aRieszInv.rieszTrunc H s ‖q - w‖) =
              fun w => tr ‖q - w‖ from funext fun w => by simp [tr, abs_of_nonneg (norm_nonneg _)]]
          exact htr_cont.comp (continuous_const.sub continuous_id).norm)
      exact hct.integrable_of_hasCompactSupport
        ((hasCompactSupport_radBump (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith)).mul_right)
    rw [← integral_sub (hint_q p) (hint_q u)]
    have hμ5 := hμ_ball (0 : Ed d) (by linarith : 1 ≤ 5 * L)
    have hμ5_real : (blowupMeasure hd B (Metric.closedBall (0 : Ed d) (5 * L))).toReal ≤ Mmass := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ5
      rw [ENNReal.toReal_ofReal (by positivity)] at h1
      dsimp [Mmass]; linarith [le_max_right (Cp * (5 * L) ^ d) (Cμ * (5 * L) ^ d)]
    have hdom : Integrable ((Metric.closedBall (0 : Ed d) (5 * L)).indicator
        (fun _ : Ed d => ε / (6 * Mmass))) (blowupMeasure hd B) :=
      (integrableOn_const (hs := (lt_of_le_of_lt hμ5 ENNReal.ofReal_lt_top).ne)).integrable_indicator
        measurableSet_closedBall
    calc |∫ w : Ed d, (χ w * Part3aRieszInv.rieszTrunc H s ‖p - w‖ -
            χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖) ∂(blowupMeasure hd B)|
        ≤ ∫ w : Ed d, |χ w * Part3aRieszInv.rieszTrunc H s ‖p - w‖ -
            χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖| ∂(blowupMeasure hd B) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ w : Ed d, (Metric.closedBall (0 : Ed d) (5 * L)).indicator
            (fun _ => ε / (6 * Mmass)) w ∂(blowupMeasure hd B) := by
          refine integral_mono ((hint_q p).sub (hint_q u)).abs hdom fun w => ?_
          by_cases hw : w ∈ Metric.closedBall (0 : Ed d) (5 * L)
          · rw [Set.indicator_of_mem hw, ← mul_sub, abs_mul, abs_of_nonneg (radBump_nonneg _ _ _ _)]
            have hd_prod : dist (p, w) (u, w) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]; exact hup_lt
            have huc_w := hδ_uc (p, w) ⟨hT_sub_f p hp, hw⟩ (u, w) ⟨hu, hw⟩ hd_prod
            simp only [Real.dist_eq, tr, abs_of_nonneg (norm_nonneg _)] at huc_w
            calc χ w * |Part3aRieszInv.rieszTrunc H s ‖p - w‖ - Part3aRieszInv.rieszTrunc H s ‖u - w‖|
                ≤ 1 * (ε / (6 * Mmass)) := mul_le_mul (radBump_le_one _ _ _ _) huc_w.le (abs_nonneg _) zero_le_one
              _ = ε / (6 * Mmass) := one_mul _
          · rw [Set.indicator_of_notMem hw]
            have hgt : 5 * L < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hw
            dsimp only [χ]
            rw [radBump_eq_zero (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith)
              (by rw [sub_zero]; exact hgt.le), zero_mul, zero_mul, sub_self, abs_zero]
      _ = (blowupMeasure hd B (Metric.closedBall (0 : Ed d) (5 * L))).toReal * (ε / (6 * Mmass)) := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]; rfl
      _ ≤ Mmass * (ε / (6 * Mmass)) := mul_le_mul_of_nonneg_right hμ5_real (by positivity)
      _ = ε / 6 := by field_simp [hMmass_pos.ne']
  have hpt_p := hpt_n p hp
  have htri : ∀ a b c e f : ℝ, |a - f| ≤ |a - b| + |b - c| + |c - e| + |e - f| := by
    intro a b c e f
    calc |a - f| = |(a - b) + ((b - c) + ((c - e) + (e - f)))| := by ring_nf
      _ ≤ |a - b| + |(b - c) + ((c - e) + (e - f))| := abs_add_le _ _
      _ ≤ |a - b| + (|b - c| + |(c - e) + (e - f)|) := by gcongr; exact abs_add_le _ _
      _ ≤ |a - b| + (|b - c| + (|c - e| + |e - f|)) := by gcongr; exact abs_add_le _ _
      _ = _ := by ring
  have hcomb := htri
    ((KAnom d (B.N n) (B.x n))⁻¹ * ∑ i : Fin (B.N n), χ (blowupPt B n i) *
      Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h))
    (blowupEmpSum B n (fun w => χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖))
    (blowupEmpSum B n (fun w => χ w * Part3aRieszInv.rieszTrunc H s ‖p - w‖))
    (∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖p - w‖ ∂(blowupMeasure hd B))
    (∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂(blowupMeasure hd B))
  change |(KAnom d (B.N n) (B.x n))⁻¹ * ∑ i : Fin (B.N n), χ (blowupPt B n i) *
      Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h) -
    ∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂(blowupMeasure hd B)| ≤ ε
  linarith [hcomb, hstepA, hstepB, hpt_p, hstepC]

/-- Local `L^1` convergence of the rescaled potential `Fpot` to `F_lim B L` on `ball 0 L` (§3). -/
theorem tendsto_Fpot_L1_ball {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s) {L : ℝ} (hL : 4 ≤ L) :
    IntegrableOn (F_lim hd hs_gt hsd B hL) (Metric.ball (0 : Ed d) L) volume ∧
    Tendsto (fun n => ∫ u in Metric.ball (0 : Ed d) L,
      |Fpot s (B.x n) (by have := B.hN n; omega)
        (stereoS (B.z n) (tangentFrame (B.z n)) (tangentFrame_ortho (B.z n))
          (hAnom d (B.N n) (B.x n)) u) - F_lim hd hs_gt hsd B hL u|)
      (blowupUF : Filter ℕ) (nhds 0) := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨_, hint_near_lim, C_tr_lim, hCtr_lim_pos, htr_lim⟩ :=
    FnearLim_integrable_and_trunc_le hd hs0 hsd B hL
  obtain ⟨⟨Mfar, _, hfar_bd, _⟩, hfar_cont, hfar_unif⟩ := FfarLim_lip_and_uniform hd hs_gt hsd B hL
  obtain ⟨C_tr_n, hCtr_n_pos, htr_n⟩ := Fnear_trunc_error_le hd hs0 hsd
  obtain ⟨Cnr_n, _, hnear_n⟩ := Fnear_integrable_and_integral_le hd hs0 hsd
  have hint_far_lim : IntegrableOn (FfarLim hd hs_gt hsd B hL) (Metric.ball (0 : Ed d) L) volume :=
    (hfar_cont.integrableOn_compact (isCompact_closedBall (0 : Ed d) L)).mono_set
      Metric.ball_subset_closedBall
  have hint_Flim : IntegrableOn (F_lim hd hs_gt hsd B hL) (Metric.ball (0 : Ed d) L) volume :=
    hint_near_lim.add hint_far_lim
  refine ⟨hint_Flim, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose truncation height H > 0 so both finite-n and limit truncation L^1 errors are ≤ ε / 4
  have hexp_neg : -((d : ℝ) - s) / s < 0 := div_neg_of_neg_of_pos (by linarith) hs0
  let Ctot : ℝ := C_tr_n * (5 * L) ^ d + C_tr_lim + 1
  have hCtot_pos : 0 < Ctot := by positivity
  let H : ℝ := (ε / (4 * Ctot)) ^ (-s / ((d : ℝ) - s))
  have hH_pos : 0 < H := by positivity
  have hH_pow : H ^ (-((d : ℝ) - s) / s) = ε / (4 * Ctot) := by
    dsimp [H]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ε / (4 * Ctot))]
    have hexp1 : (-s / ((d : ℝ) - s)) * (-((d : ℝ) - s) / s) = 1 := by
      have hds : (d : ℝ) - s ≠ 0 := by linarith
      field_simp [hs0.ne', hds]
    rw [hexp1, Real.rpow_one]
  let VL : ℝ := volume.real (Metric.ball (0 : Ed d) L)
  have hVL_pos : 0 < VL := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (by linarith)).ne' measure_ball_lt_top.ne
  have hsmall : ∀ᶠ n in atTop, 5 * L * hAnom d (B.N n) (B.x n) ≤ 1 := by
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp B.hh_zero) ((5 * L)⁻¹) (by positivity)
    rw [Filter.eventually_atTop]
    refine ⟨n₀, fun n hn => ?_⟩
    have hlt := hn₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hAnom_pos (by have := B.hN n; omega) (B.x n))] at hlt
    have h5L : 0 < 5 * L := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt h5L
    rw [mul_inv_cancel₀ h5L.ne'] at hmul
    linarith
  have hunif_tr := tendsto_FnearChi_trunc_uniform hd hs0 B hL hH_pos (ε / (8 * VL)) (by positivity)
  have hunif_far := hfar_unif (ε / (8 * VL)) (by positivity)
  filter_upwards [blowupUF_le_atTop hsmall, hunif_tr, hunif_far] with n hsm htr_u hfar_u
  set h := hAnom d (B.N n) (B.x n)
  have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
  have hKpos : 0 < KAnom d (B.N n) (B.x n) :=
    KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n)
  let U := tangentFrame (B.z n)
  have hU := tangentFrame_ortho (B.z n)
  let χ : Ed d → ℝ := radBump (0 : Ed d) (4 * L) (5 * L)
  let Ftr_n : Ed d → ℝ := fun u => (KAnom d (B.N n) (B.x n))⁻¹ *
    ∑ i : Fin (B.N n), χ (blowupPt B n i) *
      Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h)
  let Ftr_lim : Ed d → ℝ := fun u =>
    ∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂(blowupMeasure hd B)
  -- For u ∉ {blowupPt B n i}, FnearChi - Ftr_n ≥ 0 and ≤ the un-cutoff nearIdx(5*L) truncation error
  have hae_ne : ∀ᵐ u ∂(volume.restrict (Metric.ball (0 : Ed d) L)),
      ∀ i : Fin (B.N n), stereo (B.z n) U h u ≠ (B.x n i : Amb d) := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    have hsub : {u : Ed d | ¬ ∀ i : Fin (B.N n), stereo (B.z n) U h u ≠ (B.x n i : Amb d)} ⊆
        ⋃ i : Fin (B.N n), {blowupPt B n i} := by
      intro u hu
      simp only [Set.mem_ofPred_eq, not_forall, not_not] at hu
      obtain ⟨i, hi⟩ := hu
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_singleton_iff.mpr ?_⟩
      unfold blowupPt; rw [← hi, stereoInv_stereo (B.z n) U hU hh u]
    refine le_antisymm ?_ bot_le
    calc volume _ ≤ volume (⋃ i : Fin (B.N n), {blowupPt B n i}) := measure_mono hsub
      _ ≤ ∑ i : Fin (B.N n), volume {blowupPt B n i} := measure_iUnion_fintype_le _ _
      _ = 0 := by simp [Part3aFracOp.volume_singleton_ed (d := d) (by omega)]
  have hsupp_in_near : ∀ i : Fin (B.N n), χ (blowupPt B n i) ≠ 0 →
      i ∈ nearIdx d (B.N n) (B.x n) (B.z n) (5 * L) := by
    intro i hi
    have hnorm_lt : ‖blowupPt B n i‖ < 5 * L := by
      by_contra hge; push Not at hge
      exact hi (radBump_eq_zero (0 : Ed d) (by linarith) (by simpa using hge))
    simp only [nearIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := stereo_dist_center (B.z n) U hU hh (blowupPt B n i)
    have hst_i : stereo (B.z n) U h (blowupPt B n i) = (B.x n i : Amb d) :=
      stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
    rw [hst_i] at h1
    have hbw1 : 1 ≤ stereoWeight h (blowupPt B n i) := one_le_stereoWeight h (blowupPt B n i)
    exact (div_le_iff₀ hh).mp ((h1 ▸ div_le_self (norm_nonneg _) hbw1).trans hnorm_lt.le)
  have herr_n_pt : ∀ᵐ u ∂(volume.restrict (Metric.ball (0 : Ed d) L)),
      |FnearChi B n L u - Ftr_n u| ≤
        (1 / KAnom d (B.N n) (B.x n)) * ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) (5 * L),
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
            min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) := by
    filter_upwards [hae_ne] with u hu
    unfold FnearChi
    dsimp [Ftr_n]
    rw [← mul_sub, ← Finset.sum_sub_distrib, one_div, abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
    have hterm_eq : ∀ i : Fin (B.N n),
        χ (blowupPt B n i) * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) -
          χ (blowupPt B n i) *
            Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h) =
        χ (blowupPt B n i) *
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
            min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) := by
      intro i
      have hpos : 0 < ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h :=
        div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hu i))) hh
      have hpow : (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h) ^ (-s) =
          h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) := by
        rw [Real.div_rpow (norm_nonneg _) hh.le, Real.rpow_neg hh.le, div_inv_eq_mul, mul_comm]
      unfold Part3aRieszInv.rieszTrunc
      simp only [not_le.mpr hpos, ↓reduceIte, hpow]; ring
    have hsum_eq : ∑ i : Fin (B.N n),
        (radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) *
            (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) -
          χ (blowupPt B n i) *
            Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h)) =
        ∑ i : Fin (B.N n), χ (blowupPt B n i) *
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
            min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) :=
      Finset.sum_congr rfl fun i _ => hterm_eq i
    rw [show ∑ i : Fin (B.N n),
        (radBump (0 : Ed d) (4 * L) (5 * L) (blowupPt B n i) *
            ((hAnom d (B.N n) (B.x n)) ^ s *
              ‖stereo (B.z n) (tangentFrame (B.z n)) (hAnom d (B.N n) (B.x n)) u - (B.x n i : Amb d)‖ ^ (-s)) -
          χ (blowupPt B n i) *
            Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h)) =
        ∑ i : Fin (B.N n), χ (blowupPt B n i) *
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
            min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) from hsum_eq]
    have hnn_term : ∀ i : Fin (B.N n),
        0 ≤ χ (blowupPt B n i) *
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
            min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) := fun i =>
      mul_nonneg (radBump_nonneg _ _ _ _) (sub_nonneg.mpr (min_le_right _ _))
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hnn_term i)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hKpos.le)
    have hsum_sub : ∑ i : Fin (B.N n), χ (blowupPt B n i) *
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
            min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) =
        ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) (5 * L), χ (blowupPt B n i) *
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
            min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have h0 : χ (blowupPt B n i) = 0 := by by_contra hne; exact hi (hsupp_in_near i hne)
      rw [h0, zero_mul]
    rw [hsum_sub]
    refine Finset.sum_le_sum fun i _ => ?_
    calc χ (blowupPt B n i) *
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
            min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)))
        ≤ 1 * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
            min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) :=
          mul_le_mul_of_nonneg_right (radBump_le_one _ _ _ _) (sub_nonneg.mpr (min_le_right _ _))
      _ = _ := one_mul _
  -- Integrability of Fpot - F_lim on ball 0 L
  have hFnear_n_int : IntegrableOn (FnearChi B n L) (Metric.ball (0 : Ed d) L) volume := by
    have hnr := (hnear_n (B.N n) (by have := B.hN n; omega) (B.x n) (B.z n) U hU
      (L := L) (R_cut := 5 * L) (by linarith) (by linarith) hsm (by nlinarith)).1
    have hmeas : Measurable (FnearChi B n L) := by
      have hsum_m : Measurable (fun u : Ed d => ∑ i : Fin (B.N n),
          χ (blowupPt B n i) * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) :=
        Finset.measurable_sum Finset.univ fun i _ =>
          measurable_const.mul (measurable_const.mul
            (((stereo_contDiff (B.z n) U h).continuous.sub continuous_const).norm.measurable.pow_const (-s)))
      exact measurable_const.mul hsum_m
    refine hnr.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    have hnn : 0 ≤ FnearChi B n L u := by
      unfold FnearChi
      exact mul_nonneg (inv_nonneg.mpr hKpos.le) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (radBump_nonneg _ _ _ _) (mul_nonneg (Real.rpow_nonneg hh.le _)
          (Real.rpow_nonneg (norm_nonneg _) _)))
    rw [Real.norm_of_nonneg hnn]
    unfold FnearChi Fnear
    have hsum_sub : ∑ i : Fin (B.N n), χ (blowupPt B n i) *
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) =
        ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) (5 * L), χ (blowupPt B n i) *
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have h0 : χ (blowupPt B n i) = 0 := by by_contra hne; exact hi (hsupp_in_near i hne)
      rw [h0, zero_mul]
    rw [hsum_sub]
    calc (KAnom d (B.N n) (B.x n))⁻¹ *
          ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) (5 * L), χ (blowupPt B n i) *
            (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))
        ≤ (KAnom d (B.N n) (B.x n))⁻¹ *
          ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) (5 * L),
            (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.mpr hKpos.le)
          calc χ (blowupPt B n i) * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))
              ≤ 1 * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) :=
                mul_le_mul_of_nonneg_right (radBump_le_one _ _ _ _)
                  (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg (norm_nonneg _) _))
            _ = _ := one_mul _
      _ = h ^ s / KAnom d (B.N n) (B.x n) *
          ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) (5 * L),
            ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) := by
          rw [← Finset.mul_sum]; ring
  have hFfar_n_int : IntegrableOn (FfarChi B n L) (Metric.ball (0 : Ed d) L) volume := by
    have hmeas : Measurable (FfarChi B n L) := by
      have hm1 : Measurable (fun u : Ed d => ∑ i : Fin (B.N n),
          ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) :=
        Finset.measurable_sum Finset.univ fun i _ =>
          (((stereo_contDiff (B.z n) U h).continuous.sub continuous_const).norm.measurable.pow_const (-s))
      have hm2 : Measurable (fun u : Ed d => ∑ i : Fin (B.N n),
          χ (blowupPt B n i) * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) :=
        Finset.measurable_sum Finset.univ fun i _ =>
          measurable_const.mul (measurable_const.mul
            (((stereo_contDiff (B.z n) U h).continuous.sub continuous_const).norm.measurable.pow_const (-s)))
      exact ((measurable_const.mul (hm1.sub measurable_const)).div_const _).sub (measurable_const.mul hm2)
    refine (integrableOn_const (C := Mfar + ε / (8 * VL)) measure_ball_lt_top.ne).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    have hu_cl := Metric.ball_subset_closedBall hu
    rw [Real.norm_eq_abs]
    have h1 := hfar_u u hu_cl
    have h2 := hfar_bd u hu_cl
    have htri : |FfarChi B n L u| ≤ |FfarChi B n L u - FfarLim hd hs_gt hsd B hL u| +
        |FfarLim hd hs_gt hsd B hL u| := by
      calc |FfarChi B n L u| = |(FfarChi B n L u - FfarLim hd hs_gt hsd B hL u) +
              FfarLim hd hs_gt hsd B hL u| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  have hFpot_eq : ∀ u : Ed d,
      Fpot s (B.x n) (by have := B.hN n; omega) (stereoS (B.z n) U hU h u) =
        FnearChi B n L u + FfarChi B n L u := fun u => by unfold FfarChi; ring
  have hFtr_n_int : IntegrableOn Ftr_n (Metric.ball (0 : Ed d) L) volume := by
    have hterm_ct : ∀ i : Fin (B.N n), Continuous (fun u : Ed d => χ (blowupPt B n i) *
        Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h)) := fun i => by
      have htr_ct : Continuous (fun u : Ed d => Part3aRieszInv.rieszTrunc H s
          (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h)) := by
        have heq : (fun u : Ed d => Part3aRieszInv.rieszTrunc H s
            (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h)) =
            (fun r : ℝ => Part3aRieszInv.rieszTrunc H s |r|) ∘
              (fun u : Ed d => ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h) :=
          funext fun u => by simp [abs_of_nonneg (div_nonneg (norm_nonneg _) hh.le)]
        rw [heq]
        exact (Part3aRieszInv.continuous_rieszTrunc hH_pos hs0).comp
          (((stereo_contDiff (B.z n) U h).continuous.sub continuous_const).norm.div_const h)
      exact continuous_const.mul htr_ct
    have hsum_ct : Continuous (fun u : Ed d => ∑ i : Fin (B.N n), χ (blowupPt B n i) *
        Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h)) := by
      classical
      refine Finset.induction_on (Finset.univ : Finset (Fin (B.N n)))
        (by simpa using continuous_const) fun a t ha ih => ?_
      have : (fun u : Ed d => ∑ i ∈ insert a t, χ (blowupPt B n i) *
          Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h)) =
          fun u => (χ (blowupPt B n a) *
            Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n a : Amb d)‖ / h)) +
          ∑ i ∈ t, χ (blowupPt B n i) *
            Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ / h) := by
        ext u; exact Finset.sum_insert ha
      rw [this]; exact (hterm_ct a).add ih
    have hct : Continuous Ftr_n := continuous_const.mul hsum_ct
    exact (hct.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Ed d) L)).mono_set
      Metric.ball_subset_closedBall
  have hFtr_lim_int : IntegrableOn Ftr_lim (Metric.ball (0 : Ed d) L) volume := by
    have hmeas : AEStronglyMeasurable Ftr_lim (volume.restrict (Metric.ball (0 : Ed d) L)) := by
      have : (blowupMeasure hd B).Regular := blowupMeasure_regular hd B
      have hct : Continuous Ftr_lim := by
        obtain ⟨Cμ, _, hμ_ball⟩ := blowupMeasure_closedBall_le hd B
        have hμ5 := hμ_ball (0 : Ed d) (by linarith : 1 ≤ 5 * L)
        refine continuous_of_dominated
          (bound := fun w : Ed d => (Metric.closedBall (0 : Ed d) (5 * L)).indicator (fun _ => H) w)
          (fun u => by
            have h2 : Continuous (fun w : Ed d => Part3aRieszInv.rieszTrunc H s ‖u - w‖) := by
              have heq : (fun w : Ed d => Part3aRieszInv.rieszTrunc H s ‖u - w‖) =
                  (fun r : ℝ => Part3aRieszInv.rieszTrunc H s |r|) ∘ (fun w : Ed d => ‖u - w‖) :=
                funext fun w => by simp [abs_of_nonneg (norm_nonneg _)]
              rw [heq]
              exact (Part3aRieszInv.continuous_rieszTrunc hH_pos hs0).comp (continuous_const.sub continuous_id).norm
            exact ((continuous_radBump _ _ _).mul h2).aestronglyMeasurable)
          (fun u => ae_of_all _ fun w => ?_)
          ((integrableOn_const (hs := (lt_of_le_of_lt hμ5 ENNReal.ofReal_lt_top).ne)).integrable_indicator
            measurableSet_closedBall)
          (ae_of_all _ fun w => by
            have h2 : Continuous (fun u : Ed d => Part3aRieszInv.rieszTrunc H s ‖u - w‖) := by
              have heq : (fun u : Ed d => Part3aRieszInv.rieszTrunc H s ‖u - w‖) =
                  (fun r : ℝ => Part3aRieszInv.rieszTrunc H s |r|) ∘ (fun u : Ed d => ‖u - w‖) :=
                funext fun u => by simp [abs_of_nonneg (norm_nonneg _)]
              rw [heq]
              exact (Part3aRieszInv.continuous_rieszTrunc hH_pos hs0).comp (continuous_id.sub continuous_const).norm
            exact continuous_const.mul h2)
        have htr_nn_uw : 0 ≤ Part3aRieszInv.rieszTrunc H s ‖u - w‖ := by
          unfold Part3aRieszInv.rieszTrunc
          split_ifs
          · exact hH_pos.le
          · exact le_min hH_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
        have hnn : 0 ≤ χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ :=
          mul_nonneg (radBump_nonneg _ _ _ _) htr_nn_uw
        rw [Real.norm_of_nonneg hnn]
        by_cases hw : w ∈ Metric.closedBall (0 : Ed d) (5 * L)
        · rw [Set.indicator_of_mem hw]
          have hleH : Part3aRieszInv.rieszTrunc H s ‖u - w‖ ≤ H := by
            unfold Part3aRieszInv.rieszTrunc
            split_ifs
            · exact le_rfl
            · exact min_le_left _ _
          have h1 : χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ≤ 1 * H :=
            mul_le_mul (radBump_le_one _ _ _ _) hleH htr_nn_uw zero_le_one
          linarith
        · rw [Set.indicator_of_notMem hw]
          have hgt : 5 * L < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hw
          dsimp only [χ]
          rw [radBump_eq_zero (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith)
            (by rw [sub_zero]; exact hgt.le), zero_mul]
      exact hct.aestronglyMeasurable
    exact (hFtr_n_int.add (integrableOn_const (C := ε / (8 * VL)) measure_ball_lt_top.ne)).mono' hmeas (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
      have h1 : |Ftr_n u - Ftr_lim u| ≤ ε / (8 * VL) := htr_u u (Metric.ball_subset_closedBall hu)
      have hnn_n : 0 ≤ Ftr_n u := by
        refine mul_nonneg (inv_nonneg.mpr hKpos.le) (Finset.sum_nonneg fun i _ =>
          mul_nonneg (radBump_nonneg _ _ _ _) ?_)
        unfold Part3aRieszInv.rieszTrunc
        split_ifs
        · exact hH_pos.le
        · exact le_min hH_pos.le (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hh.le) _)
      have hnn_l : 0 ≤ Ftr_lim u := integral_nonneg fun w => by
        refine mul_nonneg (radBump_nonneg _ _ _ _) ?_
        unfold Part3aRieszInv.rieszTrunc
        split_ifs
        · exact hH_pos.le
        · exact le_min hH_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
      rw [Real.norm_of_nonneg hnn_l]
      dsimp only [Pi.add_apply]
      linarith [(abs_le.mp h1).1])
  -- Bound the 4-way split integral
  have h1_int : ∫ u in Metric.ball (0 : Ed d) L, |FnearChi B n L u - Ftr_n u| ≤
      C_tr_n * (5 * L) ^ d * H ^ (-((d : ℝ) - s) / s) := by
    have htr_n_bd := htr_n (B.N n) (by have := B.hN n; omega) (B.x n) (B.z n) U hU
      (L := L) (R_cut := 5 * L) (by linarith) (by linarith) hsm (by nlinarith) hH_pos
    have hdom_int : IntegrableOn (fun u : Ed d =>
        (1 / KAnom d (B.N n) (B.x n)) * ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) (5 * L),
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
            min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))))
        (Metric.ball (0 : Ed d) L) volume := by
      have hnr := (hnear_n (B.N n) (by have := B.hN n; omega) (B.x n) (B.z n) U hU
        (L := L) (R_cut := 5 * L) (by linarith) (by linarith) hsm (by nlinarith)).1
      have hmeas : Measurable (fun u : Ed d =>
          (1 / KAnom d (B.N n) (B.x n)) * ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) (5 * L),
            (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
              min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)))) := by
        have hsum_m : Measurable (fun u : Ed d =>
            ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) (5 * L),
              (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
                min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)))) :=
          Finset.measurable_sum (nearIdx d (B.N n) (B.x n) (B.z n) (5 * L)) fun i _ => by
            have hm : Measurable (fun u : Ed d => h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) :=
              measurable_const.mul (((stereo_contDiff (B.z n) U h).continuous.sub continuous_const).norm.measurable.pow_const (-s))
            exact hm.sub (measurable_const.min hm)
        exact measurable_const.mul hsum_m
      refine hnr.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun u => ?_)
      have hnn : 0 ≤ (1 / KAnom d (B.N n) (B.x n)) * ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) (5 * L),
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
            min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (min_le_right _ _))
      rw [Real.norm_of_nonneg hnn]
      unfold Fnear
      calc (1 / KAnom d (B.N n) (B.x n)) * ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) (5 * L),
            (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) -
              min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)))
          ≤ (1 / KAnom d (B.N n) (B.x n)) * ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) (5 * L),
              (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) := by
            gcongr with i _
            have : 0 ≤ min H (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) :=
              le_min hH_pos.le (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg (norm_nonneg _) _))
            linarith
        _ = h ^ s / KAnom d (B.N n) (B.x n) *
              ∑ i ∈ nearIdx d (B.N n) (B.x n) (B.z n) (5 * L),
                ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) := by
            rw [← Finset.mul_sum]; ring
    exact (integral_mono_ae (hFnear_n_int.sub hFtr_n_int).abs hdom_int herr_n_pt).trans htr_n_bd
  have h2_int : ∫ u in Metric.ball (0 : Ed d) L, |Ftr_n u - Ftr_lim u| ≤ ε / 8 := by
    calc ∫ u in Metric.ball (0 : Ed d) L, |Ftr_n u - Ftr_lim u|
        ≤ ∫ _u in Metric.ball (0 : Ed d) L, (ε / (8 * VL)) :=
          setIntegral_mono_on (hFtr_n_int.sub hFtr_lim_int).abs
            (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
            (fun u hu => htr_u u (Metric.ball_subset_closedBall hu))
      _ = VL * (ε / (8 * VL)) := by rw [setIntegral_const, smul_eq_mul]
      _ = ε / 8 := by field_simp [hVL_pos.ne']
  have h3_int : ∫ u in Metric.ball (0 : Ed d) L, |(FnearLimENN hd B L u).toReal - Ftr_lim u| ≤
      C_tr_lim * H ^ (-((d : ℝ) - s) / s) := htr_lim H hH_pos
  have h4_int : ∫ u in Metric.ball (0 : Ed d) L,
      |FfarChi B n L u - FfarLim hd hs_gt hsd B hL u| ≤ ε / 8 := by
    calc ∫ u in Metric.ball (0 : Ed d) L, |FfarChi B n L u - FfarLim hd hs_gt hsd B hL u|
        ≤ ∫ _u in Metric.ball (0 : Ed d) L, (ε / (8 * VL)) :=
          setIntegral_mono_on (hFfar_n_int.sub hint_far_lim).abs
            (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
            (fun u hu => hfar_u u (Metric.ball_subset_closedBall hu))
      _ = VL * (ε / (8 * VL)) := by rw [setIntegral_const, smul_eq_mul]
      _ = ε / 8 := by field_simp [hVL_pos.ne']
  have htot_pt : ∀ u : Ed d,
      |Fpot s (B.x n) (by have := B.hN n; omega) (stereoS (B.z n) U hU h u) -
          F_lim hd hs_gt hsd B hL u| ≤
        (|FnearChi B n L u - Ftr_n u| + |Ftr_n u - Ftr_lim u|) +
          (|(FnearLimENN hd B L u).toReal - Ftr_lim u| +
            |FfarChi B n L u - FfarLim hd hs_gt hsd B hL u|) := by
    intro u
    rw [hFpot_eq u]; unfold F_lim
    have heq : (FnearChi B n L u + FfarChi B n L u) -
        ((FnearLimENN hd B L u).toReal + FfarLim hd hs_gt hsd B hL u) =
        ((FnearChi B n L u - Ftr_n u) + (Ftr_n u - Ftr_lim u)) +
          ((Ftr_lim u - (FnearLimENN hd B L u).toReal) +
            (FfarChi B n L u - FfarLim hd hs_gt hsd B hL u)) := by ring
    rw [heq]
    calc |((FnearChi B n L u - Ftr_n u) + (Ftr_n u - Ftr_lim u)) +
            ((Ftr_lim u - (FnearLimENN hd B L u).toReal) +
              (FfarChi B n L u - FfarLim hd hs_gt hsd B hL u))|
        ≤ |(FnearChi B n L u - Ftr_n u) + (Ftr_n u - Ftr_lim u)| +
            |(Ftr_lim u - (FnearLimENN hd B L u).toReal) +
              (FfarChi B n L u - FfarLim hd hs_gt hsd B hL u)| := abs_add_le _ _
      _ ≤ (|FnearChi B n L u - Ftr_n u| + |Ftr_n u - Ftr_lim u|) +
            (|Ftr_lim u - (FnearLimENN hd B L u).toReal| +
              |FfarChi B n L u - FfarLim hd hs_gt hsd B hL u|) :=
          (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ = _ := by rw [abs_sub_comm (Ftr_lim u)]
  have hFpot_int : IntegrableOn (fun u =>
      Fpot s (B.x n) (by have := B.hN n; omega) (stereoS (B.z n) U hU h u))
      (Metric.ball (0 : Ed d) L) volume :=
    (hFnear_n_int.add hFfar_n_int).congr (ae_of_all _ fun u => (hFpot_eq u).symm)
  have hdist_le : ∫ u in Metric.ball (0 : Ed d) L,
      |Fpot s (B.x n) (by have := B.hN n; omega) (stereoS (B.z n) U hU h u) -
        F_lim hd hs_gt hsd B hL u| ≤
      (C_tr_n * (5 * L) ^ d + C_tr_lim) * H ^ (-((d : ℝ) - s) / s) + ε / 4 := by
    have h1a : IntegrableOn (fun u => |FnearChi B n L u - Ftr_n u|) (Metric.ball (0 : Ed d) L) volume :=
      (hFnear_n_int.sub hFtr_n_int).abs
    have h2a : IntegrableOn (fun u => |Ftr_n u - Ftr_lim u|) (Metric.ball (0 : Ed d) L) volume :=
      (hFtr_n_int.sub hFtr_lim_int).abs
    have h3a : IntegrableOn (fun u => |(FnearLimENN hd B L u).toReal - Ftr_lim u|) (Metric.ball (0 : Ed d) L) volume :=
      (hint_near_lim.sub hFtr_lim_int).abs
    have h4a : IntegrableOn (fun u => |FfarChi B n L u - FfarLim hd hs_gt hsd B hL u|) (Metric.ball (0 : Ed d) L) volume :=
      (hFfar_n_int.sub hint_far_lim).abs
    have hmono : ∫ u in Metric.ball (0 : Ed d) L,
        |Fpot s (B.x n) (by have := B.hN n; omega) (stereoS (B.z n) U hU h u) -
          F_lim hd hs_gt hsd B hL u| ≤
        ∫ u in Metric.ball (0 : Ed d) L,
          ((|FnearChi B n L u - Ftr_n u| + |Ftr_n u - Ftr_lim u|) +
            (|(FnearLimENN hd B L u).toReal - Ftr_lim u| +
              |FfarChi B n L u - FfarLim hd hs_gt hsd B hL u|)) :=
      setIntegral_mono_on (hFpot_int.sub hint_Flim).abs ((h1a.add h2a).add (h3a.add h4a))
        measurableSet_ball (fun u _ => htot_pt u)
    have h12 := integral_add h1a h2a
    have h34 := integral_add h3a h4a
    have h1234 := integral_add (h1a.add h2a) (h3a.add h4a)
    dsimp only [Pi.add_apply] at h12 h34 h1234
    linarith [hmono, h12, h34, h1234, h1_int, h2_int, h3_int, h4_int]
  have htr_tot : (C_tr_n * (5 * L) ^ d + C_tr_lim) * H ^ (-((d : ℝ) - s) / s) < ε / 4 := by
    rw [hH_pow]
    have hlt : C_tr_n * (5 * L) ^ d + C_tr_lim < Ctot := by dsimp [Ctot]; linarith
    calc (C_tr_n * (5 * L) ^ d + C_tr_lim) * (ε / (4 * Ctot))
        < Ctot * (ε / (4 * Ctot)) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = ε / 4 := by field_simp [hCtot_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _)]
  linarith

/-- Pointwise consistency of `F_lim` across nested windows `4 ≤ L₁ ≤ L₂` (§3):
on `closedBall 0 L₁`, the difference between the two near-field cutoffs is continuous and compactly
supported away from `u`, so it transfers exactly to `FfarLim`. -/
theorem F_lim_consistent {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s)
    {L₁ L₂ : ℝ} (hL₁ : 4 ≤ L₁) (hL₁₂ : L₁ ≤ L₂) {u : Ed d}
    (hu : u ∈ Metric.closedBall (0 : Ed d) L₁) :
    (FnearLimENN hd B L₁ u ≠ ⊤ ↔ FnearLimENN hd B L₂ u ≠ ⊤) ∧
    (FnearLimENN hd B L₁ u ≠ ⊤ →
      F_lim hd hs_gt hsd B hL₁ u = F_lim hd hs_gt hsd B (le_trans hL₁ hL₁₂) u) := by
  have : (blowupMeasure hd B).Regular := blowupMeasure_regular hd B
  have hL₂ : 4 ≤ L₂ := le_trans hL₁ hL₁₂
  have hu₂ : u ∈ Metric.closedBall (0 : Ed d) L₂ := Metric.closedBall_subset_closedBall hL₁₂ hu
  have hu_norm : ‖u‖ ≤ L₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let χ₁ : Ed d → ℝ := radBump (0 : Ed d) (4 * L₁) (5 * L₁)
  let χ₂ : Ed d → ℝ := radBump (0 : Ed d) (4 * L₂) (5 * L₂)
  -- χ₁ ≤ χ₂ everywhere
  have hχ_le : ∀ w : Ed d, χ₁ w ≤ χ₂ w := by
    intro w
    by_cases hw : ‖w‖ ≤ 4 * L₁
    · dsimp only [χ₁, χ₂]
      rw [radBump_eq_one (0 : Ed d) (r₁ := 4 * L₁) (r₂ := 5 * L₁) (by linarith) (by rw [sub_zero]; exact hw),
        radBump_eq_one (0 : Ed d) (r₁ := 4 * L₂) (r₂ := 5 * L₂) (by linarith) (by rw [sub_zero]; linarith)]
    · by_cases hw5 : 5 * L₁ ≤ ‖w‖
      · dsimp only [χ₁, χ₂]
        rw [radBump_eq_zero (0 : Ed d) (r₁ := 4 * L₁) (r₂ := 5 * L₁) (by linarith) (by rw [sub_zero]; exact hw5)]
        exact radBump_nonneg _ _ _ _
      · push Not at hw hw5
        unfold χ₁ χ₂ radBump
        simp only [sub_zero]
        refine max_le_max_left 0 (min_le_min_left 1 ?_)
        have h1 : (5 * L₁ - ‖w‖) / (5 * L₁ - 4 * L₁) = 5 - ‖w‖ / L₁ := by field_simp [show L₁ ≠ 0 by linarith]; ring
        have h2 : (5 * L₂ - ‖w‖) / (5 * L₂ - 4 * L₂) = 5 - ‖w‖ / L₂ := by field_simp [show L₂ ≠ 0 by linarith]; ring
        rw [h1, h2]
        have : ‖w‖ / L₂ ≤ ‖w‖ / L₁ := div_le_div_of_nonneg_left (norm_nonneg w) (by linarith) hL₁₂
        linarith
  -- Continuous compactly supported annulus kernel g(w) = (χ₂ w - χ₁ w) * ‖u - w‖^(-s)
  let g_fun : Ed d → ℝ := fun w => (χ₂ w - χ₁ w) * ‖u - w‖ ^ (-s)
  have hg_dist : ∀ w : Ed d, χ₂ w - χ₁ w ≠ 0 → 3 * L₁ ≤ ‖u - w‖ := by
    intro w hw
    have hw_gt : 4 * L₁ < ‖w‖ := by
      by_contra hle; push Not at hle
      have h1 := radBump_eq_one (0 : Ed d) (r₁ := 4 * L₁) (r₂ := 5 * L₁) (by linarith) (by rw [sub_zero]; exact hle)
      have h2 := radBump_eq_one (0 : Ed d) (r₁ := 4 * L₂) (r₂ := 5 * L₂) (by linarith) (by rw [sub_zero]; linarith)
      exact hw (by dsimp [χ₁, χ₂]; linarith)
    have htri : ‖w‖ ≤ ‖w - u‖ + ‖u‖ := by
      have := norm_add_le (w - u) u; simpa using this
    rw [norm_sub_rev] at htri; linarith
  have hg_cont : Continuous g_fun := by
    have heq : g_fun = fun w => (χ₂ w - χ₁ w) * (max ‖u - w‖ (3 * L₁)) ^ (-s) := by
      ext w
      by_cases hw : χ₂ w - χ₁ w = 0
      · simp [g_fun, hw]
      · simp [g_fun, max_eq_left (hg_dist w hw)]
    rw [heq]
    exact ((continuous_radBump _ _ _).sub (continuous_radBump _ _ _)).mul
      (((continuous_const.sub continuous_id).norm.max continuous_const).rpow_const fun w =>
        Or.inl (lt_of_lt_of_le (by linarith) (le_max_right _ _)).ne')
  have hg_csupp : HasCompactSupport g_fun :=
    ((hasCompactSupport_radBump (0 : Ed d) (r₁ := 4 * L₂) (r₂ := 5 * L₂) (by linarith)).sub
      (hasCompactSupport_radBump (0 : Ed d) (r₁ := 4 * L₁) (r₂ := 5 * L₁) (by linarith))).mul_right
  let gCc : C_c(Ed d, ℝ) := ⟨⟨g_fun, hg_cont⟩, hg_csupp⟩
  have hg_nn : ∀ w : Ed d, 0 ≤ g_fun w := fun w =>
    mul_nonneg (sub_nonneg.mpr (hχ_le w)) (Real.rpow_nonneg (norm_nonneg _) _)
  -- FnearLimENN L₂ u = FnearLimENN L₁ u + ENNReal.ofReal (∫ w, g_fun w ∂μ)
  have henn_add : FnearLimENN hd B L₂ u =
      FnearLimENN hd B L₁ u + ENNReal.ofReal (∫ w : Ed d, g_fun w ∂(blowupMeasure hd B)) := by
    have hg_int : Integrable g_fun (blowupMeasure hd B) := hg_cont.integrable_of_hasCompactSupport hg_csupp
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
    unfold FnearLimENN
    have hmeas_chi1 : Measurable (fun w : Ed d =>
        ENNReal.ofReal (radBump (0 : Ed d) (4 * L₁) (5 * L₁) w) * (ENNReal.ofReal ‖u - w‖) ^ (-s)) :=
      (ENNReal.measurable_ofReal.comp (continuous_radBump _ _ _).measurable).mul
        ((ENNReal.measurable_ofReal.comp (continuous_const.sub continuous_id).norm.measurable).pow_const (-s))
    rw [← lintegral_add_left hmeas_chi1]
    refine lintegral_congr fun w => ?_
    by_cases hw : χ₂ w - χ₁ w = 0
    · have heqχ : χ₂ w = χ₁ w := by linarith
      simp [g_fun, heqχ, χ₁, χ₂]
    · have hpos : 0 < ‖u - w‖ := lt_of_lt_of_le (by linarith) (hg_dist w hw)
      rw [show g_fun w = (χ₂ w - χ₁ w) * ‖u - w‖ ^ (-s) from rfl,
        ENNReal.ofReal_mul (sub_nonneg.mpr (hχ_le w)),
        ← ENNReal.ofReal_rpow_of_pos hpos, ← add_mul,
        ← ENNReal.ofReal_add (radBump_nonneg _ _ _ _) (sub_nonneg.mpr (hχ_le w))]
      congr 2; dsimp [χ₁, χ₂]; ring
  -- Also FfarLim L₁ u - FfarLim L₂ u = ∫ w, g_fun w ∂μ (since FfarChi L₁ - FfarChi L₂ = FnearChi L₂ - FnearChi L₁ → ∫ g_fun)
  have hfar_diff : FfarLim hd hs_gt hsd B hL₁ u - FfarLim hd hs_gt hsd B hL₂ u =
      ∫ w : Ed d, g_fun w ∂(blowupMeasure hd B) := by
    have ht_lhs := (tendsto_FfarChi_pt hd hs_gt hsd B hL₁ hu).sub
      (tendsto_FfarChi_pt hd hs_gt hsd B hL₂ hu₂)
    have ht_g := tendsto_blowupEmpSum hd B gCc
    -- Show FfarChi B n L₁ u - FfarChi B n L₂ u - blowupEmpSum B n gCc → 0 along atTop
    have hdiff_zero : Tendsto (fun n =>
        (FfarChi B n L₁ u - FfarChi B n L₂ u) - blowupEmpSum B n gCc) atTop (nhds 0) := by
      obtain ⟨Cp, hCp, hball⟩ := blowupPt_card_ball_le hd B
      rw [Metric.tendsto_nhds]
      intro ε hε
      let B_g : ℝ := Cp * (5 * L₂) ^ d * (3 * L₁) ^ (-s) + 1
      have hbw_ev : ∀ᶠ n in atTop,
          ((1 + (hAnom d (B.N n) (B.x n)) ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1) * B_g < ε := by
        have ht : Tendsto (fun t : ℝ => ((1 + t ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1) * B_g)
            (nhds 0) (nhds 0) := by
          have hc : Continuous (fun t : ℝ => ((1 + t ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1) * B_g) :=
            (((continuous_const.add ((continuous_id.pow 2).mul continuous_const |>.div_const 4)).rpow_const
              fun t => Or.inl (by positivity : 1 + t ^ 2 * (5 * L₂) ^ 2 / 4 ≠ 0)).sub continuous_const).mul
              continuous_const
          simpa using hc.tendsto 0
        exact ((Metric.tendsto_nhds.mp (ht.comp B.hh_zero)) ε hε).mono fun n hn => by
          rw [Real.dist_eq, sub_zero] at hn; exact (le_abs_self _).trans_lt hn
      filter_upwards [hball 0 (by linarith : 1 ≤ 5 * L₂), hbw_ev] with n hcard_n hbw_n
      set h := hAnom d (B.N n) (B.x n)
      have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
      have hKpos : 0 < KAnom d (B.N n) (B.x n) :=
        KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n)
      let U := tangentFrame (B.z n)
      have hU := tangentFrame_ortho (B.z n)
      have hrew : FfarChi B n L₁ u - FfarChi B n L₂ u = FnearChi B n L₂ u - FnearChi B n L₁ u := by
        unfold FfarChi; ring
      rw [hrew, Real.dist_eq, sub_zero]
      unfold FnearChi blowupEmpSum
      rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
      let S5 := Finset.univ.filter (fun i : Fin (B.N n) => ‖blowupPt B n i - 0‖ ≤ 5 * L₂)
      have hsub : ∑ i : Fin (B.N n),
          ((χ₂ (blowupPt B n i) * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) -
            χ₁ (blowupPt B n i) * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) -
            gCc (blowupPt B n i)) =
          ∑ i ∈ S5,
          ((χ₂ (blowupPt B n i) * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) -
            χ₁ (blowupPt B n i) * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) -
            gCc (blowupPt B n i)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero, not_le] at hi
        have h2 : χ₂ (blowupPt B n i) = 0 :=
          radBump_eq_zero (0 : Ed d) (r₁ := 4 * L₂) (r₂ := 5 * L₂) (by linarith) (by rw [sub_zero]; exact hi.le)
        have h1 : χ₁ (blowupPt B n i) = 0 :=
          radBump_eq_zero (0 : Ed d) (r₁ := 4 * L₁) (r₂ := 5 * L₁) (by linarith) (by rw [sub_zero]; linarith)
        change (χ₂ (blowupPt B n i) * _ - χ₁ (blowupPt B n i) * _) - g_fun (blowupPt B n i) = 0
        simp [g_fun, h1, h2]
      rw [hsub]
      have hterm : ∀ i ∈ S5,
          |(χ₂ (blowupPt B n i) * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) -
            χ₁ (blowupPt B n i) * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) -
            gCc (blowupPt B n i)| ≤
          ((1 + h ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1) * (3 * L₁) ^ (-s) := by
        intro i hi
        simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero] at hi
        set wi := blowupPt B n i
        change |(χ₂ wi * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) -
          χ₁ wi * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))) -
          (χ₂ wi - χ₁ wi) * ‖u - wi‖ ^ (-s)| ≤ _
        by_cases h0 : χ₂ wi - χ₁ wi = 0
        · have heq : χ₂ wi = χ₁ wi := by linarith
          simp only [heq, sub_self, zero_mul, abs_zero]
          exact mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hs0.le))
            (Real.rpow_nonneg (by positivity) _)
        · have hdist_ge : 3 * L₁ ≤ ‖u - wi‖ := hg_dist wi h0
          have hch := stereo_chord_dist (B.z n) U hU hh u wi
          have hst_i : stereo (B.z n) U h wi = (B.x n i : Amb d) :=
            stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
          rw [hst_i] at hch
          have hst_eq : h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) =
              (stereoWeight h u * stereoWeight h wi) ^ s * ‖u - wi‖ ^ (-s) := by
            have hd' : ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ =
                h * ‖u - wi‖ / (stereoWeight h u * stereoWeight h wi) := by
              have h1 := (div_eq_iff hh.ne').mp hch
              rw [h1]; ring
            rw [hd', Real.div_rpow (mul_nonneg hh.le (norm_nonneg _))
                (mul_pos (stereoWeight_pos h u) (stereoWeight_pos h wi)).le,
              Real.mul_rpow hh.le (norm_nonneg _),
              Real.rpow_neg (mul_pos (stereoWeight_pos h u) (stereoWeight_pos h wi)).le,
              div_inv_eq_mul]
            have hc : h ^ s * h ^ (-s) = 1 := by
              rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
            calc h ^ s * (h ^ (-s) * ‖u - wi‖ ^ (-s) * (stereoWeight h u * stereoWeight h wi) ^ s)
                = (h ^ s * h ^ (-s)) * ((stereoWeight h u * stereoWeight h wi) ^ s * ‖u - wi‖ ^ (-s)) := by ring
              _ = _ := by rw [hc, one_mul]
          rw [hst_eq]
          have hfac : (χ₂ wi * ((stereoWeight h u * stereoWeight h wi) ^ s * ‖u - wi‖ ^ (-s)) -
              χ₁ wi * ((stereoWeight h u * stereoWeight h wi) ^ s * ‖u - wi‖ ^ (-s))) -
              (χ₂ wi - χ₁ wi) * ‖u - wi‖ ^ (-s) =
              (χ₂ wi - χ₁ wi) * ((stereoWeight h u * stereoWeight h wi) ^ s - 1) * ‖u - wi‖ ^ (-s) := by ring
          rw [hfac]
          have hbw_u : stereoWeight h u ≤ Real.sqrt (1 + h ^ 2 * (5 * L₂) ^ 2 / 4) := by
            unfold stereoWeight
            have hu_sq : ‖u‖ ^ 2 ≤ (5 * L₂) ^ 2 := by nlinarith [norm_nonneg u]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h])
          have hbw_w : stereoWeight h wi ≤ Real.sqrt (1 + h ^ 2 * (5 * L₂) ^ 2 / 4) := by
            unfold stereoWeight
            have hwi_sq : ‖wi‖ ^ 2 ≤ (5 * L₂) ^ 2 := by nlinarith [norm_nonneg wi]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h])
          have hprod_ge1 : 1 ≤ (stereoWeight h u * stereoWeight h wi) ^ s :=
            Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (one_le_stereoWeight h u) (one_le_stereoWeight h wi)) hs0.le
          have hprod_le : (stereoWeight h u * stereoWeight h wi) ^ s ≤
              (1 + h ^ 2 * (5 * L₂) ^ 2 / 4) ^ s := by
            have hmul : stereoWeight h u * stereoWeight h wi ≤ 1 + h ^ 2 * (5 * L₂) ^ 2 / 4 := by
              calc stereoWeight h u * stereoWeight h wi
                  ≤ Real.sqrt (1 + h ^ 2 * (5 * L₂) ^ 2 / 4) * Real.sqrt (1 + h ^ 2 * (5 * L₂) ^ 2 / 4) :=
                    mul_le_mul hbw_u hbw_w (stereoWeight_pos h wi).le (Real.sqrt_nonneg _)
                _ = 1 + h ^ 2 * (5 * L₂) ^ 2 / 4 := Real.mul_self_sqrt (by positivity)
            exact Real.rpow_le_rpow (mul_pos (stereoWeight_pos h u) (stereoWeight_pos h wi)).le hmul hs0.le
          have hχ_diff_le1 : χ₂ wi - χ₁ wi ≤ 1 := by
            linarith [radBump_le_one (0 : Ed d) (4 * L₂) (5 * L₂) wi,
              radBump_nonneg (0 : Ed d) (4 * L₁) (5 * L₁) wi]
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hχ_le wi)) (sub_nonneg.mpr hprod_ge1))
            (Real.rpow_nonneg (norm_nonneg _) _))]
          calc (χ₂ wi - χ₁ wi) * ((stereoWeight h u * stereoWeight h wi) ^ s - 1) * ‖u - wi‖ ^ (-s)
              ≤ 1 * ((1 + h ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1) * (3 * L₁) ^ (-s) := by
                have h1 : (χ₂ wi - χ₁ wi) * ((stereoWeight h u * stereoWeight h wi) ^ s - 1) ≤
                    1 * ((1 + h ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1) :=
                  mul_le_mul hχ_diff_le1 (by linarith) (sub_nonneg.mpr hprod_ge1) zero_le_one
                exact mul_le_mul h1 (Real.rpow_le_rpow_of_nonpos (by linarith) hdist_ge (by linarith))
                  (Real.rpow_nonneg (norm_nonneg _) _) (by linarith)
            _ = _ := by rw [one_mul]
      have hfac_nn : 0 ≤ ((1 + h ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1) * (3 * L₁) ^ (-s) :=
        mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow
          (by have hnn : 0 ≤ h ^ 2 * (5 * L₂) ^ 2 / 4 := by positivity
              linarith) hs0.le))
          (Real.rpow_nonneg (by linarith) _)
      have hcard_div : (S5.card : ℝ) / KAnom d (B.N n) (B.x n) ≤ Cp * (5 * L₂) ^ d := by
        rw [div_le_iff₀ hKpos]
        calc (S5.card : ℝ) ≤ Cp * KAnom d (B.N n) (B.x n) * (5 * L₂) ^ d := hcard_n
          _ = Cp * (5 * L₂) ^ d * KAnom d (B.N n) (B.x n) := by ring
      calc (KAnom d (B.N n) (B.x n))⁻¹ * |∑ i ∈ S5, _|
          ≤ (KAnom d (B.N n) (B.x n))⁻¹ *
              ∑ _i ∈ S5, (((1 + h ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1) * (3 * L₁) ^ (-s)) :=
            mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm))
              (inv_nonneg.mpr hKpos.le)
        _ = ((S5.card : ℝ) / KAnom d (B.N n) (B.x n)) *
              (((1 + h ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1) * (3 * L₁) ^ (-s)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (Cp * (5 * L₂) ^ d) *
              (((1 + h ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1) * (3 * L₁) ^ (-s)) :=
            mul_le_mul_of_nonneg_right hcard_div hfac_nn
        _ ≤ ((1 + h ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1) * B_g := by
            have hnn : 0 ≤ (1 + h ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1 :=
              sub_nonneg.mpr (Real.one_le_rpow
                (by have hnn0 : 0 ≤ h ^ 2 * (5 * L₂) ^ 2 / 4 := by positivity
                    linarith) hs0.le)
            have hle_B : Cp * (5 * L₂) ^ d * (3 * L₁) ^ (-s) ≤ B_g := by dsimp [B_g]; linarith
            calc Cp * (5 * L₂) ^ d * (((1 + h ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1) * (3 * L₁) ^ (-s))
                = ((1 + h ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1) * (Cp * (5 * L₂) ^ d * (3 * L₁) ^ (-s)) := by ring
              _ ≤ ((1 + h ^ 2 * (5 * L₂) ^ 2 / 4) ^ s - 1) * B_g := mul_le_mul_of_nonneg_left hle_B hnn
        _ < ε := hbw_n
    have ht_diff_uf : Tendsto (fun n =>
        (FfarChi B n L₁ u - FfarChi B n L₂ u) - blowupEmpSum B n gCc)
        (blowupUF : Filter ℕ) (nhds 0) :=
      hdiff_zero.mono_left blowupUF_le_atTop
    have ht_sub := ht_lhs.sub ht_g
    have h0 := tendsto_nhds_unique ht_sub ht_diff_uf
    change FfarLim hd hs_gt hsd B hL₁ u - FfarLim hd hs_gt hsd B hL₂ u -
      ∫ w : Ed d, g_fun w ∂(blowupMeasure hd B) = 0 at h0
    linarith
  refine ⟨?_, fun hfin₁ => ?_⟩
  · rw [henn_add]
    exact ⟨fun h1 => ENNReal.add_ne_top.mpr ⟨h1, ENNReal.ofReal_ne_top⟩,
      fun h2 => (ENNReal.add_ne_top.mp h2).1⟩
  · unfold F_lim
    rw [henn_add, ENNReal.toReal_add hfin₁ ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (integral_nonneg hg_nn)]
    linarith [hfar_diff]

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bBlowupPotential
