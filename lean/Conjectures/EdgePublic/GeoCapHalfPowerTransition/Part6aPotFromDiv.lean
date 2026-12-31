import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3dSepAndInitialCount
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCore
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aDivInv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6bCapDiscrepancy

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal ContDiff Convolution
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3dSepAndInitialCount

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aPotFromDiv

/-! ### 1. Normalized Smooth Spherical Caps `unitCap` and Symmetry -/

/-- Unnormalized smooth cap bump centered at `R • z` of scale `t`. -/
noncomputable def rawCap {d : ℕ} (R : ℝ) (z : S d) (t : ℝ) (a : Amb d) : ℝ :=
  Part6bCapDiscrepancy.capCut (R • (z : Amb d)) (t / 2) t a

/-- Spherical integral mass `R^d * ∫_S rawCap R z t (R • y) dS(y)`. -/
noncomputable def capMass {d : ℕ} (R : ℝ) (z : S d) (t : ℝ) : ℝ :=
  R ^ d * ∫ y : S d, rawCap R z t (R • (y : Amb d)) ∂(surfMeasure d)

/-- `rawCap R z t (R • y)` is symmetric in `(z, y)`. -/
lemma rawCap_symm {d : ℕ} (R : ℝ) (z y : S d) (t : ℝ) :
    rawCap R z t (R • (y : Amb d)) = rawCap R y t (R • (z : Amb d)) := by
  unfold rawCap Part6bCapDiscrepancy.capCut
  rw [norm_sub_rev]

/-- `capMass R z t` is independent of the center `z : S d` by orthogonal invariance. -/
lemma capMass_eq_of_sphere {d : ℕ} (R : ℝ) (z₁ z₂ : S d) (t : ℝ) :
    capMass R z₁ t = capMass R z₂ t := by
  unfold capMass
  congr 1
  obtain ⟨U, hU⟩ := exists_isometry_map_eq z₁ z₂
  have hmp := measurePreserving_surfMeasure_of_isometry U
  have hme : MeasurableEmbedding (sphereEquivOfIsometry U) :=
    ⟨(sphereEquivOfIsometry U).injective, measurable_sphereEquivOfIsometry U, fun s hs => by
      rw [Equiv.image_eq_preimage_symm]
      exact measurable_sphereEquivOfIsometry U.symm hs⟩
  have hcomp := hmp.integral_comp hme (fun y : S d => rawCap R z₂ t (R • (y : Amb d)))
  rw [← hcomp]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  unfold rawCap Part6bCapDiscrepancy.capCut
  have hdist : ‖R • ((sphereEquivOfIsometry U y : S d) : Amb d) - R • (z₂ : Amb d)‖ =
      ‖R • (y : Amb d) - R • (z₁ : Amb d)‖ := by
    have h1 : R • ((sphereEquivOfIsometry U y : S d) : Amb d) - R • (z₂ : Amb d) =
        U (R • (y : Amb d) - R • (z₁ : Amb d)) := by
      change R • U (y : Amb d) - R • (z₂ : Amb d) = U (R • (y : Amb d) - R • (z₁ : Amb d))
      rw [map_sub, map_smul, map_smul, hU]
    rw [h1, LinearIsometryEquiv.norm_map]
  rw [hdist]

/-- Exact two-sided volume bounds `c_lo * t^d ≤ capMass R z t ≤ c_hi * t^d` for `0 < t ≤ R`. -/
lemma capMass_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      ∀ {R t : ℝ}, 0 < R → 0 < t → t ≤ R → ∀ z : S d,
        c_lo * t ^ d ≤ capMass R z t ∧ capMass R z t ≤ c_hi * t ^ d := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hcap⟩ := capArea_bounds hd
  have hA_pos : 0 < sphereArea d := sphereArea_pos d
  let c_lo : ℝ := sphereArea d * c₁ / (2 : ℝ) ^ d
  let c_hi : ℝ := sphereArea d * c₂
  refine ⟨c_lo, c_hi, by positivity, by positivity, fun {R t} hR ht htR z => ?_⟩
  have hcont : Continuous (fun y : S d => rawCap R z t (R • (y : Amb d))) :=
    (Part6bCapDiscrepancy.capCut_contDiff _ _ _).continuous.comp
      ((continuous_const (y := R)).smul continuous_subtype_val)
  have hint : Integrable (fun y : S d => rawCap R z t (R • (y : Amb d))) (surfMeasure d) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsurf_cap : ∀ r : ℝ, 0 ≤ r → r ≤ 2 →
      (surfMeasure d (Metric.closedBall z r)).toReal =
        sphereArea d * (capArea d r / capArea d 2) := fun r hr0 hr2 => by
    have hsig := sigma_closedBall_eq_capArea' hd z hr0 hr2
    rw [sigma_apply] at hsig
    have h1 : surfMeasure d (Metric.closedBall z r) =
        ENNReal.ofReal (sphereArea d * (capArea d r / capArea d 2)) := by
      rw [ENNReal.ofReal_mul hA_pos.le, ← hsig, ← mul_assoc,
        ← ENNReal.ofReal_mul hA_pos.le, mul_inv_cancel₀ hA_pos.ne', ENNReal.ofReal_one, one_mul]
    rw [h1, ENNReal.toReal_ofReal (mul_nonneg hA_pos.le
      (div_nonneg (capArea_nonneg hd hr0 hr2) (capArea_two_pos hd).le))]
  constructor
  · have hr_le2 : t / (2 * R) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * R)]; linarith
    have hlo_pt : ∀ y : S d,
        (Metric.closedBall z (t / (2 * R))).indicator (fun _ => (1 : ℝ)) y ≤
          rawCap R z t (R • (y : Amb d)) := fun y => by
      by_cases hy : y ∈ Metric.closedBall z (t / (2 * R))
      · rw [Set.indicator_of_mem hy]
        have hy_d : ‖(y : Amb d) - (z : Amb d)‖ ≤ t / (2 * R) := by
          simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] using hy
        have hRd : ‖R • (y : Amb d) - R • (z : Amb d)‖ ≤ t / 2 := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
          have h1 := mul_le_mul_of_nonneg_left hy_d hR.le
          calc R * ‖(y : Amb d) - (z : Amb d)‖ ≤ R * (t / (2 * R)) := h1
            _ = t / 2 := by field_simp [hR.ne']
        exact (Part6bCapDiscrepancy.capCut_eq_one (R • (z : Amb d)) (by positivity)
          (by linarith) hRd).ge
      · rw [Set.indicator_of_notMem hy]
        exact Part6bCapDiscrepancy.capCut_nonneg _ _ _ _
    have hind_int : Integrable ((Metric.closedBall z (t / (2 * R))).indicator (fun _ => (1 : ℝ)))
        (surfMeasure d) :=
      (integrableOn_const (C := (1 : ℝ)) (measure_ne_top _ _)).integrable_indicator measurableSet_closedBall
    have hmono := integral_mono hind_int hint hlo_pt
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, hsurf_cap (t / (2 * R)) (by positivity) hr_le2] at hmono
    have hcap_lo := (hcap (t / (2 * R)) (by positivity) hr_le2).1
    unfold capMass
    calc c_lo * t ^ d = R ^ d * (sphereArea d * (c₁ * (t / (2 * R)) ^ d)) := by
          dsimp only [c_lo]; rw [div_pow, mul_pow]; field_simp [(pow_pos hR d).ne']
      _ ≤ R ^ d * (sphereArea d * (capArea d (t / (2 * R)) / capArea d 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap_lo hA_pos.le) (pow_nonneg hR.le d)
      _ ≤ R ^ d * ∫ y : S d, rawCap R z t (R • (y : Amb d)) ∂(surfMeasure d) :=
          mul_le_mul_of_nonneg_left hmono (pow_nonneg hR.le d)
  · have hr_le2 : t / R ≤ 2 := by
      rw [div_le_iff₀ hR]; linarith
    have hhi_pt : ∀ y : S d,
        rawCap R z t (R • (y : Amb d)) ≤
          (Metric.closedBall z (t / R)).indicator (fun _ => (1 : ℝ)) y := fun y => by
      by_cases hy : y ∈ Metric.closedBall z (t / R)
      · rw [Set.indicator_of_mem hy]
        exact Part6bCapDiscrepancy.capCut_le_one _ _ _ _
      · rw [Set.indicator_of_notMem hy]
        have hy_gt : t / R < ‖(y : Amb d) - (z : Amb d)‖ := by
          simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, not_le] using hy
        have hRd : t ≤ ‖R • (y : Amb d) - R • (z : Amb d)‖ := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
          have h1 := (div_lt_iff₀ hR).mp hy_gt
          linarith
        exact (Part6bCapDiscrepancy.capCut_eq_zero (R • (z : Amb d)) (by positivity)
          (by linarith) hRd).le
    have hind_int : Integrable ((Metric.closedBall z (t / R)).indicator (fun _ => (1 : ℝ)))
        (surfMeasure d) :=
      (integrableOn_const (C := (1 : ℝ)) (measure_ne_top _ _)).integrable_indicator measurableSet_closedBall
    have hmono := integral_mono hint hind_int hhi_pt
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, hsurf_cap (t / R) (by positivity) hr_le2] at hmono
    have hcap_hi := (hcap (t / R) (by positivity) hr_le2).2
    unfold capMass
    calc R ^ d * ∫ y : S d, rawCap R z t (R • (y : Amb d)) ∂(surfMeasure d)
        ≤ R ^ d * (sphereArea d * (capArea d (t / R) / capArea d 2)) :=
          mul_le_mul_of_nonneg_left hmono (pow_nonneg hR.le d)
      _ ≤ R ^ d * (sphereArea d * (c₂ * (t / R) ^ d)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap_hi hA_pos.le) (pow_nonneg hR.le d)
      _ = c_hi * t ^ d := by
          dsimp only [c_hi]; rw [div_pow]; field_simp [(pow_pos hR d).ne']

/-- Unit-mass smooth spherical cap bump `unitCap R z t` with `R^d * ∫ unitCap = 1`. -/
noncomputable def unitCap {d : ℕ} (R : ℝ) (z : S d) (t : ℝ) (a : Amb d) : ℝ :=
  (capMass R z t)⁻¹ * rawCap R z t a

lemma unitCap_contDiff {d : ℕ} (R : ℝ) (z : S d) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (unitCap R z t) :=
  contDiff_const.mul (Part6bCapDiscrepancy.capCut_contDiff _ _ _)

lemma unitCap_eq_zero {d : ℕ} {R t : ℝ} (z : S d) (ht : 0 < t) {a : Amb d}
    (ha : t < ‖a - R • (z : Amb d)‖) : unitCap R z t a = 0 := by
  unfold unitCap rawCap
  rw [Part6bCapDiscrepancy.capCut_eq_zero (R • (z : Amb d)) (by positivity) (by linarith) ha.le, mul_zero]

lemma unitCap_symm {d : ℕ} (R : ℝ) (z y : S d) (t : ℝ) :
    unitCap R z t (R • (y : Amb d)) = unitCap R y t (R • (z : Amb d)) := by
  unfold unitCap
  rw [capMass_eq_of_sphere R z y t, rawCap_symm]

lemma unitCap_integral_eq_one {d : ℕ} (hd : 2 ≤ d) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (htR : t ≤ R)
    (z : S d) :
    R ^ d * ∫ y : S d, unitCap R z t (R • (y : Amb d)) ∂(surfMeasure d) = 1 := by
  obtain ⟨c_lo, _, hclo, _, hmb⟩ := capMass_bounds hd
  have hcm_pos : 0 < capMass R z t := lt_of_lt_of_le (by positivity) (hmb hR ht htR z).1
  unfold unitCap
  rw [integral_const_mul, ← mul_assoc, mul_comm (R ^ d), mul_assoc]
  exact inv_mul_cancel₀ hcm_pos.ne'

lemma unitCap_deriv_bound {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ C_uc : ℝ, 0 < C_uc ∧
      ∀ {R t : ℝ}, 0 < R → 0 < t → t ≤ R → ∀ (z : S d),
        ∀ j ≤ m, ∀ a : Amb d,
          ‖iteratedFDeriv ℝ j (unitCap R z t) a‖ ≤ C_uc * t ^ (-(d : ℝ)) * t ^ (-(j : ℝ)) := by
  obtain ⟨c_lo, _, hclo, _, hmb⟩ := capMass_bounds hd
  obtain ⟨C_cut, hCcut1, hcut⟩ := Part6bCapDiscrepancy.capCut_iteratedFDeriv_le d m
  let C_uc : ℝ := c_lo⁻¹ * C_cut * (2 : ℝ) ^ m
  refine ⟨C_uc, by positivity, fun {R t} hR ht htR z j hj a => ?_⟩
  have hcm_lo : c_lo * t ^ d ≤ capMass R z t := (hmb hR ht htR z).1
  have hcm_pos : 0 < capMass R z t := lt_of_lt_of_le (by positivity) hcm_lo
  have hinv_le : (capMass R z t)⁻¹ ≤ c_lo⁻¹ * t ^ (-(d : ℝ)) := by
    have h1 : (capMass R z t)⁻¹ ≤ (c_lo * t ^ d)⁻¹ :=
      inv_anti₀ (by positivity) hcm_lo
    rw [mul_inv, ← Real.rpow_natCast t d, ← Real.rpow_neg ht.le] at h1
    exact h1
  have hraw_cd : ContDiffAt ℝ (j : ℕ) (rawCap R z t) a :=
    (Part6bCapDiscrepancy.capCut_contDiff _ _ _).contDiffAt.of_le (by simp)
  have hsmul : iteratedFDeriv ℝ j (unitCap R z t) a =
      (capMass R z t)⁻¹ • iteratedFDeriv ℝ j (rawCap R z t) a :=
    iteratedFDeriv_const_smul_apply' (a := (capMass R z t)⁻¹) hraw_cd
  rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcm_pos.le)]
  have hraw_bd := hcut (R • (z : Amb d)) (a := t / 2) (b := t) (by positivity) (by linarith) j hj a
  rw [show t - t / 2 = t / 2 by ring, Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at hraw_bd
  have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ m := by
    rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
  calc (capMass R z t)⁻¹ * ‖iteratedFDeriv ℝ j (rawCap R z t) a‖
      ≤ (c_lo⁻¹ * t ^ (-(d : ℝ))) * (C_cut * (t ^ (-(j : ℝ)) * (2 : ℝ) ^ (j : ℝ))) :=
        mul_le_mul hinv_le hraw_bd (norm_nonneg _) (by positivity)
    _ = (c_lo⁻¹ * C_cut * (2 : ℝ) ^ (j : ℝ)) * t ^ (-(d : ℝ)) * t ^ (-(j : ℝ)) := by ring
    _ ≤ (c_lo⁻¹ * C_cut * (2 : ℝ) ^ m) * t ^ (-(d : ℝ)) * t ^ (-(j : ℝ)) := by gcongr

/-! ### 2. Elementary Short-Step Chain on `S d` (No Trig Required) -/

/-- Short-step chain between two points `z₁, z₂ : S d` with `0 ≤ ⟪z₁, z₂⟫`. -/
private lemma sphere_half_chain {d : ℕ} (z₁ z₂ : S d) (hinn : 0 ≤ ⟪(z₁ : Amb d), (z₂ : Amb d)⟫)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ w : Fin (M + 1) → S d,
      w ⟨0, Nat.zero_lt_succ M⟩ = z₁ ∧
      w ⟨M, Nat.lt_succ_self M⟩ = z₂ ∧
      ∀ k : Fin M, ‖(w k.succ : Amb d) - (w k.castSucc : Amb d)‖ ≤ 4 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hz1 : ‖(z₁ : Amb d)‖ = 1 := by simp
  have hz2 : ‖(z₂ : Amb d)‖ = 1 := by simp
  let p : Fin (M + 1) → Amb d := fun k =>
    (1 - (k : ℝ) / (M : ℝ)) • (z₁ : Amb d) + ((k : ℝ) / (M : ℝ)) • (z₂ : Amb d)
  have hp_norm_ge : ∀ k : Fin (M + 1), 1 / Real.sqrt 2 ≤ ‖p k‖ := fun k => by
    let θ : ℝ := (k : ℝ) / (M : ℝ)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
    have hsq_ge : (1 / 2 : ℝ) ≤ ‖p k‖ ^ 2 := by
      have hexp : ‖p k‖ ^ 2 = (1 - θ) ^ 2 + θ ^ 2 + 2 * ((1 - θ) * θ * ⟪(z₁ : Amb d), (z₂ : Amb d)⟫) := by
        dsimp only [p, θ]
        rw [norm_add_sq_real, norm_smul, norm_smul, hz1, hz2, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_right]
        ring
      have hcross : 0 ≤ (1 - θ) * θ * ⟪(z₁ : Amb d), (z₂ : Amb d)⟫ :=
        mul_nonneg (mul_nonneg (by linarith) hθ0) hinn
      have hquad : (1 / 2 : ℝ) ≤ (1 - θ) ^ 2 + θ ^ 2 := by
        nlinarith only [sq_nonneg (θ - 1 / 2)]
      linarith
    have h1 : Real.sqrt (1 / 2) ≤ ‖p k‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (p k))]
      exact Real.sqrt_le_sqrt hsq_ge
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at h1
  have hp_pos : ∀ k : Fin (M + 1), 0 < ‖p k‖ := fun k =>
    lt_of_lt_of_le (by positivity) (hp_norm_ge k)
  let w : Fin (M + 1) → S d := fun k => ⟨‖p k‖⁻¹ • p k, by
    simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hp_pos k).le),
      inv_mul_cancel₀ (hp_pos k).ne']⟩
  have hw0 : w ⟨0, Nat.zero_lt_succ M⟩ = z₁ := by
    apply Subtype.ext
    have hp0 : p ⟨0, Nat.zero_lt_succ M⟩ = (z₁ : Amb d) := by simp [p]
    change ‖p ⟨0, Nat.zero_lt_succ M⟩‖⁻¹ • p ⟨0, Nat.zero_lt_succ M⟩ = (z₁ : Amb d)
    rw [hp0, hz1, inv_one, one_smul]
  have hwM : w ⟨M, Nat.lt_succ_self M⟩ = z₂ := by
    apply Subtype.ext
    have hpM : p ⟨M, Nat.lt_succ_self M⟩ = (z₂ : Amb d) := by
      simp [p, div_self hM_pos.ne']
    change ‖p ⟨M, Nat.lt_succ_self M⟩‖⁻¹ • p ⟨M, Nat.lt_succ_self M⟩ = (z₂ : Amb d)
    rw [hpM, hz2, inv_one, one_smul]
  refine ⟨w, hw0, hwM, fun k => ?_⟩
  have hdiff_z : ‖(z₂ : Amb d) - (z₁ : Amb d)‖ ≤ Real.sqrt 2 := by
    have hsq : ‖(z₂ : Amb d) - (z₁ : Amb d)‖ ^ 2 ≤ 2 := by
      rw [norm_sub_sq_real, hz1, hz2, real_inner_comm]
      linarith
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hstep_p : ‖p k.succ - p k.castSucc‖ ≤ Real.sqrt 2 / (M : ℝ) := by
    have hsub : p k.succ - p k.castSucc = ((1 : ℝ) / (M : ℝ)) • ((z₂ : Amb d) - (z₁ : Amb d)) := by
      dsimp only [p]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      have h1 : (1 - ((k : ℝ) + 1) / (M : ℝ)) - (1 - (k : ℝ) / (M : ℝ)) = -((1 : ℝ) / (M : ℝ)) := by
        field_simp [hM_pos.ne']; ring
      have h2 : ((k : ℝ) + 1) / (M : ℝ) - (k : ℝ) / (M : ℝ) = (1 : ℝ) / (M : ℝ) := by
        field_simp [hM_pos.ne']; ring
      rw [show ((1 - ((k : ℝ) + 1) / (M : ℝ)) • (z₁ : Amb d) + (((k : ℝ) + 1) / (M : ℝ)) • (z₂ : Amb d)) -
            ((1 - (k : ℝ) / (M : ℝ)) • (z₁ : Amb d) + ((k : ℝ) / (M : ℝ)) • (z₂ : Amb d)) =
          ((1 - ((k : ℝ) + 1) / (M : ℝ)) - (1 - (k : ℝ) / (M : ℝ))) • (z₁ : Amb d) +
          ((((k : ℝ) + 1) / (M : ℝ)) - (k : ℝ) / (M : ℝ)) • (z₂ : Amb d) by module]
      rw [h1, h2, neg_smul, smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (1 / (M : ℝ)) * ‖(z₂ : Amb d) - (z₁ : Amb d)‖
        ≤ (1 / (M : ℝ)) * Real.sqrt 2 := mul_le_mul_of_nonneg_left hdiff_z (by positivity)
      _ = Real.sqrt 2 / (M : ℝ) := by ring
  have hnorm_unit_sub : ∀ a b : Amb d, 0 < ‖a‖ → 0 < ‖b‖ →
      ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := fun a b ha hb => by
    have hid : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
        ‖a‖⁻¹ • (a - b) + ((‖b‖ - ‖a‖) / (‖a‖ * ‖b‖)) • b := by
      have h1 : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by field_simp [ha.ne', hb.ne']
      rw [← h1, smul_sub, sub_smul]; abel
    rw [hid]
    have htri := norm_add_le (‖a‖⁻¹ • (a - b)) (((‖b‖ - ‖a‖) / (‖a‖ * ‖b‖)) • b)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ha hb)] at htri
    have h2 : |‖b‖ - ‖a‖| / (‖a‖ * ‖b‖) * ‖b‖ = |‖a‖ - ‖b‖| / ‖a‖ := by
      rw [abs_sub_comm]; field_simp [ha.ne', hb.ne']
    rw [h2] at htri
    have h3 : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
    calc ‖‖a‖⁻¹ • (a - b) + ((‖b‖ - ‖a‖) / (‖a‖ * ‖b‖)) • b‖
        ≤ ‖a‖⁻¹ * ‖a - b‖ + |‖a‖ - ‖b‖| / ‖a‖ := htri
      _ ≤ ‖a‖⁻¹ * ‖a - b‖ + ‖a - b‖ / ‖a‖ := add_le_add le_rfl (div_le_div_of_nonneg_right h3 ha.le)
      _ = 2 * ‖a - b‖ / ‖a‖ := by rw [div_eq_inv_mul]; ring
  have h1 := hnorm_unit_sub (p k.succ) (p k.castSucc) (hp_pos k.succ) (hp_pos k.castSucc)
  have h2 : 2 * ‖p k.succ - p k.castSucc‖ / ‖p k.succ‖ ≤
      2 * (Real.sqrt 2 / (M : ℝ)) / (1 / Real.sqrt 2) := by
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hstep_p zero_le_two)
      (by positivity) (hp_norm_ge k.succ)
  have h3 : 2 * (Real.sqrt 2 / (M : ℝ)) / (1 / Real.sqrt 2) = 4 / (M : ℝ) := by
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hne, hM_pos.ne']
    nlinarith only [hsq2]
  exact h1.trans (h2.trans_eq h3)

/-- Any two points `z₁, z₂ : S d` (`d ≥ 2`) can be joined by a `2M`-step chain on `S d`
with step lengths `≤ 4 / M`. -/
lemma sphere_great_circle_chain {d : ℕ} (hd : 2 ≤ d) (z₁ z₂ : S d) (M : ℕ) (hM : 1 ≤ M) :
    ∃ w : Fin (2 * M + 1) → S d,
      w ⟨0, by omega⟩ = z₁ ∧
      w ⟨2 * M, by omega⟩ = z₂ ∧
      ∀ k : Fin (2 * M), ‖(w k.succ : Amb d) - (w k.castSucc : Amb d)‖ ≤ 4 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let e0 : Ed d := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let q0 : Amb d := tangentFrame z₁ e0
  have hq0_norm : ‖q0‖ = 1 := by
    dsimp only [q0]; rw [(tangentFrame z₁).norm_map]; simp [e0]
  have hq0_orth : ⟪q0, (z₁ : Amb d)⟫ = 0 := tangentFrame_ortho z₁ e0
  let q_amb : Amb d := if 0 ≤ ⟪q0, (z₂ : Amb d)⟫ then q0 else -q0
  have hq_norm : ‖q_amb‖ = 1 := by
    dsimp only [q_amb]; split_ifs
    · exact hq0_norm
    · rw [norm_neg]; exact hq0_norm
  let q : S d := ⟨q_amb, by simp [S, hq_norm]⟩
  have hq_z1 : 0 ≤ ⟪(z₁ : Amb d), (q : Amb d)⟫ := by
    change 0 ≤ ⟪(z₁ : Amb d), q_amb⟫
    dsimp only [q_amb]; split_ifs
    · rw [real_inner_comm, hq0_orth]
    · rw [inner_neg_right, real_inner_comm, hq0_orth, neg_zero]
  have hq_z2 : 0 ≤ ⟪(q : Amb d), (z₂ : Amb d)⟫ := by
    change 0 ≤ ⟪q_amb, (z₂ : Amb d)⟫
    dsimp only [q_amb]; split_ifs with h
    · exact h
    · rw [inner_neg_left]; linarith
  obtain ⟨w₁, hw1_0, hw1_M, hw1_step⟩ := sphere_half_chain z₁ q hq_z1 M hM
  obtain ⟨w₂, hw2_0, hw2_M, hw2_step⟩ := sphere_half_chain q z₂ hq_z2 M hM
  let w : Fin (2 * M + 1) → S d := fun k =>
    if hk : k.1 ≤ M then w₁ ⟨k.1, by omega⟩ else w₂ ⟨k.1 - M, by omega⟩
  refine ⟨w, ?_, ?_, fun k => ?_⟩
  · simpa [w] using hw1_0
  · simp only [w, show ¬ 2 * M ≤ M by omega, ↓reduceDIte, show 2 * M - M = M by omega]
    exact hw2_M
  · by_cases hk : k.1 < M
    · have h1 : k.castSucc.1 ≤ M := by simp; omega
      have h2 : k.succ.1 ≤ M := by simp; omega
      simp only [w, h1, h2, ↓reduceDIte]
      exact hw1_step ⟨k.1, hk⟩
    · push Not at hk
      by_cases hkeq : k.1 = M
      · have h1 : k.castSucc.1 ≤ M := by simp; omega
        have h2 : ¬ k.succ.1 ≤ M := by simp; omega
        simp only [w, h1, h2, ↓reduceDIte]
        have hcast : (⟨k.castSucc.1, by omega⟩ : Fin (M + 1)) = ⟨M, Nat.lt_succ_self M⟩ := by
          ext; simp [hkeq]
        have hsucc : (⟨k.succ.1 - M, by omega⟩ : Fin (M + 1)) = ⟨1, by omega⟩ := by
          ext; simp; omega
        rw [hcast, hsucc, hw1_M, ← hw2_0]
        exact hw2_step ⟨0, by omega⟩
      · have h1 : ¬ k.castSucc.1 ≤ M := by simp; omega
        have h2 : ¬ k.succ.1 ≤ M := by simp; omega
        simp only [w, h1, h2, ↓reduceDIte]
        have hidx : k.1 - M < M := by have := k.isLt; omega
        have hcast : (⟨k.castSucc.1 - M, by omega⟩ : Fin (M + 1)) = (⟨k.1 - M, hidx⟩ : Fin M).castSucc := by
          ext; simp
        have hsucc : (⟨k.succ.1 - M, by omega⟩ : Fin (M + 1)) = (⟨k.1 - M, hidx⟩ : Fin M).succ := by
          ext; simp; omega
        rw [hcast, hsucc]
        exact hw2_step ⟨k.1 - M, hidx⟩

/-! ### 3. Zero-Mean Hypothesis (Eq. 20) → General Smooth Potential Bound (Eq. 21) -/

/-- Zero-mean potential average bound (§15 Eq. 20) for a fixed minimizer `x : Fin N → S d`. -/
def ZeroMeanPotBound (d : ℕ) (s : ℝ) (N : ℕ) (x : Fin N → S d) (m : ℕ)
    (c_loc C_zm γ : ℝ) : Prop :=
  let R : ℝ := ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
  ∀ (z : S d) {T B : ℝ} (ψ : Amb d → ℝ),
    1 ≤ T → T ≤ c_loc * R → 0 ≤ B →
    ContDiff ℝ (⊤ : ℕ∞) ψ →
    (∀ a : Amb d, T < ‖a - R • (z : Amb d)‖ → ψ a = 0) →
    (∫ y : S d, ψ (R • (y : Amb d)) ∂(surfMeasure d) = 0) →
    (∀ j ≤ m, ∀ a : Amb d, ‖iteratedFDeriv ℝ j ψ a‖ ≤ B * T ^ (-(j : ℝ))) →
    |R ^ d * ∫ y : S d, F0 s x y * ψ (R • (y : Amb d)) ∂(surfMeasure d)| ≤
      C_zm * B * T ^ ((d : ℝ) - γ)

/-- Derive `ZeroMeanPotBound` from the spherical divergence bound via `Part6aDivInv`. -/
lemma zeroMeanPotBound_of_div_bound {d : ℕ} (hd : 2 ≤ d) (m_v : ℕ) {γ : ℝ} (_hγ0 : 0 < γ)
    {C_div : ℝ} (hCdiv : 0 < C_div) :
    ∃ (c_loc C_zm : ℝ), 0 < c_loc ∧ c_loc ≤ Part6aDivInv.c_div d ∧ 0 < C_zm ∧
      ∀ {s : ℝ} {N : ℕ} (_hN : 2 ≤ N) {x : Fin N → S d},
        (∀ (z : S d) {T B : ℝ} (v : Amb d → Amb d),
          let R := ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
          1 ≤ T → T ≤ 3 * R → 0 ≤ B →
          ContDiff ℝ (m_v : ℕ) v →
          (∀ a : Amb d, T < ‖a - R • (z : Amb d)‖ → v a = 0) →
          (∀ y : S d, ⟪v (R • (y : Amb d)), (y : Amb d)⟫ = 0) →
          (∀ j ≤ m_v, ∀ a : Amb d, ‖iteratedFDeriv ℝ j v a‖ ≤ B * T ^ (1 - (j : ℝ))) →
          |R ^ d * ∫ y : S d, F0 s x y * sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d)| ≤
            C_div * B * T ^ ((d : ℝ) - γ)) →
        ZeroMeanPotBound d s N x (m_v + 1) c_loc C_zm γ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsqd_ge1 : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ d by omega))
  obtain ⟨c_loc, C_inv, hcloc_pos, hcloc_le, hCinv_pos, hloc⟩ :=
    Part6aDivInv.exists_sphereDiv_right_inverse_local hd m_v
  let C_zm : ℝ := C_div * C_inv * (6 * Real.sqrt (d : ℝ)) ^ ((d : ℝ) - γ)
  refine ⟨c_loc, C_zm, hcloc_pos, hcloc_le, by positivity, fun {s N} hN {x} hdiv => ?_⟩
  intro z T B ψ hT1 hT_le hB hψ_cd hψ_supp hψ_int hψ_der
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR : 0 < R := Part4bClippedEnergy.scaleR_pos hN
  have hT_pos : 0 < T := by linarith
  obtain ⟨v, hv_cd, hv_supp, hv_tan, hv_div, hv_der⟩ :=
    hloc z ψ hR hT_pos hT_le hB hψ_cd hψ_supp hψ_int hψ_der
  have hT'_ge1 : 1 ≤ 6 * Real.sqrt (d : ℝ) * T := by
    have h1 : 1 ≤ 6 * Real.sqrt (d : ℝ) := by linarith
    nlinarith only [h1, hT1]
  have hT'_le : 6 * Real.sqrt (d : ℝ) * T ≤ 3 * R := by
    have hcea1 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
      unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
      have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
        calc Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ Real.sqrt 1 :=
              Real.sqrt_le_sqrt ((Part4aEqualAreaAndDiv.delta_ea_le d hd).trans (by norm_num))
          _ = 1 := Real.sqrt_one
      linarith
    have h6c : 6 * Real.sqrt (d : ℝ) * c_loc ≤ 3 := by
      have h1 : 6 * Real.sqrt (d : ℝ) * c_loc ≤ 6 * Real.sqrt (d : ℝ) * Part6aDivInv.c_div d :=
        mul_le_mul_of_nonneg_left hcloc_le (by positivity)
      have h2 : 6 * Real.sqrt (d : ℝ) * Part6aDivInv.c_div d =
          6 / 64 * Part4aEqualAreaAndDiv.c_ea' d := by
        unfold Part6aDivInv.c_div
        have hsq : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
        field_simp [hsq]
      linarith
    calc 6 * Real.sqrt (d : ℝ) * T ≤ 6 * Real.sqrt (d : ℝ) * (c_loc * R) :=
          mul_le_mul_of_nonneg_left hT_le (by positivity)
      _ = (6 * Real.sqrt (d : ℝ) * c_loc) * R := by ring
      _ ≤ 3 * R := mul_le_mul_of_nonneg_right h6c hR.le
  have hbd := hdiv z (T := 6 * Real.sqrt (d : ℝ) * T) (B := C_inv * B) v
    hT'_ge1 hT'_le (by positivity) (hv_cd.of_le (by simp)) hv_supp hv_tan hv_der
  have hcongr : ∫ y : S d, F0 s x y * ψ (R • (y : Amb d)) ∂(surfMeasure d) =
      ∫ y : S d, F0 s x y * sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d) :=
    integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [hv_div y])
  rw [hcongr]
  refine hbd.trans_eq ?_
  rw [Real.mul_rpow (by positivity) hT_pos.le]
  dsimp only [C_zm]; ring

/-- Continuity of parameter-dependent sphere integral `z ↦ ∫ f(y) g(z, y) dS(y)` for `f ∈ L^1` and continuous `g`. -/
private lemma continuous_integral_mul_of_continuous {d : ℕ} {f : S d → ℝ}
    (hf : Integrable f (surfMeasure d)) {g : S d × S d → ℝ} (hg : Continuous g) (z₀ : S d) :
    Continuous (fun z : S d => ∫ y : S d, f y * g (z, y) ∂(surfMeasure d)) := by
  obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn ⟨(z₀, z₀), Set.mem_univ _⟩
    hg.abs.continuousOn
  let M : ℝ := |g p0| + 1
  exact continuous_of_dominated (F := fun z y => f y * g (z, y)) (bound := fun y => M * ‖f y‖)
    (fun z => hf.aestronglyMeasurable.mul
      ((hg.comp ((continuous_const (y := z)).prodMk (continuous_id (X := S d)))).aestronglyMeasurable))
    (fun z => ae_of_all _ fun y => by
      rw [norm_mul, Real.norm_eq_abs (g (z, y)), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hp0 (Set.mem_univ (z, y))).trans (by linarith)) (norm_nonneg _))
    (hf.norm.const_mul M)
    (ae_of_all _ fun y => (continuous_const (y := f y)).mul
      (hg.comp ((continuous_id (X := S d)).prodMk (continuous_const (y := y)))))

/-- Continuity in `z` of `R^d * ∫ F0 s x y * unitCap R z t (R • y) dS(y)`. -/
private lemma integral_F0_mul_unitCap_continuous {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) {N : ℕ} (x : Fin N → S d) (R t : ℝ) (z₀ : S d) :
    Continuous (fun z : S d =>
      R ^ d * ∫ y : S d, F0 s x y * unitCap R z t (R • (y : Amb d)) ∂(surfMeasure d)) := by
  have hF0_int := (F0_integrable_and_mean_zero hd hs0 hsd x).1
  have hcm_eq : ∀ z : S d, capMass R z t = capMass R z₀ t := fun z =>
    capMass_eq_of_sphere R z z₀ t
  have huc_cont : Continuous (fun p : S d × S d => unitCap R p.1 t (R • (p.2 : Amb d))) := by
    have heq : (fun p : S d × S d => unitCap R p.1 t (R • (p.2 : Amb d))) =
        fun p : S d × S d => (capMass R z₀ t)⁻¹ *
          Real.smoothTransition ((t ^ 2 - ‖R • (p.2 : Amb d) - R • (p.1 : Amb d)‖ ^ 2) /
            (t ^ 2 - (t / 2) ^ 2)) := funext fun p => by
      unfold unitCap rawCap Part6bCapDiscrepancy.capCut; rw [hcm_eq p.1]
    rw [heq]
    refine (continuous_const (y := (capMass R z₀ t)⁻¹)).mul (Real.smoothTransition.continuous.comp ?_)
    refine ((continuous_const (y := t ^ 2)).sub ?_).div_const _
    exact (((continuous_const (y := R)).smul (continuous_subtype_val.comp continuous_snd)).sub
      ((continuous_const (y := R)).smul (continuous_subtype_val.comp continuous_fst))).norm.pow 2
  exact (continuous_const (y := R ^ d)).mul
    (continuous_integral_mul_of_continuous hF0_int huc_cont z₀)

/-- Large-scale cap average bound: `|R^d * ∫ F0 * unitCap R z t_mac| ≤ C_mac * t_mac^(-γ)`. -/
private lemma large_cap_potential_bound {d : ℕ} (hd : 2 ≤ d) (m : ℕ) {c_loc C_zm γ : ℝ}
    (hcloc_pos : 0 < c_loc) (hcloc_le : c_loc ≤ 1) (hCzm : 0 < C_zm) (_hγ0 : 0 < γ) :
    ∃ C_mac : ℝ, 0 < C_mac ∧
      ∀ {s : ℝ}, 0 < s → s < (d : ℝ) → ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d},
        ZeroMeanPotBound d s N x m c_loc C_zm γ →
        let R := ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        let t_mac := (c_loc / 4) * R
        1 ≤ t_mac →
        ∀ z₀ : S d,
          |R ^ d * ∫ y : S d, F0 s x y * unitCap R z₀ t_mac (R • (y : Amb d)) ∂(surfMeasure d)| ≤
            C_mac * t_mac ^ (-γ) := by
  obtain ⟨C_uc, hCuc, huc_der⟩ := unitCap_deriv_bound hd m
  let M : ℕ := Nat.ceil (16 / c_loc) + 1
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h4M_le : 4 / (M : ℝ) ≤ c_loc / 4 := by
    have h1 : 16 / c_loc ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 := (div_le_iff₀ hcloc_pos).mp h1
    linarith
  let C_hop : ℝ := C_zm * (2 * C_uc * (2 : ℝ) ^ m) * (2 : ℝ) ^ ((d : ℝ) - γ)
  let C_mac : ℝ := (2 * (M : ℝ)) * C_hop
  refine ⟨C_mac, by positivity, fun {s} hs0 hsd {N} hN {x} hzm htmac1 z₀ => ?_⟩
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let t_mac : ℝ := (c_loc / 4) * R
  have hR : 0 < R := Part4bClippedEnergy.scaleR_pos hN
  have htmac1' : 1 ≤ t_mac := htmac1
  have htmac_pos : 0 < t_mac := by linarith
  have htmac_le_R : t_mac ≤ R := by
    dsimp only [t_mac]
    have : c_loc / 4 ≤ 1 := by linarith
    exact mul_le_of_le_one_left hR.le this
  let A : S d → ℝ := fun z =>
    R ^ d * ∫ y : S d, F0 s x y * unitCap R z t_mac (R • (y : Amb d)) ∂(surfMeasure d)
  -- Step 1: Adjacent hop bound |A(z₁) - A(z₂)| ≤ C_hop * t_mac^(-γ) when ‖z₁ - z₂‖ ≤ c_loc / 4
  have hhop : ∀ z₁ z₂ : S d, ‖(z₁ : Amb d) - (z₂ : Amb d)‖ ≤ c_loc / 4 →
      |A z₁ - A z₂| ≤ C_hop * t_mac ^ (-γ) := by
    intro z₁ z₂ hdist
    let ψ : Amb d → ℝ := fun a => unitCap R z₁ t_mac a - unitCap R z₂ t_mac a
    have hψ_cd : ContDiff ℝ ∞ ψ := (unitCap_contDiff R z₁ t_mac).sub (unitCap_contDiff R z₂ t_mac)
    have hψ_supp : ∀ a : Amb d, 2 * t_mac < ‖a - R • (z₁ : Amb d)‖ → ψ a = 0 := fun a ha => by
      have h1 : t_mac < ‖a - R • (z₁ : Amb d)‖ := by linarith
      have h2 : t_mac < ‖a - R • (z₂ : Amb d)‖ := by
        have htri : ‖a - R • (z₁ : Amb d)‖ ≤ ‖a - R • (z₂ : Amb d)‖ + ‖R • (z₂ : Amb d) - R • (z₁ : Amb d)‖ := by
          rw [show a - R • (z₁ : Amb d) = (a - R • (z₂ : Amb d)) + (R • (z₂ : Amb d) - R • (z₁ : Amb d)) by abel]
          exact norm_add_le _ _
        have hRz : ‖R • (z₂ : Amb d) - R • (z₁ : Amb d)‖ ≤ t_mac := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le, norm_sub_rev]
          dsimp only [t_mac]
          have := mul_le_mul_of_nonneg_left hdist hR.le
          linarith
        linarith
      simp [ψ, unitCap_eq_zero z₁ htmac_pos h1, unitCap_eq_zero z₂ htmac_pos h2]
    have hψ_int : ∫ y : S d, ψ (R • (y : Amb d)) ∂(surfMeasure d) = 0 := by
      have hc1 : Integrable (fun y : S d => unitCap R z₁ t_mac (R • (y : Amb d))) (surfMeasure d) :=
        ((unitCap_contDiff R z₁ t_mac).continuous.comp
          ((continuous_const (y := R)).smul continuous_subtype_val)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hc2 : Integrable (fun y : S d => unitCap R z₂ t_mac (R • (y : Amb d))) (surfMeasure d) :=
        ((unitCap_contDiff R z₂ t_mac).continuous.comp
          ((continuous_const (y := R)).smul continuous_subtype_val)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      dsimp only [ψ]
      rw [integral_sub hc1 hc2]
      have h1 := unitCap_integral_eq_one hd hR htmac_pos htmac_le_R z₁
      have h2 := unitCap_integral_eq_one hd hR htmac_pos htmac_le_R z₂
      have hEq : ∫ y : S d, unitCap R z₁ t_mac (R • (y : Amb d)) ∂(surfMeasure d) =
          ∫ y : S d, unitCap R z₂ t_mac (R • (y : Amb d)) ∂(surfMeasure d) :=
        mul_left_cancel₀ (pow_pos hR d).ne' (h1.trans h2.symm)
      rw [hEq, sub_self]
    have hψ_der : ∀ j ≤ m, ∀ a : Amb d,
        ‖iteratedFDeriv ℝ j ψ a‖ ≤ (2 * C_uc * (2 : ℝ) ^ m * t_mac ^ (-(d : ℝ))) * (2 * t_mac) ^ (-(j : ℝ)) := by
      intro j hj a
      have hsub : iteratedFDeriv ℝ j (unitCap R z₁ t_mac - unitCap R z₂ t_mac) a =
          iteratedFDeriv ℝ j (unitCap R z₁ t_mac) a - iteratedFDeriv ℝ j (unitCap R z₂ t_mac) a :=
        iteratedFDeriv_sub_apply (𝕜 := ℝ)
          ((unitCap_contDiff R z₁ t_mac).contDiffAt.of_le (by simp))
          ((unitCap_contDiff R z₂ t_mac).contDiffAt.of_le (by simp))
      have h1 := huc_der hR htmac_pos htmac_le_R z₁ j hj a
      have h2 := huc_der hR htmac_pos htmac_le_R z₂ j hj a
      have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ m := by
        rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
      have hpow_rew : t_mac ^ (-(j : ℝ)) = (2 : ℝ) ^ (j : ℝ) * (2 * t_mac) ^ (-(j : ℝ)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) htmac_pos.le, ← mul_assoc,
          ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      calc ‖iteratedFDeriv ℝ j ψ a‖
          = ‖iteratedFDeriv ℝ j (unitCap R z₁ t_mac) a - iteratedFDeriv ℝ j (unitCap R z₂ t_mac) a‖ := by
            rw [show ψ = unitCap R z₁ t_mac - unitCap R z₂ t_mac from rfl, hsub]
        _ ≤ ‖iteratedFDeriv ℝ j (unitCap R z₁ t_mac) a‖ + ‖iteratedFDeriv ℝ j (unitCap R z₂ t_mac) a‖ :=
            norm_sub_le _ _
        _ ≤ C_uc * t_mac ^ (-(d : ℝ)) * t_mac ^ (-(j : ℝ)) +
            C_uc * t_mac ^ (-(d : ℝ)) * t_mac ^ (-(j : ℝ)) := add_le_add h1 h2
        _ = (2 * C_uc * (2 : ℝ) ^ (j : ℝ) * t_mac ^ (-(d : ℝ))) * (2 * t_mac) ^ (-(j : ℝ)) := by
            rw [hpow_rew]; ring
        _ ≤ (2 * C_uc * (2 : ℝ) ^ m * t_mac ^ (-(d : ℝ))) * (2 * t_mac) ^ (-(j : ℝ)) := by gcongr
    have hA_diff : A z₁ - A z₂ =
        R ^ d * ∫ y : S d, F0 s x y * ψ (R • (y : Amb d)) ∂(surfMeasure d) := by
      have hF0_int := (F0_integrable_and_mean_zero hd hs0 hsd x).1
      have hi1 : Integrable (fun y : S d => F0 s x y * unitCap R z₁ t_mac (R • (y : Amb d))) (surfMeasure d) := by
        obtain ⟨y1, _, hy1⟩ := isCompact_univ.exists_isMaxOn ⟨z₁, Set.mem_univ z₁⟩
          ((unitCap_contDiff R z₁ t_mac).continuous.comp
            ((continuous_const (y := R)).smul continuous_subtype_val)).abs.continuousOn
        refine (hF0_int.norm.const_mul |unitCap R z₁ t_mac (R • (y1 : Amb d))|).mono'
          (hF0_int.aestronglyMeasurable.mul
            (((unitCap_contDiff R z₁ t_mac).continuous.comp
              ((continuous_const (y := R)).smul continuous_subtype_val)).aestronglyMeasurable))
          (ae_of_all _ fun y => by
            rw [norm_mul, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hy1 (Set.mem_univ y)) (abs_nonneg _))
      have hi2 : Integrable (fun y : S d => F0 s x y * unitCap R z₂ t_mac (R • (y : Amb d))) (surfMeasure d) := by
        obtain ⟨y2, _, hy2⟩ := isCompact_univ.exists_isMaxOn ⟨z₂, Set.mem_univ z₂⟩
          ((unitCap_contDiff R z₂ t_mac).continuous.comp
            ((continuous_const (y := R)).smul continuous_subtype_val)).abs.continuousOn
        refine (hF0_int.norm.const_mul |unitCap R z₂ t_mac (R • (y2 : Amb d))|).mono'
          (hF0_int.aestronglyMeasurable.mul
            (((unitCap_contDiff R z₂ t_mac).continuous.comp
              ((continuous_const (y := R)).smul continuous_subtype_val)).aestronglyMeasurable))
          (ae_of_all _ fun y => by
            rw [norm_mul, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hy2 (Set.mem_univ y)) (abs_nonneg _))
      dsimp only [A, ψ]
      simp_rw [mul_sub]
      rw [integral_sub hi1 hi2, mul_sub]
    rw [hA_diff]
    have hbd := hzm z₁ (T := 2 * t_mac) (B := 2 * C_uc * (2 : ℝ) ^ m * t_mac ^ (-(d : ℝ))) ψ
      (by linarith [htmac1']) (by dsimp only [t_mac]; linarith [mul_pos hcloc_pos hR]) (by positivity)
      hψ_cd hψ_supp hψ_int hψ_der
    refine hbd.trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) htmac_pos.le]
    have ht_alg : t_mac ^ (-(d : ℝ)) * t_mac ^ ((d : ℝ) - γ) = t_mac ^ (-γ) := by
      rw [← Real.rpow_add htmac_pos]; congr 1; ring
    calc C_zm * (2 * C_uc * (2 : ℝ) ^ m * t_mac ^ (-(d : ℝ))) *
          ((2 : ℝ) ^ ((d : ℝ) - γ) * t_mac ^ ((d : ℝ) - γ))
        = (C_zm * (2 * C_uc * (2 : ℝ) ^ m) * (2 : ℝ) ^ ((d : ℝ) - γ)) *
          (t_mac ^ (-(d : ℝ)) * t_mac ^ ((d : ℝ) - γ)) := by ring
      _ = C_hop * t_mac ^ (-γ) := by rw [ht_alg]
  -- Step 2: Chain bound |A(z₀) - A(z)| ≤ C_mac * t_mac^(-γ) for EVERY z : S d
  have hchain : ∀ z : S d, |A z₀ - A z| ≤ C_mac * t_mac ^ (-γ) := fun z => by
    obtain ⟨w, hw0, hw2M, hw_step⟩ := sphere_great_circle_chain hd z₀ z M hM1
    have htele : A z₀ - A z = ∑ k : Fin (2 * M), (A (w k.castSucc) - A (w k.succ)) := by
      have h1 : ∀ n : ℕ, (hn : n ≤ 2 * M) →
          A (w ⟨0, by omega⟩) - A (w ⟨n, by omega⟩) =
          ∑ k : Fin n, (A (w ⟨k.1, by omega⟩) - A (w ⟨k.1 + 1, by omega⟩)) := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hn
          rw [Fin.sum_univ_castSucc]
          have hih := ih (by omega)
          simp only [Fin.val_castSucc, Fin.val_last]
          linarith
      have h2 := h1 (2 * M) le_rfl
      rw [hw0, hw2M] at h2
      exact h2
    rw [htele]
    calc |∑ k : Fin (2 * M), (A (w k.castSucc) - A (w k.succ))|
        ≤ ∑ k : Fin (2 * M), |A (w k.castSucc) - A (w k.succ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (2 * M), (C_hop * t_mac ^ (-γ)) := Finset.sum_le_sum fun k _ => by
          have hk_dist : ‖(w k.castSucc : Amb d) - (w k.succ : Amb d)‖ ≤ c_loc / 4 := by
            rw [norm_sub_rev]; exact (hw_step k).trans h4M_le
          exact hhop (w k.castSucc) (w k.succ) hk_dist
      _ = ((2 * M : ℕ) : ℝ) * (C_hop * t_mac ^ (-γ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = C_mac * t_mac ^ (-γ) := by push_cast; dsimp only [C_mac]; ring
  -- Step 3: Average A(z) over z ∈ S d vanishes by Fubini + unitCap_symm + ∫ F0 = 0
  have hA_mean : ∫ z : S d, A z ∂(sigma d) = 0 := by
    have hF0_int := (F0_integrable_and_mean_zero hd hs0 hsd x).1
    have hF0_mean := (F0_integrable_and_mean_zero hd hs0 hsd x).2
    -- Joint continuity of (z, y) ↦ unitCap R z t_mac (R • y) gives uniform bound M_u
    have huc_cont : Continuous (fun p : S d × S d => unitCap R p.1 t_mac (R • (p.2 : Amb d))) := by
      have hcm_eq : ∀ z : S d, capMass R z t_mac = capMass R z₀ t_mac := fun z =>
        capMass_eq_of_sphere R z z₀ t_mac
      have heq : (fun p : S d × S d => unitCap R p.1 t_mac (R • (p.2 : Amb d))) =
          fun p : S d × S d => (capMass R z₀ t_mac)⁻¹ *
            Real.smoothTransition ((t_mac ^ 2 - ‖R • (p.2 : Amb d) - R • (p.1 : Amb d)‖ ^ 2) /
              (t_mac ^ 2 - (t_mac / 2) ^ 2)) := funext fun p => by
        unfold unitCap rawCap Part6bCapDiscrepancy.capCut; rw [hcm_eq p.1]
      rw [heq]
      refine continuous_const.mul (Real.smoothTransition.continuous.comp ?_)
      refine (continuous_const.sub ?_).div_const _
      exact (((continuous_const (y := R)).smul (continuous_subtype_val.comp continuous_snd)).sub
        ((continuous_const (y := R)).smul (continuous_subtype_val.comp continuous_fst))).norm.pow 2
    obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn ⟨(z₀, z₀), Set.mem_univ _⟩
      huc_cont.abs.continuousOn
    let M_u : ℝ := |unitCap R p0.1 t_mac (R • (p0.2 : Amb d))| + 1
    have hint_prod : Integrable (fun p : S d × S d =>
        F0 s x p.2 * unitCap R p.1 t_mac (R • (p.2 : Amb d))) ((sigma d).prod (surfMeasure d)) := by
      have hmeas : AEStronglyMeasurable (fun p : S d × S d =>
          F0 s x p.2 * unitCap R p.1 t_mac (R • (p.2 : Amb d))) ((sigma d).prod (surfMeasure d)) :=
        (hF0_int.aestronglyMeasurable.comp_snd (μ := sigma d)).mul huc_cont.aestronglyMeasurable
      have hdom : Integrable (fun p : S d × S d => M_u * ‖F0 s x p.2‖) ((sigma d).prod (surfMeasure d)) :=
        ((integrable_const (1 : ℝ)).mul_prod (hF0_int.norm.const_mul M_u)).congr (ae_of_all _ fun p => by simp)
      refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
      rw [norm_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hp0 (Set.mem_univ p)).trans (by linarith)) (abs_nonneg _)
    dsimp only [A]
    rw [integral_const_mul, integral_integral_swap hint_prod]
    have hinner : ∀ y : S d, ∫ z : S d, F0 s x y * unitCap R z t_mac (R • (y : Amb d)) ∂(sigma d) =
        F0 s x y * ((sphereArea d)⁻¹ * R ^ (-(d : ℝ))) := fun y => by
      rw [integral_const_mul, integral_sigma, smul_eq_mul]
      have hsym : ∫ z : S d, unitCap R z t_mac (R • (y : Amb d)) ∂(surfMeasure d) =
          ∫ z : S d, unitCap R y t_mac (R • (z : Amb d)) ∂(surfMeasure d) :=
        integral_congr_ae (ae_of_all _ fun z => unitCap_symm R z y t_mac)
      rw [hsym]
      have h1 := unitCap_integral_eq_one hd hR htmac_pos htmac_le_R y
      have h2 : ∫ z : S d, unitCap R y t_mac (R • (z : Amb d)) ∂(surfMeasure d) = R ^ (-(d : ℝ)) := by
        rw [Real.rpow_neg hR.le, Real.rpow_natCast]
        have h3 := congr_arg ((R ^ d)⁻¹ * ·) h1
        simp only [← mul_assoc, inv_mul_cancel₀ (pow_pos hR d).ne', one_mul, mul_one] at h3
        exact h3
      rw [h2]
    simp_rw [hinner]
    rw [integral_mul_const, hF0_mean, zero_mul, mul_zero]
  -- Step 4: Conclude |A(z₀)| = |∫ (A z₀ - A z) dσ| ≤ C_mac * t_mac^(-γ)
  have hA_cont : Continuous A :=
    integral_F0_mul_unitCap_continuous hd hs0 hsd x R t_mac z₀
  have hA_int : Integrable A (sigma d) :=
    hA_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAz0_eq : A z₀ = ∫ z : S d, (A z₀ - A z) ∂(sigma d) := by
    rw [integral_sub (integrable_const (A z₀)) hA_int, integral_const, probReal_univ, one_smul,
      hA_mean, sub_zero]
  change |A z₀| ≤ C_mac * t_mac ^ (-γ)
  rw [hAz0_eq]
  calc |∫ z : S d, (A z₀ - A z) ∂(sigma d)|
      ≤ ∫ z : S d, |A z₀ - A z| ∂(sigma d) := abs_integral_le_integral_abs
    _ ≤ ∫ _z : S d, (C_mac * t_mac ^ (-γ)) ∂(sigma d) :=
        integral_mono ((integrable_const _).sub hA_int).abs (integrable_const _) hchain
    _ = C_mac * t_mac ^ (-γ) := by rw [integral_const, probReal_univ, one_smul]

/-- Dyadic telescope bound on `unitCap R z T` for all `1 ≤ T ≤ (c_loc / 4) * R`. -/
private lemma dyadic_cap_potential_bound {d : ℕ} (hd : 2 ≤ d) (m : ℕ) {c_loc C_zm γ : ℝ}
    (hcloc_pos : 0 < c_loc) (hcloc_le : c_loc ≤ 1) (hCzm : 0 < C_zm) (hγ0 : 0 < γ) :
    ∃ C_dyad : ℝ, 0 < C_dyad ∧
      ∀ {s : ℝ}, 0 < s → s < (d : ℝ) → ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d},
        ZeroMeanPotBound d s N x m c_loc C_zm γ →
        let R := ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        let t_mac := (c_loc / 4) * R
        ∀ (z : S d) {T : ℝ}, 1 ≤ T → T ≤ t_mac →
          |R ^ d * ∫ y : S d, F0 s x y * unitCap R z T (R • (y : Amb d)) ∂(surfMeasure d)| ≤
            C_dyad * T ^ (-γ) := by
  obtain ⟨C_uc, hCuc, huc_der⟩ := unitCap_deriv_bound hd m
  obtain ⟨C_mac, hCmac, hmac⟩ := large_cap_potential_bound hd m hcloc_pos hcloc_le hCzm hγ0
  have h2γ_lt1 : (2 : ℝ) ^ (-γ) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hγ0)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-γ) := sub_pos.mpr h2γ_lt1
  let C_step : ℝ := C_zm * (C_uc * ((2 : ℝ) ^ (d + m) + 1))
  let C_dyad : ℝ := C_mac + C_step * (1 - (2 : ℝ) ^ (-γ))⁻¹
  refine ⟨C_dyad, by positivity, fun {s} hs0 hsd {N} hN {x} hzm z {T} hT1 hT_le => ?_⟩
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let t_mac : ℝ := (c_loc / 4) * R
  have hR : 0 < R := Part4bClippedEnergy.scaleR_pos hN
  have htmac1 : 1 ≤ t_mac := hT1.trans hT_le
  have htmac_le_R : t_mac ≤ R := by
    dsimp only [t_mac]
    exact mul_le_of_le_one_left hR.le (by linarith)
  let A : ℝ → ℝ := fun t =>
    R ^ d * ∫ y : S d, F0 s x y * unitCap R z t (R • (y : Amb d)) ∂(surfMeasure d)
  -- Single dyadic step: for 1 ≤ t₁ ≤ t₂ ≤ t_mac with t₂ ≤ 2 * t₁, |A t₁ - A t₂| ≤ C_step * t₁^(-γ)
  have hstep : ∀ {t₁ t₂ : ℝ}, 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 2 * t₁ → t₂ ≤ t_mac →
      |A t₁ - A t₂| ≤ C_step * t₁ ^ (-γ) := by
    intro t₁ t₂ ht1 ht12 ht21 ht2m
    have ht1_pos : 0 < t₁ := by linarith
    have ht2_pos : 0 < t₂ := by linarith
    have ht1R : t₁ ≤ R := ht12.trans (ht2m.trans htmac_le_R)
    have ht2R : t₂ ≤ R := ht2m.trans htmac_le_R
    let ψ : Amb d → ℝ := fun a => unitCap R z t₁ a - unitCap R z t₂ a
    have hψ_cd : ContDiff ℝ ∞ ψ := (unitCap_contDiff R z t₁).sub (unitCap_contDiff R z t₂)
    have hψ_supp : ∀ a : Amb d, t₂ < ‖a - R • (z : Amb d)‖ → ψ a = 0 := fun a ha => by
      simp [ψ, unitCap_eq_zero z ht1_pos (lt_of_le_of_lt ht12 ha), unitCap_eq_zero z ht2_pos ha]
    have hψ_int : ∫ y : S d, ψ (R • (y : Amb d)) ∂(surfMeasure d) = 0 := by
      have hc1 : Integrable (fun y : S d => unitCap R z t₁ (R • (y : Amb d))) (surfMeasure d) :=
        ((unitCap_contDiff R z t₁).continuous.comp
          ((continuous_const (y := R)).smul continuous_subtype_val)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hc2 : Integrable (fun y : S d => unitCap R z t₂ (R • (y : Amb d))) (surfMeasure d) :=
        ((unitCap_contDiff R z t₂).continuous.comp
          ((continuous_const (y := R)).smul continuous_subtype_val)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      dsimp only [ψ]
      rw [integral_sub hc1 hc2]
      have h1 := unitCap_integral_eq_one hd hR ht1_pos ht1R z
      have h2 := unitCap_integral_eq_one hd hR ht2_pos ht2R z
      have hEq : ∫ y : S d, unitCap R z t₁ (R • (y : Amb d)) ∂(surfMeasure d) =
          ∫ y : S d, unitCap R z t₂ (R • (y : Amb d)) ∂(surfMeasure d) :=
        mul_left_cancel₀ (pow_pos hR d).ne' (h1.trans h2.symm)
      rw [hEq, sub_self]
    have hψ_der : ∀ j ≤ m, ∀ a : Amb d,
        ‖iteratedFDeriv ℝ j ψ a‖ ≤ (C_uc * ((2 : ℝ) ^ (d + m) + 1) * t₂ ^ (-(d : ℝ))) * t₂ ^ (-(j : ℝ)) := by
      intro j hj a
      have hsub : iteratedFDeriv ℝ j (unitCap R z t₁ - unitCap R z t₂) a =
          iteratedFDeriv ℝ j (unitCap R z t₁) a - iteratedFDeriv ℝ j (unitCap R z t₂) a :=
        iteratedFDeriv_sub_apply (𝕜 := ℝ)
          ((unitCap_contDiff R z t₁).contDiffAt.of_le (by simp))
          ((unitCap_contDiff R z t₂).contDiffAt.of_le (by simp))
      have h1 := huc_der hR ht1_pos ht1R z j hj a
      have h2 := huc_der hR ht2_pos ht2R z j hj a
      have hpow_d : t₁ ^ (-(d : ℝ)) ≤ (2 : ℝ) ^ d * t₂ ^ (-(d : ℝ)) := by
        have ha2 : t₁ ^ (-(d : ℝ)) ≤ (t₂ / 2) ^ (-(d : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
            (neg_nonpos.mpr (Nat.cast_nonneg d))
        rw [Real.div_rpow ht2_pos.le (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, Real.rpow_natCast, mul_comm] at ha2
        exact ha2
      have hpow_j : t₁ ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ m * t₂ ^ (-(j : ℝ)) := by
        have ha2 : t₁ ^ (-(j : ℝ)) ≤ (t₂ / 2) ^ (-(j : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
            (neg_nonpos.mpr (Nat.cast_nonneg j))
        rw [Real.div_rpow ht2_pos.le (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, Real.rpow_natCast, mul_comm] at ha2
        have h2jm : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
        exact ha2.trans (mul_le_mul_of_nonneg_right h2jm (by positivity))
      have h1' : C_uc * t₁ ^ (-(d : ℝ)) * t₁ ^ (-(j : ℝ)) ≤
          C_uc * (2 : ℝ) ^ (d + m) * t₂ ^ (-(d : ℝ)) * t₂ ^ (-(j : ℝ)) := by
        calc C_uc * t₁ ^ (-(d : ℝ)) * t₁ ^ (-(j : ℝ))
            ≤ C_uc * ((2 : ℝ) ^ d * t₂ ^ (-(d : ℝ))) * ((2 : ℝ) ^ m * t₂ ^ (-(j : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_d hCuc.le) hpow_j (by positivity) (by positivity)
          _ = C_uc * ((2 : ℝ) ^ d * (2 : ℝ) ^ m) * t₂ ^ (-(d : ℝ)) * t₂ ^ (-(j : ℝ)) := by ring
          _ = C_uc * (2 : ℝ) ^ (d + m) * t₂ ^ (-(d : ℝ)) * t₂ ^ (-(j : ℝ)) := by rw [← pow_add]
      calc ‖iteratedFDeriv ℝ j ψ a‖
          = ‖iteratedFDeriv ℝ j (unitCap R z t₁) a - iteratedFDeriv ℝ j (unitCap R z t₂) a‖ := by
            rw [show ψ = unitCap R z t₁ - unitCap R z t₂ from rfl, hsub]
        _ ≤ ‖iteratedFDeriv ℝ j (unitCap R z t₁) a‖ + ‖iteratedFDeriv ℝ j (unitCap R z t₂) a‖ :=
            norm_sub_le _ _
        _ ≤ C_uc * (2 : ℝ) ^ (d + m) * t₂ ^ (-(d : ℝ)) * t₂ ^ (-(j : ℝ)) +
            C_uc * t₂ ^ (-(d : ℝ)) * t₂ ^ (-(j : ℝ)) := add_le_add (h1.trans h1') h2
        _ = (C_uc * ((2 : ℝ) ^ (d + m) + 1) * t₂ ^ (-(d : ℝ))) * t₂ ^ (-(j : ℝ)) := by ring
    have hA_diff : A t₁ - A t₂ =
        R ^ d * ∫ y : S d, F0 s x y * ψ (R • (y : Amb d)) ∂(surfMeasure d) := by
      have hF0_int := (F0_integrable_and_mean_zero hd hs0 hsd x).1
      have hi1 : Integrable (fun y : S d => F0 s x y * unitCap R z t₁ (R • (y : Amb d))) (surfMeasure d) := by
        obtain ⟨y1, _, hy1⟩ := isCompact_univ.exists_isMaxOn ⟨z, Set.mem_univ z⟩
          ((unitCap_contDiff R z t₁).continuous.comp
            ((continuous_const (y := R)).smul continuous_subtype_val)).abs.continuousOn
        refine (hF0_int.norm.const_mul |unitCap R z t₁ (R • (y1 : Amb d))|).mono'
          (hF0_int.aestronglyMeasurable.mul
            (((unitCap_contDiff R z t₁).continuous.comp
              ((continuous_const (y := R)).smul continuous_subtype_val)).aestronglyMeasurable))
          (ae_of_all _ fun y => by
            rw [norm_mul, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hy1 (Set.mem_univ y)) (abs_nonneg _))
      have hi2 : Integrable (fun y : S d => F0 s x y * unitCap R z t₂ (R • (y : Amb d))) (surfMeasure d) := by
        obtain ⟨y2, _, hy2⟩ := isCompact_univ.exists_isMaxOn ⟨z, Set.mem_univ z⟩
          ((unitCap_contDiff R z t₂).continuous.comp
            ((continuous_const (y := R)).smul continuous_subtype_val)).abs.continuousOn
        refine (hF0_int.norm.const_mul |unitCap R z t₂ (R • (y2 : Amb d))|).mono'
          (hF0_int.aestronglyMeasurable.mul
            (((unitCap_contDiff R z t₂).continuous.comp
              ((continuous_const (y := R)).smul continuous_subtype_val)).aestronglyMeasurable))
          (ae_of_all _ fun y => by
            rw [norm_mul, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hy2 (Set.mem_univ y)) (abs_nonneg _))
      dsimp only [A, ψ]; simp_rw [mul_sub]; rw [integral_sub hi1 hi2, mul_sub]
    rw [hA_diff]
    have ht2_cloc : t₂ ≤ c_loc * R := ht2m.trans (by dsimp only [t_mac]; linarith [mul_pos hcloc_pos hR])
    have hbd := hzm z (T := t₂) (B := C_uc * ((2 : ℝ) ^ (d + m) + 1) * t₂ ^ (-(d : ℝ))) ψ
      (by linarith) ht2_cloc (by positivity) hψ_cd hψ_supp hψ_int hψ_der
    have ht2_alg : t₂ ^ (-(d : ℝ)) * t₂ ^ ((d : ℝ) - γ) = t₂ ^ (-γ) := by
      rw [← Real.rpow_add ht2_pos]; congr 1; ring
    have ht2_le_t1 : t₂ ^ (-γ) ≤ t₁ ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos ht1_pos ht12 (by linarith)
    calc |R ^ d * ∫ y : S d, F0 s x y * ψ (R • (y : Amb d)) ∂(surfMeasure d)|
        ≤ C_zm * (C_uc * ((2 : ℝ) ^ (d + m) + 1) * t₂ ^ (-(d : ℝ))) * t₂ ^ ((d : ℝ) - γ) := hbd
      _ = C_step * (t₂ ^ (-(d : ℝ)) * t₂ ^ ((d : ℝ) - γ)) := by dsimp only [C_step]; ring
      _ = C_step * t₂ ^ (-γ) := by rw [ht2_alg]
      _ ≤ C_step * t₁ ^ (-γ) := mul_le_mul_of_nonneg_left ht2_le_t1 (by positivity)
  -- Induction on n such that t_mac ≤ 2^n * t
  have hind : ∀ n : ℕ, ∀ t : ℝ, 1 ≤ t → t ≤ t_mac → t_mac ≤ (2 : ℝ) ^ n * t →
      |A t| ≤ C_mac * t_mac ^ (-γ) + C_step * (1 - (2 : ℝ) ^ (-γ))⁻¹ * t ^ (-γ) := by
    intro n
    induction n with
    | zero =>
      intro t ht1 htm hge
      rw [pow_zero, one_mul] at hge
      have heq : t = t_mac := le_antisymm htm hge
      rw [heq]
      have hm := hmac hs0 hsd hN hzm htmac1 z
      change |A t_mac| ≤ _
      exact hm.trans (le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      intro t ht1 htm hge
      by_cases h2t : 2 * t ≤ t_mac
      · have hge' : t_mac ≤ (2 : ℝ) ^ n * (2 * t) := by
          rw [pow_succ] at hge; linarith
        have hih := ih (2 * t) (by linarith) h2t hge'
        have hst := hstep ht1 (by linarith) le_rfl h2t
        have htri : |A t| ≤ |A t - A (2 * t)| + |A (2 * t)| := by
          simpa using abs_add_le (A t - A (2 * t)) (A (2 * t))
        have hgeom : C_step * t ^ (-γ) + C_step * (1 - (2 : ℝ) ^ (-γ))⁻¹ * (2 * t) ^ (-γ) =
            C_step * (1 - (2 : ℝ) ^ (-γ))⁻¹ * t ^ (-γ) := by
          rw [Real.mul_rpow zero_le_two (by linarith)]
          have h1 : 1 + (1 - (2 : ℝ) ^ (-γ))⁻¹ * (2 : ℝ) ^ (-γ) = (1 - (2 : ℝ) ^ (-γ))⁻¹ := by
            field_simp [hden_pos.ne']; ring
          calc C_step * t ^ (-γ) + C_step * (1 - (2 : ℝ) ^ (-γ))⁻¹ * ((2 : ℝ) ^ (-γ) * t ^ (-γ))
              = C_step * (1 + (1 - (2 : ℝ) ^ (-γ))⁻¹ * (2 : ℝ) ^ (-γ)) * t ^ (-γ) := by ring
            _ = C_step * (1 - (2 : ℝ) ^ (-γ))⁻¹ * t ^ (-γ) := by rw [h1]
        linarith
      · push Not at h2t
        have hst := hstep ht1 htm h2t.le le_rfl
        have hm := hmac hs0 hsd hN hzm htmac1 z
        have htri : |A t| ≤ |A t - A t_mac| + |A t_mac| := by
          simpa using abs_add_le (A t - A t_mac) (A t_mac)
        have h1_le_inv : 1 ≤ (1 - (2 : ℝ) ^ (-γ))⁻¹ :=
          (one_le_inv₀ hden_pos).mpr (by linarith [Real.rpow_nonneg zero_le_two (-γ)])
        have hst' : C_step * t ^ (-γ) ≤ C_step * (1 - (2 : ℝ) ^ (-γ))⁻¹ * t ^ (-γ) := by
          calc C_step * t ^ (-γ) = C_step * 1 * t ^ (-γ) := by ring
            _ ≤ C_step * (1 - (2 : ℝ) ^ (-γ))⁻¹ * t ^ (-γ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_inv (by positivity)) (by positivity)
        change |A t| ≤ _
        linarith
  let n0 : ℕ := Nat.ceil (t_mac / T)
  have hpow_ge : t_mac ≤ (2 : ℝ) ^ n0 * T := by
    have h1 : t_mac / T ≤ (n0 : ℝ) := Nat.le_ceil _
    have h2 : (n0 : ℝ) ≤ (2 : ℝ) ^ n0 := by exact_mod_cast (Nat.lt_two_pow_self (n := n0)).le
    have h3 : t_mac / T ≤ (2 : ℝ) ^ n0 := h1.trans h2
    exact (div_le_iff₀ (by linarith : 0 < T)).mp h3
  have hres := hind n0 T hT1 hT_le hpow_ge
  have htmac_pow : t_mac ^ (-γ) ≤ T ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hT_le (by linarith)
  calc |A T| ≤ C_mac * t_mac ^ (-γ) + C_step * (1 - (2 : ℝ) ^ (-γ))⁻¹ * T ^ (-γ) := hres
    _ ≤ C_mac * T ^ (-γ) + C_step * (1 - (2 : ℝ) ^ (-γ))⁻¹ * T ^ (-γ) := by
        exact add_le_add (mul_le_mul_of_nonneg_left htmac_pow hCmac.le) le_rfl
    _ = C_dyad * T ^ (-γ) := by dsimp only [C_dyad]; ring

/-- General `C^∞` potential average bound (§15 Eq. 21) from `ZeroMeanPotBound` (Eq. 20). -/
theorem potential_bound_of_zero_mean_inf {d : ℕ} (hd : 2 ≤ d) (m : ℕ) {c_loc C_zm γ : ℝ}
    (hcloc_pos : 0 < c_loc) (hcloc_le : c_loc ≤ 1) (hCzm : 0 < C_zm) (hγ0 : 0 < γ) :
    ∃ C_inf : ℝ, 0 < C_inf ∧
      ∀ {s : ℝ}, 0 < s → s < (d : ℝ) → ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d},
        ZeroMeanPotBound d s N x m c_loc C_zm γ →
        let R := ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        ∀ (z : S d) {T B : ℝ} (ψ : Amb d → ℝ),
          1 ≤ T → T ≤ (c_loc / 4) * R → 0 ≤ B →
          ContDiff ℝ (⊤ : ℕ∞) ψ →
          (∀ a : Amb d, T < ‖a - R • (z : Amb d)‖ → ψ a = 0) →
          (∀ j ≤ m, ∀ a : Amb d, ‖iteratedFDeriv ℝ j ψ a‖ ≤ B * T ^ (-(j : ℝ))) →
          |R ^ d * ∫ y : S d, F0 s x y * ψ (R • (y : Amb d)) ∂(surfMeasure d)| ≤
            C_inf * B * T ^ ((d : ℝ) - γ) := by
  obtain ⟨_, c₂, _, hc₂, hcap⟩ := capArea_bounds hd
  obtain ⟨C_uc, hCuc, huc_der⟩ := unitCap_deriv_bound hd m
  obtain ⟨C_dyad, hCdyad, hdyad⟩ := dyadic_cap_potential_bound hd m hcloc_pos hcloc_le hCzm hγ0
  have hA_pos : 0 < sphereArea d := sphereArea_pos d
  let C_cap : ℝ := sphereArea d * c₂
  let C_inf : ℝ := C_zm * (1 + C_cap * C_uc) + C_cap * C_dyad
  refine ⟨C_inf, by positivity, fun {s} hs0 hsd {N} hN {x} hzm z {T B} ψ hT1 hT_le hB hψ_cd hψ_supp hψ_der => ?_⟩
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR : 0 < R := Part4bClippedEnergy.scaleR_pos hN
  have hT_pos : 0 < T := by linarith
  have hTR : T ≤ R := hT_le.trans (mul_le_of_le_one_left hR.le (by linarith))
  have hT_cloc : T ≤ c_loc * R := hT_le.trans (by linarith [mul_pos hcloc_pos hR])
  let μ_ψ : ℝ := R ^ d * ∫ y : S d, ψ (R • (y : Amb d)) ∂(surfMeasure d)
  have hμ_abs : |μ_ψ| ≤ C_cap * B * T ^ d := by
    have hψ_bd : ∀ a : Amb d, |ψ a| ≤ B := fun a => by
      have h0 := hψ_der 0 (Nat.zero_le m) a
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h0
      exact h0
    have hpt : ∀ y : S d, |ψ (R • (y : Amb d))| ≤
        (Metric.closedBall z (T / R)).indicator (fun _ => B) y := fun y => by
      by_cases hy : y ∈ Metric.closedBall z (T / R)
      · rw [Set.indicator_of_mem hy]; exact hψ_bd _
      · rw [Set.indicator_of_notMem hy]
        have hy_gt : T / R < ‖(y : Amb d) - (z : Amb d)‖ := by
          simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, not_le] using hy
        have hRd : T < ‖R • (y : Amb d) - R • (z : Amb d)‖ := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le, mul_comm]
          exact (div_lt_iff₀ hR).mp hy_gt
        rw [hψ_supp _ hRd, abs_zero]
    have hψ_int : Integrable (fun y : S d => ψ (R • (y : Amb d))) (surfMeasure d) :=
      (hψ_cd.continuous.comp ((continuous_const (y := R)).smul continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hind_int : Integrable ((Metric.closedBall z (T / R)).indicator (fun _ => B)) (surfMeasure d) :=
      (integrableOn_const (C := B) (measure_ne_top _ _)).integrable_indicator measurableSet_closedBall
    have hcb_eq : Metric.closedBall z (T / R) =
        {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ T / R} := by
      ext y; simp [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
    have hsig : sigma d (Metric.closedBall z (T / R)) =
        ENNReal.ofReal (capArea d (T / R) / capArea d 2) := by
      rw [hcb_eq]
      exact sigma_closedBall_eq_capArea hd z (by positivity : 0 ≤ T / R)
        ((div_le_iff₀ hR).mpr (by linarith))
    have hsurf : (surfMeasure d (Metric.closedBall z (T / R))).toReal =
        sphereArea d * (capArea d (T / R) / capArea d 2) := by
      have hsig_eq : (ENNReal.ofReal (sphereArea d))⁻¹ * surfMeasure d (Metric.closedBall z (T / R)) =
          ENNReal.ofReal (capArea d (T / R) / capArea d 2) := by
        have h1 : sigma d (Metric.closedBall z (T / R)) =
            (ENNReal.ofReal (sphereArea d))⁻¹ * surfMeasure d (Metric.closedBall z (T / R)) := by
          unfold sphereArea
          simp only [sigma, smul_apply, smul_eq_mul, Measure.real_def]
          rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
        rw [← h1, hsig]
      have h1 : surfMeasure d (Metric.closedBall z (T / R)) =
          ENNReal.ofReal (sphereArea d * (capArea d (T / R) / capArea d 2)) := by
        rw [ENNReal.ofReal_mul hA_pos.le, ← hsig_eq, ← mul_assoc,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hA_pos).ne' ENNReal.ofReal_ne_top, one_mul]
      rw [h1, ENNReal.toReal_ofReal (mul_nonneg hA_pos.le
        (div_nonneg (capArea_nonneg hd (by positivity) ((div_le_iff₀ hR).mpr (by linarith)))
          (capArea_two_pos hd).le))]
    have hcap_hi := (hcap (T / R) (by positivity) ((div_le_iff₀ hR).mpr (by linarith))).2
    dsimp only [μ_ψ]
    rw [abs_mul, abs_of_pos (pow_pos hR d)]
    calc R ^ d * |∫ y : S d, ψ (R • (y : Amb d)) ∂(surfMeasure d)|
        ≤ R ^ d * ∫ y : S d, |ψ (R • (y : Amb d))| ∂(surfMeasure d) :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (pow_nonneg hR.le d)
      _ ≤ R ^ d * ∫ y : S d, (Metric.closedBall z (T / R)).indicator (fun _ => B) y ∂(surfMeasure d) :=
          mul_le_mul_of_nonneg_left (integral_mono hψ_int.abs hind_int hpt) (pow_nonneg hR.le d)
      _ = R ^ d * ((surfMeasure d (Metric.closedBall z (T / R))).toReal * B) := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real_def]
      _ ≤ R ^ d * ((sphereArea d * (c₂ * (T / R) ^ d)) * B) := by
          rw [hsurf]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcap_hi hA_pos.le) hB) (pow_nonneg hR.le d)
      _ = C_cap * B * T ^ d := by
          dsimp only [C_cap]; rw [div_pow]; field_simp [(pow_pos hR d).ne']
  let ψ0 : Amb d → ℝ := fun a => ψ a - μ_ψ * unitCap R z T a
  have hψ0_cd : ContDiff ℝ ∞ ψ0 := hψ_cd.sub (contDiff_const.mul (unitCap_contDiff R z T))
  have hψ0_supp : ∀ a : Amb d, T < ‖a - R • (z : Amb d)‖ → ψ0 a = 0 := fun a ha => by
    simp [ψ0, hψ_supp a ha, unitCap_eq_zero z hT_pos ha]
  have hψ0_int : ∫ y : S d, ψ0 (R • (y : Amb d)) ∂(surfMeasure d) = 0 := by
    have hψ_i : Integrable (fun y : S d => ψ (R • (y : Amb d))) (surfMeasure d) :=
      (hψ_cd.continuous.comp ((continuous_const (y := R)).smul continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have huc_i : Integrable (fun y : S d => unitCap R z T (R • (y : Amb d))) (surfMeasure d) :=
      ((unitCap_contDiff R z T).continuous.comp
        ((continuous_const (y := R)).smul continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp only [ψ0]
    rw [integral_sub hψ_i (huc_i.const_mul μ_ψ), integral_const_mul]
    have h1 := unitCap_integral_eq_one hd hR hT_pos hTR z
    apply mul_left_cancel₀ (pow_pos hR d).ne'
    rw [mul_zero, mul_sub, show R ^ d * (μ_ψ * ∫ y : S d, unitCap R z T (R • (y : Amb d)) ∂(surfMeasure d)) =
        μ_ψ * (R ^ d * ∫ y : S d, unitCap R z T (R • (y : Amb d)) ∂(surfMeasure d)) by ring, h1, mul_one]
    dsimp only [μ_ψ]; ring
  have hψ0_der : ∀ j ≤ m, ∀ a : Amb d,
      ‖iteratedFDeriv ℝ j ψ0 a‖ ≤ ((1 + C_cap * C_uc) * B) * T ^ (-(j : ℝ)) := by
    intro j hj a
    have hsub : iteratedFDeriv ℝ j (ψ - (fun b => μ_ψ • unitCap R z T b)) a =
        iteratedFDeriv ℝ j ψ a - iteratedFDeriv ℝ j (fun b => μ_ψ • unitCap R z T b) a :=
      iteratedFDeriv_sub_apply (𝕜 := ℝ)
        (hψ_cd.contDiffAt.of_le (by simp))
        ((contDiff_const.mul (unitCap_contDiff R z T)).contDiffAt.of_le (by simp))
    have hsmul := iteratedFDeriv_const_smul_apply' (x := a) (a := μ_ψ)
      ((unitCap_contDiff R z T).contDiffAt.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))
    have h1 := hψ_der j hj a
    have h2 := huc_der hR hT_pos hTR z j hj a
    have hTd_cancel : T ^ d * T ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_natCast T d, ← Real.rpow_add hT_pos, add_neg_cancel, Real.rpow_zero]
    calc ‖iteratedFDeriv ℝ j ψ0 a‖
        = ‖iteratedFDeriv ℝ j ψ a - μ_ψ • iteratedFDeriv ℝ j (unitCap R z T) a‖ := by
          rw [show ψ0 = ψ - (fun b => μ_ψ • unitCap R z T b) from rfl, hsub, hsmul]
      _ ≤ ‖iteratedFDeriv ℝ j ψ a‖ + |μ_ψ| * ‖iteratedFDeriv ℝ j (unitCap R z T) a‖ := by
          have := norm_sub_le (iteratedFDeriv ℝ j ψ a) (μ_ψ • iteratedFDeriv ℝ j (unitCap R z T) a)
          rwa [norm_smul, Real.norm_eq_abs] at this
      _ ≤ B * T ^ (-(j : ℝ)) + (C_cap * B * T ^ d) * (C_uc * T ^ (-(d : ℝ)) * T ^ (-(j : ℝ))) := by
          exact add_le_add h1 (mul_le_mul hμ_abs h2 (norm_nonneg _) (by positivity))
      _ = B * T ^ (-(j : ℝ)) + C_cap * C_uc * B * (T ^ d * T ^ (-(d : ℝ))) * T ^ (-(j : ℝ)) := by ring
      _ = ((1 + C_cap * C_uc) * B) * T ^ (-(j : ℝ)) := by rw [hTd_cancel]; ring
  have hF0_int := (F0_integrable_and_mean_zero hd hs0 hsd x).1
  have hsplit_ψ : R ^ d * ∫ y : S d, F0 s x y * ψ (R • (y : Amb d)) ∂(surfMeasure d) =
      (R ^ d * ∫ y : S d, F0 s x y * ψ0 (R • (y : Amb d)) ∂(surfMeasure d)) +
      μ_ψ * (R ^ d * ∫ y : S d, F0 s x y * unitCap R z T (R • (y : Amb d)) ∂(surfMeasure d)) := by
    have hi0 : Integrable (fun y : S d => F0 s x y * ψ0 (R • (y : Amb d))) (surfMeasure d) := by
      obtain ⟨y0, _, hy0⟩ := isCompact_univ.exists_isMaxOn ⟨z, Set.mem_univ z⟩
        (hψ0_cd.continuous.comp ((continuous_const (y := R)).smul continuous_subtype_val)).abs.continuousOn
      refine (hF0_int.norm.const_mul |ψ0 (R • (y0 : Amb d))|).mono'
        (hF0_int.aestronglyMeasurable.mul
          ((hψ0_cd.continuous.comp ((continuous_const (y := R)).smul continuous_subtype_val)).aestronglyMeasurable))
        (ae_of_all _ fun y => by
          rw [norm_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hy0 (Set.mem_univ y)) (abs_nonneg _))
    have hiuc : Integrable (fun y : S d => F0 s x y * unitCap R z T (R • (y : Amb d))) (surfMeasure d) := by
      obtain ⟨y1, _, hy1⟩ := isCompact_univ.exists_isMaxOn ⟨z, Set.mem_univ z⟩
        ((unitCap_contDiff R z T).continuous.comp
          ((continuous_const (y := R)).smul continuous_subtype_val)).abs.continuousOn
      refine (hF0_int.norm.const_mul |unitCap R z T (R • (y1 : Amb d))|).mono'
        (hF0_int.aestronglyMeasurable.mul
          (((unitCap_contDiff R z T).continuous.comp
            ((continuous_const (y := R)).smul continuous_subtype_val)).aestronglyMeasurable))
        (ae_of_all _ fun y => by
          rw [norm_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hy1 (Set.mem_univ y)) (abs_nonneg _))
    have hpt_eq : (fun y : S d => F0 s x y * ψ (R • (y : Amb d))) =
        fun y : S d => F0 s x y * ψ0 (R • (y : Amb d)) +
          μ_ψ * (F0 s x y * unitCap R z T (R • (y : Amb d))) := funext fun y => by
      dsimp only [ψ0]; ring
    rw [hpt_eq, integral_add hi0 (hiuc.const_mul μ_ψ), integral_const_mul]; ring
  rw [hsplit_ψ]
  have hbd0 := hzm z (T := T) (B := (1 + C_cap * C_uc) * B) ψ0 hT1 hT_cloc (by positivity)
    hψ0_cd hψ0_supp hψ0_int hψ0_der
  have hbd_cap := hdyad hs0 hsd hN hzm z hT1 hT_le
  have hTd_γ : T ^ d * T ^ (-γ) = T ^ ((d : ℝ) - γ) := by
    rw [← Real.rpow_natCast T d, ← Real.rpow_add hT_pos]; congr 1
  calc |(R ^ d * ∫ y : S d, F0 s x y * ψ0 (R • (y : Amb d)) ∂(surfMeasure d)) +
          μ_ψ * (R ^ d * ∫ y : S d, F0 s x y * unitCap R z T (R • (y : Amb d)) ∂(surfMeasure d))|
      ≤ |R ^ d * ∫ y : S d, F0 s x y * ψ0 (R • (y : Amb d)) ∂(surfMeasure d)| +
          |μ_ψ| * |R ^ d * ∫ y : S d, F0 s x y * unitCap R z T (R • (y : Amb d)) ∂(surfMeasure d)| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ C_zm * ((1 + C_cap * C_uc) * B) * T ^ ((d : ℝ) - γ) +
          (C_cap * B * T ^ d) * (C_dyad * T ^ (-γ)) := by
        exact add_le_add hbd0 (mul_le_mul hμ_abs hbd_cap (abs_nonneg _) (by positivity))
    _ = C_zm * (1 + C_cap * C_uc) * B * T ^ ((d : ℝ) - γ) +
          C_cap * C_dyad * B * (T ^ d * T ^ (-γ)) := by ring
    _ = C_inf * B * T ^ ((d : ℝ) - γ) := by rw [hTd_γ]; dsimp only [C_inf]; ring

/-! ### 4. Ambient `C^∞` Mollifier and Finite-Regularity Upgrade (`ContDiff ℝ (m_v + 1)`) -/

/-- Normalized `C^∞` radial mollifier on `Amb d` supported in `closedBall 0 δ`. -/
private noncomputable def mollKernel (d : ℕ) (δ : ℝ) (u : Amb d) : ℝ :=
  let raw : Amb d → ℝ := Part6bCapDiscrepancy.capCut (0 : Amb d) (1 / 2) 1
  let M : ℝ := ∫ v : Amb d, raw v
  (M * δ ^ (d + 1))⁻¹ * raw (δ⁻¹ • u)

private lemma mollKernel_raw_mass_pos (d : ℕ) :
    0 < ∫ v : Amb d, Part6bCapDiscrepancy.capCut (0 : Amb d) (1 / 2) 1 v := by
  let raw : Amb d → ℝ := Part6bCapDiscrepancy.capCut (0 : Amb d) (1 / 2) 1
  have hraw_supp : HasCompactSupport raw :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Amb d) 1) fun v hv => by
      by_contra hnot
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact hv (Part6bCapDiscrepancy.capCut_eq_zero (0 : Amb d) (by norm_num) (by norm_num)
        (by rw [sub_zero]; exact hnot.le))
  have hraw_int : Integrable raw volume :=
    (Part6bCapDiscrepancy.capCut_contDiff _ _ _).continuous.integrable_of_hasCompactSupport hraw_supp
  have hind_int : Integrable ((Metric.ball (0 : Amb d) (1 / 2)).indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hpt : ∀ v : Amb d, (Metric.ball (0 : Amb d) (1 / 2)).indicator (fun _ => (1 : ℝ)) v ≤ raw v := fun v => by
    by_cases hv : v ∈ Metric.ball (0 : Amb d) (1 / 2)
    · rw [Set.indicator_of_mem hv]
      have h1 : ‖v - (0 : Amb d)‖ ≤ 1 / 2 := by
        rw [sub_zero]; exact (by simpa [Metric.mem_ball, dist_zero_right] using hv : _ < _).le
      exact (Part6bCapDiscrepancy.capCut_eq_one (0 : Amb d) (by norm_num) (by norm_num) h1).ge
    · rw [Set.indicator_of_notMem hv]; exact Part6bCapDiscrepancy.capCut_nonneg _ _ _ _
  have hmono := integral_mono hind_int hraw_int hpt
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hmono
  have hpos : 0 < (volume (Metric.ball (0 : Amb d) (1 / 2))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  exact lt_of_lt_of_le hpos hmono

private lemma mollKernel_props {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollKernel d δ) ∧
    HasCompactSupport (mollKernel d δ) ∧
    (∀ u : Amb d, 0 ≤ mollKernel d δ u) ∧
    (∀ u : Amb d, δ ≤ ‖u‖ → mollKernel d δ u = 0) ∧
    (∫ u : Amb d, mollKernel d δ u = 1) := by
  have hM : 0 < ∫ v : Amb d, Part6bCapDiscrepancy.capCut (0 : Amb d) (1 / 2) 1 v :=
    mollKernel_raw_mass_pos d
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (mollKernel d δ) :=
    contDiff_const.mul ((Part6bCapDiscrepancy.capCut_contDiff _ _ _).comp (contDiff_id.const_smul δ⁻¹))
  have hzero : ∀ u : Amb d, δ ≤ ‖u‖ → mollKernel d δ u = 0 := fun u hu => by
    unfold mollKernel; dsimp only
    have h1 : 1 ≤ ‖δ⁻¹ • u - (0 : Amb d)‖ := by
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), inv_mul_eq_div,
        one_le_div hδ]
      exact hu
    rw [Part6bCapDiscrepancy.capCut_eq_zero (0 : Amb d) (by norm_num) (by norm_num) h1, mul_zero]
  have hsupp : HasCompactSupport (mollKernel d δ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Amb d) δ) fun u hu => by
      by_contra hnot
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact hu (hzero u hnot.le)
  have hnn : ∀ u : Amb d, 0 ≤ mollKernel d δ u := fun u =>
    mul_nonneg (inv_nonneg.mpr (by positivity)) (Part6bCapDiscrepancy.capCut_nonneg _ _ _ _)
  have hint1 : ∫ u : Amb d, mollKernel d δ u = 1 := by
    unfold mollKernel
    rw [integral_const_mul]
    have hcomp := Measure.integral_comp_smul (μ := (volume : Measure (Amb d)))
      (Part6bCapDiscrepancy.capCut (0 : Amb d) (1 / 2) 1) δ⁻¹
    simp only [Amb, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hcomp
    have hfac : |(δ⁻¹ ^ (d + 1))⁻¹| = δ ^ (d + 1) := by
      rw [inv_pow, inv_inv, abs_of_pos (pow_pos hδ (d + 1))]
    rw [hfac] at hcomp
    rw [hcomp]
    field_simp [hM.ne', (pow_pos hδ (d + 1)).ne']
  exact ⟨hcd, hsupp, hnn, hzero, hint1⟩

/-- Inductive `iteratedFDeriv` norm bound for convolution `ρ ⋆[lsmul] g` with ZERO `δ`-blowup. -/
private lemma norm_iteratedFDeriv_conv_le {d : ℕ}
    {ρ : Amb d → ℝ} (hρ_cont : Continuous ρ) (hρ_nn : ∀ t, 0 ≤ ρ t) (hρ_int1 : ∫ t, ρ t = 1)
    (hρ_int : Integrable ρ volume)
    (j : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {g : Amb d → F}, ContDiff ℝ (j : ℕ) g → HasCompactSupport g →
      ∀ {M : ℝ}, (∀ x : Amb d, ‖iteratedFDeriv ℝ j g x‖ ≤ M) →
        ∀ a : Amb d, ‖iteratedFDeriv ℝ j (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) a‖ ≤ M := by
  induction j with
  | zero =>
    intro F _ _ _ g hg_cd hg_supp M hM a
    rw [norm_iteratedFDeriv_zero]
    have hM0 : ∀ x : Amb d, ‖g x‖ ≤ M := fun x => by
      have h := hM x; rwa [norm_iteratedFDeriv_zero] at h
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM0 0)
    change ‖∫ t : Amb d, ρ t • g (a - t)‖ ≤ M
    have hpt : ∀ t : Amb d, ‖ρ t • g (a - t)‖ ≤ M * ρ t := fun t => by
      rw [norm_smul, Real.norm_of_nonneg (hρ_nn t), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM0 (a - t)) (hρ_nn t)
    calc ‖∫ t : Amb d, ρ t • g (a - t)‖
        ≤ ∫ t : Amb d, ‖ρ t • g (a - t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : Amb d, M * ρ t := by
          refine integral_mono ?_ (hρ_int.const_mul M) hpt
          exact (hρ_int.const_mul M).mono'
            ((hρ_cont.smul (hg_cd.continuous.comp (continuous_const.sub continuous_id))).norm.aestronglyMeasurable)
            (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt t)
      _ = M := by rw [integral_const_mul, hρ_int1, mul_one]
  | succ j ih =>
    intro F _ _ _ g hg_cd hg_supp M hM a
    have hnorm_eq : ∀ h : Amb d → F, ‖iteratedFDeriv ℝ (j + 1) h a‖ = ‖iteratedFDeriv ℝ j (fderiv ℝ h) a‖ :=
      fun h => by rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
    rw [hnorm_eq]
    have hfd_conv : fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
        ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fderiv ℝ g) := by
      funext x
      have hfd := hg_supp.hasFDerivAt_convolution_right (μ := (volume : Measure (Amb d)))
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
        (hρ_cont.locallyIntegrable (μ := (volume : Measure (Amb d))))
        (hg_cd.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))) x
      rw [hfd.fderiv]
      change ∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompR (Amb d))
          (ρ t) (fderiv ℝ g (x - t)) =
        ∫ t, (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (Amb d →L[ℝ] F) →L[ℝ] (Amb d →L[ℝ] F))
          (ρ t) (fderiv ℝ g (x - t))
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      ext v; rfl
    rw [hfd_conv]
    have hfg_cd : ContDiff ℝ (j : ℕ) (fderiv ℝ g) :=
      hg_cd.fderiv_right (by exact_mod_cast le_rfl)
    have hfg_supp : HasCompactSupport (fderiv ℝ g) := hg_supp.fderiv ℝ
    exact ih hfg_cd hfg_supp (fun x => by
      have hx := hM x
      rwa [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map] at hx) a

/-- Local `L^1` bound on `|F0|` over a cap of radius `r * h0 d N` (`1 ≤ r`, `r * h0 d N ≤ 2`). -/
private lemma F0_cap_L1_bound {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) :
    ∃ C_L1 : ℝ, 0 < C_L1 ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d), IsMinimizer d s N x →
        ∀ (z : S d) {r : ℝ}, 1 ≤ r → r * h0 d N ≤ 2 →
          (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) ^ d *
            ∫ y in {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ r * h0 d N},
              |F0 s x y| ∂(surfMeasure d) ≤ C_L1 * r ^ d := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨_, C_loc, _, _, hCloc, _, hF0_bds⟩ := F0_anchor_local_and_tail_bounds hd hs_gt hsd
  obtain ⟨C_pb, hCpb, hpb⟩ := packing_card_le_ball hd
  refine ⟨C_pb * C_loc, by positivity, fun N hN x hmin z {r} hr1 hr2 => ?_⟩
  have hh0_pos : 0 < h0 d N := h0_pos (by omega)
  have hh0_le1 : h0 d N ≤ 1 := h0_le_one (by omega)
  have hF0_int := (F0_integrable_and_mean_zero hd hs0 hsd x).1
  have hloc := (hF0_bds N hN x hmin).2.1
  let capR : Set (S d) := {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ r * h0 d N}
  obtain ⟨Q, hQ_sub, hQ_sep, hQ_cov⟩ := exists_maximal_net hd capR hh0_pos (by linarith)
  have hQ_card : (Q.card : ℝ) ≤ C_pb * r ^ d := by
    have h1 := hpb z (h0 d N) (r * h0 d N) Q hh0_pos (by linarith)
      (by nlinarith only [hr1, hh0_pos]) hQ_sub hQ_sep
    rwa [mul_div_cancel_right₀ _ hh0_pos.ne'] at h1
  have hcov_R : capR ⊆ ⋃ p ∈ Q, {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h0 d N} := by
    intro y hy
    obtain ⟨p, hp, hd'⟩ := hQ_cov y hy
    exact Set.mem_biUnion hp (by simpa [Subtype.dist_eq, dist_eq_norm] using hd'.le)
  have hsum_le : ∫ y in capR, |F0 s x y| ∂(surfMeasure d) ≤
      ∑ p ∈ Q, ∫ y in {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h0 d N}, |F0 s x y| ∂(surfMeasure d) := by
    have hs1 := setIntegral_mono_set hF0_int.abs.integrableOn (ae_of_all _ fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall hcov_R)
    refine hs1.trans ?_
    clear hs1 hcov_R hQ_sub hQ_sep hQ_cov hQ_card
    induction Q using Finset.induction_on with
    | empty => simp
    | insert a P ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      let Sa : Set (S d) := {y : S d | ‖(y : Amb d) - (a : Amb d)‖ ≤ h0 d N}
      let SP : Set (S d) := ⋃ p ∈ P, {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h0 d N}
      have hSa_m : MeasurableSet Sa :=
        measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
      have hSP_m : MeasurableSet SP := Finset.measurableSet_biUnion P fun p _ =>
        measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
      have huni : Sa ∪ SP = Sa ∪ (SP \ Sa) := by ext y; simp
      rw [huni, setIntegral_union disjoint_sdiff_self_right (hSP_m.diff hSa_m)
          hF0_int.abs.integrableOn hF0_int.abs.integrableOn]
      have hle := setIntegral_mono_set (s := SP \ Sa) (t := SP)
        hF0_int.abs.integrableOn (ae_of_all _ fun _ => abs_nonneg _) (Filter.Eventually.of_forall Set.sdiff_subset)
      exact add_le_add le_rfl (hle.trans ih)
  have hRd_eq : (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) ^ d = (h0 d N) ^ (-(d : ℝ)) := by
    rw [Part4bClippedEnergy.scaleR_pow_d (by omega) hN, Real.rpow_neg hh0_pos.le, Real.rpow_natCast,
      h0_pow_d (by omega) (by omega), inv_inv]
  rw [hRd_eq]
  calc (h0 d N) ^ (-(d : ℝ)) * ∫ y in capR, |F0 s x y| ∂(surfMeasure d)
      ≤ (h0 d N) ^ (-(d : ℝ)) * ∑ p ∈ Q,
          ∫ y in {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h0 d N}, |F0 s x y| ∂(surfMeasure d) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hh0_pos.le _)
    _ = ∑ p ∈ Q, (h0 d N) ^ (-(d : ℝ)) *
          ∫ y in {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h0 d N}, |F0 s x y| ∂(surfMeasure d) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _p ∈ Q, C_loc := Finset.sum_le_sum fun p _ => hloc p
    _ = (Q.card : ℝ) * C_loc := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_pb * r ^ d) * C_loc := mul_le_mul_of_nonneg_right hQ_card hCloc.le
    _ = C_pb * C_loc * r ^ d := by ring

/-- Main Theorem of §15 `(20) → (21)`: from the spherical divergence bound for `C^(m_v)` tangent
vector fields, deduce the potential average bound `|R^d * ∫ F0 * ψ| ≤ C_pot * B * T^(d - γ)`
for ALL `N ≥ 2`, ALL minimizers `x`, ALL `1 ≤ T ≤ c_pot * R`, and ALL finite-regularity
`ContDiff ℝ (m_v + 1)` test functions `ψ : Amb d → ℝ`. -/
theorem potential_bound_of_div_bound {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (m_v : ℕ) {γ C_div : ℝ} (hγ0 : 0 < γ) (hCdiv : 0 < C_div) :
    ∃ (c_pot C_pot : ℝ), 0 < c_pot ∧ c_pot ≤ Part6aDivInv.c_div d / 8 ∧ 0 < C_pot ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → S d}, IsMinimizer d s N x →
        (∀ (z : S d) {T B : ℝ} (v : Amb d → Amb d),
          let R := ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
          1 ≤ T → T ≤ 3 * R → 0 ≤ B →
          ContDiff ℝ (m_v : ℕ) v →
          (∀ a : Amb d, T < ‖a - R • (z : Amb d)‖ → v a = 0) →
          (∀ y : S d, ⟪v (R • (y : Amb d)), (y : Amb d)⟫ = 0) →
          (∀ j ≤ m_v, ∀ a : Amb d, ‖iteratedFDeriv ℝ j v a‖ ≤ B * T ^ (1 - (j : ℝ))) →
          |R ^ d * ∫ y : S d, F0 s x y * sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d)| ≤
            C_div * B * T ^ ((d : ℝ) - γ)) →
        let R := ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        ∀ (z : S d) {T B : ℝ} (ψ : Amb d → ℝ),
          1 ≤ T → T ≤ c_pot * R → 0 ≤ B →
          ContDiff ℝ ((m_v + 1 : ℕ) : ℕ∞) ψ →
          (∀ a : Amb d, T < ‖a - R • (z : Amb d)‖ → ψ a = 0) →
          (∀ j ≤ m_v + 1, ∀ a : Amb d, ‖iteratedFDeriv ℝ j ψ a‖ ≤ B * T ^ (-(j : ℝ))) →
          |R ^ d * ∫ y : S d, F0 s x y * ψ (R • (y : Amb d)) ∂(surfMeasure d)| ≤
            C_pot * B * T ^ ((d : ℝ) - γ) := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsqd_ge1 : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ d by omega))
  obtain ⟨c_loc, C_zm, hcloc_pos, hcloc_le, hCzm_pos, hzm_of_div⟩ :=
    zeroMeanPotBound_of_div_bound hd m_v hγ0 hCdiv
  have hcloc_le1 : c_loc ≤ 1 := by
    have hcea1 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
      unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
      have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
        calc Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ Real.sqrt 1 :=
              Real.sqrt_le_sqrt ((Part4aEqualAreaAndDiv.delta_ea_le d hd).trans (by norm_num))
          _ = 1 := Real.sqrt_one
      linarith
    have hcd1 : Part6aDivInv.c_div d ≤ 1 := by
      unfold Part6aDivInv.c_div; rw [div_le_one (by positivity)]; linarith
    exact hcloc_le.trans hcd1
  obtain ⟨C_inf, hCinf_pos, hinf⟩ :=
    potential_bound_of_zero_mean_inf hd (m_v + 1) hcloc_pos hcloc_le1 hCzm_pos hγ0
  obtain ⟨C_L1, hCL1_pos, hL1⟩ := F0_cap_L1_bound hd hs_gt hsd
  let c_pot : ℝ := c_loc / 8
  have hcpot_pos : 0 < c_pot := by positivity
  let C_pot : ℝ := C_inf * (2 : ℝ) ^ (m_v + 1) * (2 : ℝ) ^ ((d : ℝ) - γ) + C_L1 * (2 : ℝ) ^ d
  refine ⟨c_pot, C_pot, hcpot_pos, by dsimp only [c_pot]; linarith, by positivity,
    fun {N} hN {x} hmin hdiv z {T B} ψ hT1 hT_le hB hψ_cd hψ_supp hψ_der => ?_⟩
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR : 0 < R := Part4bClippedEnergy.scaleR_pos hN
  have hT_pos : 0 < T := by linarith
  have hzm := hzm_of_div hN hdiv
  -- Mollify ψ at scale δ := min (T / 2) (T * T^(-γ)) so ψ_sm is C^∞, supported in 2*T, zero δ-blowup!
  let δ : ℝ := min (T / 2) (T * T ^ (-γ))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_half : δ ≤ T / 2 := min_le_left _ _
  have hδ_le_pow : δ ≤ T * T ^ (-γ) := min_le_right _ _
  let ρ : Amb d → ℝ := mollKernel d δ
  obtain ⟨hρ_cd, hρ_supp, hρ_nn, hρ_zero, hρ_int1⟩ := mollKernel_props (d := d) hδ_pos
  have hρ_int : Integrable ρ volume := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_supp
  have hψ_supp_c : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (R • (z : Amb d)) T) fun a ha => by
      by_contra hnot
      simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
      exact ha (hψ_supp a hnot)
  let ψ_sm : Amb d → ℝ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
  have hψsm_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_sm :=
    hρ_supp.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ_cd hψ_cd.continuous.locallyIntegrable
  have hψsm_supp : ∀ a : Amb d, 2 * T < ‖a - R • (z : Amb d)‖ → ψ_sm a = 0 := fun a ha => by
    change ∫ t : Amb d, ρ t • ψ (a - t) = 0
    refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
    change ρ t • ψ (a - t) = 0
    by_cases ht : δ ≤ ‖t‖
    · dsimp only [ρ]; rw [hρ_zero t ht, zero_smul]
    · push Not at ht
      have hfar : T < ‖(a - t) - R • (z : Amb d)‖ := by
        have htri : ‖a - R • (z : Amb d)‖ ≤ ‖(a - t) - R • (z : Amb d)‖ + ‖t‖ := by
          rw [show a - R • (z : Amb d) = ((a - t) - R • (z : Amb d)) + t by abel]
          exact norm_add_le _ _
        linarith
      rw [hψ_supp (a - t) hfar, smul_zero]
  have hψsm_der : ∀ j ≤ m_v + 1, ∀ a : Amb d,
      ‖iteratedFDeriv ℝ j ψ_sm a‖ ≤ ((2 : ℝ) ^ (m_v + 1) * B) * (2 * T) ^ (-(j : ℝ)) := fun j hj a => by
    have h1 := norm_iteratedFDeriv_conv_le hρ_cd.continuous hρ_nn hρ_int1 hρ_int j
      (hψ_cd.of_le (by exact_mod_cast hj)) hψ_supp_c (hψ_der j hj) a
    have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ (m_v + 1) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
    have hpow : T ^ (-(j : ℝ)) = (2 : ℝ) ^ (j : ℝ) * (2 * T) ^ (-(j : ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hT_pos.le, ← mul_assoc,
        ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    calc ‖iteratedFDeriv ℝ j ψ_sm a‖ ≤ B * T ^ (-(j : ℝ)) := h1
      _ = ((2 : ℝ) ^ (j : ℝ) * B) * (2 * T) ^ (-(j : ℝ)) := by rw [hpow]; ring
      _ ≤ ((2 : ℝ) ^ (m_v + 1) * B) * (2 * T) ^ (-(j : ℝ)) := by gcongr
  -- Pointwise error |ψ a - ψ_sm a| ≤ B * T^(-γ) via MVT on ψ
  have hdiff_pt : ∀ a : Amb d, |ψ a - ψ_sm a| ≤ B * T ^ (-γ) := fun a => by
    have hLip : ∀ t : Amb d, ‖ψ a - ψ (a - t)‖ ≤ (B * T⁻¹) * ‖t‖ := fun t => by
      have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ψ) (C := B * T⁻¹)
        (fun x _ => (hψ_cd.differentiable (by simp)).differentiableAt)
        (fun x _ => by
          have hd1 := hψ_der 1 (by omega) x
          rw [norm_iteratedFDeriv_one, Nat.cast_one, Real.rpow_neg_one] at hd1
          exact hd1)
        convex_univ (Set.mem_univ (a - t)) (Set.mem_univ a)
      simpa [sub_sub_cancel] using h1
    have hdiff_eq : ψ a - ψ_sm a = ∫ t : Amb d, ρ t * (ψ a - ψ (a - t)) := by
      have hint_sub : Integrable (fun t : Amb d => ρ t * ψ (a - t)) volume := by
        have hbd : ∀ t : Amb d, ‖ρ t * ψ (a - t)‖ ≤ B * ρ t := fun t => by
          have h0 := hψ_der 0 (Nat.zero_le _) (a - t)
          rw [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h0
          rw [norm_mul, Real.norm_of_nonneg (hρ_nn t), mul_comm]
          exact mul_le_mul_of_nonneg_right h0 (hρ_nn t)
        exact (hρ_int.const_mul B).mono'
          ((hρ_cd.continuous.mul (hψ_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
          (ae_of_all _ hbd)
      simp_rw [mul_sub]
      rw [integral_sub (hρ_int.mul_const (ψ a)) hint_sub, integral_mul_const, hρ_int1, one_mul]
      rfl
    rw [hdiff_eq]
    have hpt_bd : ∀ t : Amb d, |ρ t * (ψ a - ψ (a - t))| ≤ (B * T ^ (-γ)) * ρ t := fun t => by
      by_cases ht : δ ≤ ‖t‖
      · dsimp only [ρ]; rw [hρ_zero t ht, zero_mul, abs_zero, mul_zero]
      · push Not at ht
        rw [abs_mul, abs_of_nonneg (hρ_nn t)]
        have h1 : |ψ a - ψ (a - t)| ≤ B * T ^ (-γ) := by
          have h2 : |ψ a - ψ (a - t)| ≤ (B * T⁻¹) * ‖t‖ := by
            simpa [Real.norm_eq_abs] using hLip t
          calc |ψ a - ψ (a - t)| ≤ (B * T⁻¹) * ‖t‖ := h2
            _ ≤ (B * T⁻¹) * δ := mul_le_mul_of_nonneg_left ht.le (by positivity)
            _ ≤ (B * T⁻¹) * (T * T ^ (-γ)) := mul_le_mul_of_nonneg_left hδ_le_pow (by positivity)
            _ = B * T ^ (-γ) := by field_simp [hT_pos.ne']
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right h1 (hρ_nn t)
    calc |∫ t : Amb d, ρ t * (ψ a - ψ (a - t))|
        ≤ ∫ t : Amb d, |ρ t * (ψ a - ψ (a - t))| := abs_integral_le_integral_abs
      _ ≤ ∫ t : Amb d, (B * T ^ (-γ)) * ρ t := by
          refine integral_mono ?_ (hρ_int.const_mul _) hpt_bd
          exact (hρ_int.const_mul (B * T ^ (-γ))).mono'
            ((hρ_cd.continuous.mul (continuous_const.sub
              (hψ_cd.continuous.comp (continuous_const.sub continuous_id)))).abs.aestronglyMeasurable)
            (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt_bd t)
      _ = B * T ^ (-γ) := by rw [integral_const_mul, hρ_int1, mul_one]
  -- Split ∫ F0 * ψ = ∫ F0 * ψ_sm + ∫ F0 * (ψ - ψ_sm)
  have hF0_int := (F0_integrable_and_mean_zero hd hs0 hsd x).1
  have h2T_le_mac : 2 * T ≤ (c_loc / 4) * R := by dsimp only [c_pot] at hT_le; linarith
  have hsm_bd := hinf hs0 hsd hN hzm z (T := 2 * T) (B := (2 : ℝ) ^ (m_v + 1) * B) ψ_sm
    (by linarith) h2T_le_mac (by positivity) hψsm_cd hψsm_supp hψsm_der
  have hdiff_int_bd : |R ^ d * ∫ y : S d, F0 s x y * (ψ (R • (y : Amb d)) - ψ_sm (R • (y : Amb d)))
        ∂(surfMeasure d)| ≤ C_L1 * (2 : ℝ) ^ d * B * T ^ ((d : ℝ) - γ) := by
    let cap2T : Set (S d) := {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ (2 * T) * h0 d N}
    have hcap2T_m : MeasurableSet cap2T :=
      measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
    have hzero_out : ∀ y : S d, y ∉ cap2T →
        F0 s x y * (ψ (R • (y : Amb d)) - ψ_sm (R • (y : Amb d))) = 0 := fun y hy => by
      have hgt : 2 * T * h0 d N < ‖(y : Amb d) - (z : Amb d)‖ := by
        simpa [cap2T, not_le] using hy
      have hR_inv : R * h0 d N = 1 := Part4bClippedEnergy.scaleR_mul_inv hN
      have hRgt : 2 * T < ‖R • (y : Amb d) - R • (z : Amb d)‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
        have h1 := mul_lt_mul_of_pos_left hgt hR
        calc 2 * T = 2 * T * (R * h0 d N) := by rw [hR_inv, mul_one]
          _ = R * (2 * T * h0 d N) := by ring
          _ < R * ‖(y : Amb d) - (z : Amb d)‖ := h1
      rw [hψ_supp _ (by linarith), hψsm_supp _ hRgt, sub_self, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out, abs_mul, abs_of_pos (pow_pos hR d)]
    have h2Th0_le2 : 2 * T * h0 d N ≤ 2 := by
      have hR_inv : R * h0 d N = 1 := Part4bClippedEnergy.scaleR_mul_inv hN
      have h1 : 2 * T ≤ R := h2T_le_mac.trans (mul_le_of_le_one_left hR.le (by linarith))
      calc 2 * T * h0 d N ≤ R * h0 d N := mul_le_mul_of_nonneg_right h1 (h0_pos (by omega)).le
        _ = 1 := hR_inv
        _ ≤ 2 := by norm_num
    have hL1_2T := hL1 N hN x hmin z (r := 2 * T) (by linarith) h2Th0_le2
    have hdom_cap : ∫ y in cap2T, |F0 s x y * (ψ (R • (y : Amb d)) - ψ_sm (R • (y : Amb d)))|
          ∂(surfMeasure d) ≤ (B * T ^ (-γ)) * ∫ y in cap2T, |F0 s x y| ∂(surfMeasure d) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ (hF0_int.abs.integrableOn.const_mul _) hcap2T_m fun y _ => ?_
      · refine (hF0_int.abs.integrableOn.const_mul (B * T ^ (-γ))).mono'
          (continuous_abs.comp_aestronglyMeasurable
            ((hF0_int.aestronglyMeasurable.mul
              (((hψ_cd.continuous.sub hψsm_cd.continuous).comp
                ((continuous_const (y := R)).smul continuous_subtype_val)).aestronglyMeasurable)).restrict))
          (ae_of_all _ fun y => by
            rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hdiff_pt _) (abs_nonneg _))
      · rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hdiff_pt _) (abs_nonneg _)
    have hTd_γ : T ^ d * T ^ (-γ) = T ^ ((d : ℝ) - γ) := by
      rw [← Real.rpow_natCast T d, ← Real.rpow_add hT_pos]; congr 1
    calc R ^ d * |∫ y in cap2T, F0 s x y * (ψ (R • (y : Amb d)) - ψ_sm (R • (y : Amb d))) ∂(surfMeasure d)|
        ≤ R ^ d * ∫ y in cap2T, |F0 s x y * (ψ (R • (y : Amb d)) - ψ_sm (R • (y : Amb d)))| ∂(surfMeasure d) :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (pow_nonneg hR.le d)
      _ ≤ R ^ d * ((B * T ^ (-γ)) * ∫ y in cap2T, |F0 s x y| ∂(surfMeasure d)) :=
          mul_le_mul_of_nonneg_left hdom_cap (pow_nonneg hR.le d)
      _ = (B * T ^ (-γ)) * (R ^ d * ∫ y in cap2T, |F0 s x y| ∂(surfMeasure d)) := by ring
      _ ≤ (B * T ^ (-γ)) * (C_L1 * (2 * T) ^ d) :=
          mul_le_mul_of_nonneg_left hL1_2T (by positivity)
      _ = C_L1 * (2 : ℝ) ^ d * B * (T ^ d * T ^ (-γ)) := by rw [mul_pow]; ring
      _ = C_L1 * (2 : ℝ) ^ d * B * T ^ ((d : ℝ) - γ) := by rw [hTd_γ]
  have hsplit_eq : R ^ d * ∫ y : S d, F0 s x y * ψ (R • (y : Amb d)) ∂(surfMeasure d) =
      (R ^ d * ∫ y : S d, F0 s x y * ψ_sm (R • (y : Amb d)) ∂(surfMeasure d)) +
      (R ^ d * ∫ y : S d, F0 s x y * (ψ (R • (y : Amb d)) - ψ_sm (R • (y : Amb d))) ∂(surfMeasure d)) := by
    have hcont_sm : Continuous (fun y : S d => ψ_sm (R • (y : Amb d))) :=
      hψsm_cd.continuous.comp ((continuous_const (y := R)).smul continuous_subtype_val)
    have hcont_df : Continuous (fun y : S d => ψ (R • (y : Amb d)) - ψ_sm (R • (y : Amb d))) :=
      (hψ_cd.continuous.sub hψsm_cd.continuous).comp ((continuous_const (y := R)).smul continuous_subtype_val)
    have hi1 : Integrable (fun y : S d => F0 s x y * ψ_sm (R • (y : Amb d))) (surfMeasure d) := by
      obtain ⟨y1, _, hy1⟩ := isCompact_univ.exists_isMaxOn ⟨z, Set.mem_univ z⟩ hcont_sm.abs.continuousOn
      refine (hF0_int.norm.const_mul |ψ_sm (R • (y1 : Amb d))|).mono'
        (hF0_int.aestronglyMeasurable.mul hcont_sm.aestronglyMeasurable) (ae_of_all _ fun y => by
          rw [norm_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hy1 (Set.mem_univ y)) (abs_nonneg _))
    have hi2 : Integrable (fun y : S d => F0 s x y * (ψ (R • (y : Amb d)) - ψ_sm (R • (y : Amb d))))
        (surfMeasure d) := by
      obtain ⟨y2, _, hy2⟩ := isCompact_univ.exists_isMaxOn ⟨z, Set.mem_univ z⟩ hcont_df.abs.continuousOn
      refine (hF0_int.norm.const_mul |ψ (R • (y2 : Amb d)) - ψ_sm (R • (y2 : Amb d))|).mono'
        (hF0_int.aestronglyMeasurable.mul hcont_df.aestronglyMeasurable) (ae_of_all _ fun y => by
          rw [norm_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hy2 (Set.mem_univ y)) (abs_nonneg _))
    have hpt_eq : (fun y : S d => F0 s x y * ψ (R • (y : Amb d))) =
        fun y : S d => F0 s x y * ψ_sm (R • (y : Amb d)) +
          F0 s x y * (ψ (R • (y : Amb d)) - ψ_sm (R • (y : Amb d))) := funext fun y => by ring
    rw [hpt_eq, integral_add hi1 hi2, mul_add]
  rw [hsplit_eq]
  calc |(R ^ d * ∫ y : S d, F0 s x y * ψ_sm (R • (y : Amb d)) ∂(surfMeasure d)) +
          (R ^ d * ∫ y : S d, F0 s x y * (ψ (R • (y : Amb d)) - ψ_sm (R • (y : Amb d))) ∂(surfMeasure d))|
      ≤ |R ^ d * ∫ y : S d, F0 s x y * ψ_sm (R • (y : Amb d)) ∂(surfMeasure d)| +
          |R ^ d * ∫ y : S d, F0 s x y * (ψ (R • (y : Amb d)) - ψ_sm (R • (y : Amb d))) ∂(surfMeasure d)| :=
        abs_add_le _ _
    _ ≤ C_inf * ((2 : ℝ) ^ (m_v + 1) * B) * (2 * T) ^ ((d : ℝ) - γ) +
          C_L1 * (2 : ℝ) ^ d * B * T ^ ((d : ℝ) - γ) := add_le_add hsm_bd hdiff_int_bd
    _ = C_pot * B * T ^ ((d : ℝ) - γ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hT_pos.le]; dsimp only [C_pot]; ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aPotFromDiv
