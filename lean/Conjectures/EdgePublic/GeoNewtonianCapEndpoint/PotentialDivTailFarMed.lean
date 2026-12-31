import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereCountGauss
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailBase

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv (exists_smooth_step)
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereCountGauss
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailBase

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailFarMed

/-! ### Section 1: Shared Helpers for Coordinatewise Projections and `vExt` Support -/

lemma vExt_coord_deriv_bounds {d : ℕ} {vExt : E d → E d} (hv_cd : ContDiff ℝ 2 vExt)
    {M0 r : ℝ} (_hr : 0 < r)
    (hv0 : ∀ y : E d, ‖vExt y‖ ≤ M0)
    (hv1 : ∀ y : E d, ‖fderiv ℝ vExt y‖ ≤ M0 * r⁻¹)
    (hv2 : ∀ y : E d, ‖iteratedFDeriv ℝ 2 vExt y‖ ≤ M0 * r ^ (-2 : ℝ))
    (a : Fin (d + 1)) :
    let va : E d → ℝ := fun y => (vExt y).ofLp a
    ContDiff ℝ 2 va ∧
    (∀ y : E d, |va y| ≤ M0) ∧
    (∀ y : E d, ‖fderiv ℝ va y‖ ≤ M0 * r⁻¹) ∧
    (∀ y : E d, ‖iteratedFDeriv ℝ 2 va y‖ ≤ M0 * r ^ (-2 : ℝ)) := by
  intro va
  let P : E d →L[ℝ] ℝ := EuclideanSpace.proj a
  have hproj_norm : ‖P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      change |z.ofLp a| ≤ 1 * ‖z‖
      rw [one_mul]; exact PiLp.norm_apply_le z a
  have hcd : ContDiff ℝ 2 va := P.contDiff.comp hv_cd
  refine ⟨hcd, fun y => (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (vExt y) a : |va y| ≤ ‖vExt y‖).trans (hv0 y),
    fun y => ?_, fun y => ?_⟩
  · have hfd : fderiv ℝ va y = P.comp (fderiv ℝ vExt y) :=
      (P.hasFDerivAt.comp y (hv_cd.differentiable (by norm_num) y).hasFDerivAt).fderiv
    rw [hfd]
    calc ‖P.comp (fderiv ℝ vExt y)‖
        ≤ ‖P‖ * ‖fderiv ℝ vExt y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖fderiv ℝ vExt y‖ := mul_le_mul_of_nonneg_right hproj_norm (norm_nonneg _)
      _ ≤ M0 * r⁻¹ := by rw [one_mul]; exact hv1 y
  · have hL : va = P ∘ vExt := rfl
    rw [hL, ContinuousLinearMap.iteratedFDeriv_comp_left _ hv_cd.contDiffAt le_rfl]
    exact ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hproj_norm)).trans (hv2 y)

private lemma norm_euc_single {d : ℕ} (i : Fin (d + 1)) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

private lemma shift_grad_coord_d1_contDiff {d : ℕ} {f : E d → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (R : ℝ) (a b : Fin (d + 1)) (y : E d) :
    ContDiff ℝ 2 (fun η : E d =>
      fderiv ℝ (fun z => fderiv ℝ f (R • (z - η)) (EuclideanSpace.single a (1 : ℝ))) y
        (EuclideanSpace.single b (1 : ℝ))) := by
  let φ : E d → ℝ := fun u => fderiv ℝ f u (EuclideanSpace.single a (1 : ℝ))
  have hcd_φ : ContDiff ℝ (⊤ : ℕ∞) φ := (hf_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have heq : (fun η : E d =>
      fderiv ℝ (fun z => fderiv ℝ f (R • (z - η)) (EuclideanSpace.single a (1 : ℝ))) y
        (EuclideanSpace.single b (1 : ℝ))) =
      fun η => R * fderiv ℝ φ (R • (y - η)) (EuclideanSpace.single b (1 : ℝ)) := by
    funext η
    let L : E d →L[ℝ] E d := R • ContinuousLinearMap.id ℝ (E d)
    have hsub : HasFDerivAt (fun w : E d => w - R • η) (ContinuousLinearMap.id ℝ (E d)) (L y) :=
      (hasFDerivAt_id (L y)).sub_const (R • η)
    have hφ : HasFDerivAt (fun w : E d => φ (w - R • η)) (fderiv ℝ φ (L y - R • η)) (L y) := by
      have h := (hcd_φ.differentiable (by simp) (L y - R • η)).hasFDerivAt.comp (L y) hsub
      rw [ContinuousLinearMap.comp_id] at h; exact h
    have hfn : (fun z => fderiv ℝ f (R • (z - η)) (EuclideanSpace.single a (1 : ℝ))) =
        (fun w => φ (w - R • η)) ∘ L := by
      funext z; change φ (R • (z - η)) = φ (R • z - R • η); rw [smul_sub]
    rw [hfn, (hφ.comp y L.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
    have harg : L y - R • η = R • (y - η) := by change R • y - R • η = _; rw [smul_sub]
    rw [harg]
    change fderiv ℝ φ (R • (y - η)) (R • EuclideanSpace.single b (1 : ℝ)) = _
    rw [map_smul, smul_eq_mul]
  rw [heq]
  have h1 : ContDiff ℝ 2 (fun u : E d => fderiv ℝ φ u (EuclideanSpace.single b (1 : ℝ))) :=
    ((hcd_φ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).of_le (by simp)
  exact contDiff_const.mul (h1.comp ((contDiff_const.sub contDiff_id).const_smul R))

private lemma shift_grad_coord_d2_contDiff {d : ℕ} {f : E d → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (R : ℝ) (a b c : Fin (d + 1)) (y : E d) :
    ContDiff ℝ 2 (fun η : E d =>
      iteratedFDeriv ℝ 2 (fun z => fderiv ℝ f (R • (z - η)) (EuclideanSpace.single a (1 : ℝ))) y
        ![EuclideanSpace.single b (1 : ℝ), EuclideanSpace.single c (1 : ℝ)]) := by
  let φ : E d → ℝ := fun u => fderiv ℝ f u (EuclideanSpace.single a (1 : ℝ))
  have hcd_φ : ContDiff ℝ (⊤ : ℕ∞) φ := (hf_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have heq : (fun η : E d =>
      iteratedFDeriv ℝ 2 (fun z => fderiv ℝ f (R • (z - η)) (EuclideanSpace.single a (1 : ℝ))) y
        ![EuclideanSpace.single b (1 : ℝ), EuclideanSpace.single c (1 : ℝ)]) =
      fun η => R ^ 2 * iteratedFDeriv ℝ 2 φ (R • (y - η))
        ![EuclideanSpace.single b (1 : ℝ), EuclideanSpace.single c (1 : ℝ)] := by
    funext η
    let L : E d →L[ℝ] E d := R • ContinuousLinearMap.id ℝ (E d)
    have hfn : (fun z => fderiv ℝ f (R • (z - η)) (EuclideanSpace.single a (1 : ℝ))) =
        (fun w => φ (w + (-(R • η)))) ∘ L := by
      funext z; change φ (R • (z - η)) = φ (R • z + -(R • η)); rw [← sub_eq_add_neg, smul_sub]
    have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun w : E d => φ (w + (-(R • η)))) :=
      hcd_φ.comp (contDiff_id.add contDiff_const)
    rw [hfn, L.iteratedFDeriv_comp_right hshift y (by simp),
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_comp_add_right]
    have harg : L y + (-(R • η)) = R • (y - η) := by
      change R • y + -(R • η) = _; rw [← sub_eq_add_neg, smul_sub]
    rw [harg]
    have hsm : (fun i : Fin 2 => L (![EuclideanSpace.single b (1 : ℝ), EuclideanSpace.single c (1 : ℝ)] i)) =
        fun i : Fin 2 => R • (![EuclideanSpace.single b (1 : ℝ), EuclideanSpace.single c (1 : ℝ)] i) := rfl
    rw [hsm, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [heq]
  have hev_cd : ContDiff ℝ 2
      (fun u : E d => iteratedFDeriv ℝ 2 φ u ![EuclideanSpace.single b (1 : ℝ), EuclideanSpace.single c (1 : ℝ)]) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E d) ℝ
      ![EuclideanSpace.single b (1 : ℝ), EuclideanSpace.single c (1 : ℝ)]).contDiff.comp
      (hcd_φ.iteratedFDeriv_right (m := 2) (i := 2) (by simp)))
  exact contDiff_const.mul (hev_cd.comp ((contDiff_const.sub contDiff_id).const_smul R))

lemma eaMicroPush_zero_outside_cap {d : ℕ} (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (hTR : T ≤ R / 16)
    {w : Ed d → Ed d} (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0)
    {ζ : Sphere d} (hζ : 2 * T / R < ‖ζ.1 - (restrictSphere U (e0 d)).1‖) :
    eaMicroPush d hd U R w ζ = 0 := by
  refine eaMicroPush_eq_zero_of_not_mem d hd U hR hT hTR hw_supp ?_
  rintro ⟨u, hu, rfl⟩
  have hu_lt : ‖u‖ < T := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hv_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have : R⁻¹ * T ≤ 1 / 16 := by rw [inv_mul_le_iff₀ hR]; linarith
    nlinarith [inv_pos.mpr hR]
  have hval : (eaUnitSphere d hd U (R⁻¹ • u)).1 = U (eaChart0 d hd (R⁻¹ • u)) :=
    eaUnitSphere_val_of_le d hd U hv_le
  have hbi := (eaChart0_bilipschitz d hd (R⁻¹ • u)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hv_le)
    (0 : Ed d) (Metric.mem_closedBall_self (by norm_num))).2
  rw [sub_zero, eaChart0_zero] at hbi
  have hdist : ‖(eaUnitSphere d hd U (R⁻¹ • u)).1 - (restrictSphere U (e0 d)).1‖ =
      ‖eaChart0 d hd (R⁻¹ • u) - (e0 d).1‖ := by
    rw [hval]; change ‖U (eaChart0 d hd (R⁻¹ • u)) - U (e0 d).1‖ = _
    rw [← map_sub, U.norm_map]
  rw [hdist] at hζ
  have hnorm : 2 * ‖R⁻¹ • u‖ < 2 * T / R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_eq_mul_inv]
    nlinarith [inv_pos.mpr hR]
  have he0 : (e0 d).1 = EuclideanSpace.single 0 (1 : ℝ) := rfl
  rw [he0] at hζ; linarith

/-- Auxiliary: smooth radial cutoff `1` on `‖y - z‖ ≤ 1/4` and `0` on `‖y - z‖ ≥ 1/2` -> used to force
vanishing on `‖y‖ ≤ 3/4` when multiplying by `radProj`! Wait: `vExt` may not literally vanish on `‖y‖ ≤ 3/4`
from the existential signature of `exists_vExt`, so we simply multiply `v_a` by a fixed smooth radial ring bump
`χ_ring(y)` which equals `1` on `‖y‖ = 1` (ALL of `Sphere d`!) and `0` on `‖y‖ ≤ 3/4`! -/
lemma exists_sphere_ring_bump (d : ℕ) :
    ∃ (χ_ring : E d → ℝ) (K_ring : ℝ), 1 ≤ K_ring ∧
      ContDiff ℝ (⊤ : ℕ∞) χ_ring ∧
      (∀ ζ : Sphere d, χ_ring ζ.1 = 1) ∧
      (∀ y : E d, ‖y‖ ≤ 3 / 4 → χ_ring y = 0) ∧
      (∀ y : E d, |χ_ring y| ≤ K_ring) ∧
      (∀ y : E d, ‖fderiv ℝ χ_ring y‖ ≤ K_ring) ∧
      (∀ y : E d, ‖iteratedFDeriv ℝ 2 χ_ring y‖ ≤ K_ring) := by
  obtain ⟨θ, C_rc, hθ_cd, hθ_01, hθ_0, hθ_1, hCrc_pos, hrad⟩ := radial_step_deriv_bounds d
  -- Wait: `hrad 0 (r := 3 / 4)` gives `ρ(y)` = `0` on `‖y‖ ≤ 3/4`, `1` on `‖y‖ ≥ 3/2`... no, we need `1` on `‖y‖ = 1`!
  -- Use `r := 3 / 8`? Then `2 * r = 3 / 4 < 1`! Still `0` on `≤ 3/8` not `≤ 3/4`!
  -- Use `χ_ring(y) := θ ((inner ℝ y y - (3 / 4)^2) / (1 - (3 / 4)^2))`!
  -- Check: on `‖y‖ ≤ 3/4`, `inner y y ≤ (3/4)^2`, arg `≤ 0`, `θ = 0`!
  -- On `‖y‖ = 1`, `inner y y = 1`, arg `= 1`, `θ = 1`!
  -- On `‖y‖ ≥ 2`, `inner y y ≥ 4`, arg `≥ (4 - 9/16) / (7/16) > 1`, so `θ = 1` (`D χ_ring = 0`, `D² χ_ring = 0`)!
  let s : E d → ℝ := fun y => (inner ℝ y y - (3 / 4 : ℝ) ^ 2) / (1 - (3 / 4 : ℝ) ^ 2)
  let χ_ring : E d → ℝ := fun y => θ (s y)
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) s :=
    ((contDiff_id.inner ℝ contDiff_id).sub contDiff_const).div_const _
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ_ring := hθ_cd.comp hs_cd
  have hcd2 : ContDiff ℝ 2 χ_ring := hχ_cd.of_le (by simp)
  obtain ⟨b1, hb1⟩ := (isCompact_closedBall (0 : E d) 2).exists_bound_of_continuousOn
    (hcd2.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨b2, hb2⟩ := (isCompact_closedBall (0 : E d) 2).exists_bound_of_continuousOn
    (hcd2.continuous_iteratedFDeriv (m := 2) (by simp)).continuousOn
  let K_ring : ℝ := max 1 (max b1 b2)
  have hev_one : ∀ y : E d, 2 < ‖y‖ → χ_ring =ᶠ[𝓝 y] fun _ => (1 : ℝ) := fun y hy => by
    refine Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds
      (show y ∈ {b : E d | (2 : ℝ) < ‖b‖} from hy)) fun z hz => ?_
    have hz' : (2 : ℝ) < ‖z‖ := hz
    dsimp [χ_ring, s]
    rw [real_inner_self_eq_norm_sq]
    exact hθ_1 _ ((one_le_div (by norm_num)).mpr (by nlinarith [show (4 : ℝ) < ‖z‖ ^ 2 by nlinarith]))
  refine ⟨χ_ring, K_ring, le_max_left _ _, hχ_cd, fun ζ => ?_, fun y hy => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · dsimp [χ_ring, s]; rw [real_inner_self_eq_norm_sq, norm_sphere_val ζ]
    exact hθ_1 _ (by norm_num)
  · dsimp [χ_ring, s]; rw [real_inner_self_eq_norm_sq]
    exact hθ_0 _ (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg y]) (by norm_num))
  · have := hθ_01 (s y); dsimp [χ_ring]; rw [abs_of_nonneg this.1]; exact this.2.trans (le_max_left _ _)
  · by_cases hy : ‖y‖ ≤ 2
    · exact (hb1 y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)).trans
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · push Not at hy
      rw [(hev_one y hy).fderiv_eq, fderiv_const_apply (1 : ℝ), norm_zero]
      exact le_trans zero_le_one (le_max_left _ _)
  · by_cases hy : ‖y‖ ≤ 2
    · exact (hb2 y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)).trans
        (le_trans (le_max_right _ _) (le_max_right _ _))
    · push Not at hy
      rw [(EventuallyEq.iteratedFDeriv ℝ (hev_one y hy) 2).eq_of_nhds]
      have h0 : iteratedFDeriv ℝ 2 (fun _ : E d => (1 : ℝ)) y = 0 := by rw [iteratedFDeriv_succ_const]; rfl
      rw [h0, norm_zero]; exact le_trans zero_le_one (le_max_left _ _)

/-! ### Section 2: Far Tail Bound (`L_far ≥ R / 32`) -/

/-- Far tail bound (`L_far ≥ R / 32`): `|B_sph_smooth (fderiv tailKVec L_far)| ≤ C_far * B * T^d / R`. -/
theorem B_sph_tail_far_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_far > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {T L_far B : ℝ}, 1 ≤ T → T ≤ R_scale d N / 16 →
        R_scale d N / 32 ≤ L_far → 0 ≤ B →
        ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
          (∀ u : Ed d, T ≤ ‖u‖ → w u = 0) →
          (∀ u : Ed d, ‖w u‖ ≤ B * T) →
          (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
          (∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T) →
          |B_sph_smooth d N x (eaMicroPush d hd U (R_scale d N) w)
            (fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L_far))| ≤ C_far * B * T ^ d / R_scale d N := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C12, hC12_pos, hC12⟩ := coarse_smooth_count_bound hd
  obtain ⟨C_glob, hCglob_pos, hCglob⟩ := sphere_global_count_bound d hd
  obtain ⟨C_v, hCv_pos, hvExt_ex⟩ := exists_vExt d hd
  obtain ⟨Ct1, hCt1_pos, hCt1⟩ := tailKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 1 hs_pos
  obtain ⟨Ct2, hCt2_pos, hCt2⟩ := tailKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 2 hs_pos
  obtain ⟨Ct3, hCt3_pos, hCt3⟩ := tailKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 3 hs_pos
  obtain ⟨Ct4, hCt4_pos, hCt4⟩ := tailKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 4 hs_pos
  obtain ⟨Ct5, hCt5_pos, hCt5⟩ := tailKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 5 hs_pos
  obtain ⟨Ct, hCt_pos, hCt_all⟩ : ∃ Ct > 0, ∀ {L' : ℝ}, 0 < L' → ∀ k ≤ 5, 1 ≤ k →
      ∀ z : E d, ‖iteratedFDeriv ℝ k (tailKVec (d + 1) ((d : ℝ) - 1) L') z‖ ≤
        Ct * (L' + ‖z‖) ^ (-((d : ℝ) - 1) - (k : ℝ)) := by
    refine ⟨max Ct1 (max Ct2 (max Ct3 (max Ct4 Ct5))), by positivity, fun {L'} hL' k hk1 hk2 z => ?_⟩
    interval_cases k
    · exact (hCt1 L' hL' z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
    · exact (hCt2 L' hL' z).trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (Real.rpow_nonneg (by positivity) _))
    · exact (hCt3 L' hL' z).trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (Real.rpow_nonneg (by positivity) _))
    · exact (hCt4 L' hL' z).trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (Real.rpow_nonneg (by positivity) _))
    · exact (hCt5 L' hL' z).trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (Real.rpow_nonneg (by positivity) _))
  let M_d : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2 * C_glob * Ct * (32 : ℝ) ^ (d + 4)
  let C_far : ℝ := 2 * ((d + 1 : ℕ) : ℝ) * C12 * (4 * (M_d * (4 * C_v))) * (4 : ℝ) ^ (d - 1)
  refine ⟨C_far, by positivity, fun {N} hN {x} hx U {T L_far B} hT1 hTR hLfar hB {w} hw hw_supp hw0 hw1 hw2 => ?_⟩
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have hT_pos : 0 < T := by linarith
  have hLfar_pos : 0 < L_far := by linarith
  obtain ⟨vExt, hvExt_cd, hvExt_eq, hv0, hv1, hv2⟩ :=
    hvExt_ex U hR_pos hT_pos hTR hB (hw.of_le (by simp)) hw_supp hw0 hw1 hw2
  let f := tailKVec (d + 1) ((d : ℝ) - 1) L_far
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := tailKVec_contDiff_infty hs_pos hLfar_pos
  have hf_even : ∀ z : E d, f (-z) = f z := fun z => by simp [f, tailKVec]
  have hf_bd : ∀ k ≤ 5, 1 ≤ k → ∀ z : E d,
      ‖iteratedFDeriv ℝ k f z‖ ≤ Ct * (32 : ℝ) ^ (d + 4) * R ^ (-((d : ℝ) - 1) - (k : ℝ)) := fun k hk1 hk2 z => by
    refine (hCt_all hLfar_pos k hk1 hk2 z).trans ?_
    have hge : R / 32 ≤ L_far + ‖z‖ := by linarith [norm_nonneg z]
    have hpow := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1) - (k : ℝ)) (by positivity) hge (by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith)
    have hdiv : (R / 32) ^ (-((d : ℝ) - 1) - (k : ℝ)) =
        (32 : ℝ) ^ ((d : ℝ) - 1 + (k : ℝ)) * R ^ (-((d : ℝ) - 1) - (k : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hR_pos.le (by norm_num),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      have : -(-((d : ℝ) - 1) - (k : ℝ)) = (d : ℝ) - 1 + (k : ℝ) := by ring
      rw [this]; ring
    have h32 : (32 : ℝ) ^ ((d : ℝ) - 1 + (k : ℝ)) ≤ (32 : ℝ) ^ (d + 4) := by
      rw [← Real.rpow_natCast (32 : ℝ) (d + 4)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (k : ℝ) ≤ 5 := by exact_mod_cast hk1
      push_cast; linarith
    calc Ct * (L_far + ‖z‖) ^ (-((d : ℝ) - 1) - (k : ℝ))
        ≤ Ct * ((32 : ℝ) ^ ((d : ℝ) - 1 + (k : ℝ)) * R ^ (-((d : ℝ) - 1) - (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (hpow.trans_eq hdiv) hCt_pos.le
      _ ≤ Ct * ((32 : ℝ) ^ (d + 4) * R ^ (-((d : ℝ) - 1) - (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hR_pos.le _)) hCt_pos.le
      _ = _ := by ring
  let g_a : Fin (d + 1) → E d → E d → ℝ := fun a y η =>
    fderiv ℝ f (R • (y - η)) (EuclideanSpace.single a 1)
  let v_a : Fin (d + 1) → E d → ℝ := fun a y => (vExt y).ofLp a
  rw [B_sph_smooth_coord_decomp hd x hf_cd hvExt_cd.continuous hvExt_eq]
  have ha_bd : ∀ a : Fin (d + 1), |B_loc d N x (fun _ => 1) (v_a a) (g_a a)| ≤
      2 * C12 * (4 * (M_d * (4 * C_v))) * (4 : ℝ) ^ (d - 1) * B * T ^ d / R := fun a => by
    have hsg := shift_grad_deriv_bounds hf_cd hR_pos a
    have hTR_pos : 0 < T / R := div_pos hT_pos hR_pos
    obtain ⟨hva_cd, hva0, hva1, hva2⟩ := vExt_coord_deriv_bounds hvExt_cd hTR_pos hv0 hv1 hv2 a
    have hg_odd : ∀ y z : E d, g_a a z y = -g_a a y z := fun y z => by
      dsimp [g_a]; rw [show R • (z - y) = -(R • (y - z)) by rw [← smul_neg, neg_sub], fderiv_even_odd hf_cd hf_even]
    rw [B_loc_one_odd_eq x (v_a a) (g_a a) hva_cd.continuous hsg.2.2.1 hg_odd]
    let H : E d → ℝ := fun y => sphDisc d N x (g_a a y)
    obtain ⟨hH_cd, hH_d1, hH_d2⟩ := sphDisc_contDiff_two x (fun η => (hsg.1 η).of_le (by simp))
      hsg.2.2.1 hsg.2.2.2.1 hsg.2.2.2.2.1
    have hRpow : ∀ (k : ℕ) (m : ℝ), m = (k : ℝ) + 1 → R ^ k * R ^ (-((d : ℝ) - 1) - m) = R ^ (-(d : ℝ)) :=
      fun k m hm => by rw [← Real.rpow_natCast R k, ← Real.rpow_add hR_pos]; congr 1; linarith
    have hR_m1 : R ^ (-(d : ℝ)) * R ^ (d - 1) = R⁻¹ := by
      rw [← Real.rpow_natCast R (d - 1), ← Real.rpow_add hR_pos, ← Real.rpow_neg_one R]
      congr 1; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
    have hH0 : ∀ y : E d, |H y| ≤ M_d * R⁻¹ := fun y => by
      let B0 : ℝ := Ct * (32 : ℝ) ^ (d + 4) * R ^ (-(d : ℝ))
      have hgl := hCglob hN hx (by positivity : 0 ≤ B0) ((hsg.2.1 y).of_le (by simp))
        (fun η => (hsg.2.2.2.2.2.1 y η).trans ((hf_bd 1 (by omega) le_rfl _).trans_eq (by
          have h0 := hRpow 0 1 (by norm_num); rw [pow_zero, one_mul] at h0
          rw [Nat.cast_one, h0])))
        (fun η => (hsg.2.2.2.2.2.2.2.2.1 y η).trans ((mul_le_mul_of_nonneg_left (hf_bd 2 (by omega) (by omega) _) hR_pos.le).trans_eq (by
          have h1 := hRpow 1 2 (by norm_num); rw [pow_one] at h1
          change R * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - (2 : ℝ))) = _
          calc R * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - 2)) = Ct * 32 ^ (d + 4) * (R * R ^ (-((d : ℝ) - 1) - 2)) := by ring
            _ = _ := by rw [h1])))
        (fun η => (hsg.2.2.2.2.2.2.2.2.2.1 y η).trans ((mul_le_mul_of_nonneg_left (hf_bd 3 (by omega) (by omega) _) (sq_nonneg R)).trans_eq (by
          have h2 := hRpow 2 3 (by norm_num)
          change R ^ 2 * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - (3 : ℝ))) = _
          calc R ^ 2 * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - 3)) = Ct * 32 ^ (d + 4) * (R ^ 2 * R ^ (-((d : ℝ) - 1) - 3)) := by ring
            _ = _ := by rw [h2])))
      refine hgl.trans ?_
      dsimp [B0, M_d]
      have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
        nlinarith
      calc C_glob * (Ct * 32 ^ (d + 4) * R ^ (-(d : ℝ))) * R ^ (d - 1)
          = C_glob * Ct * 32 ^ (d + 4) * (R ^ (-(d : ℝ)) * R ^ (d - 1)) := by ring
        _ = C_glob * Ct * 32 ^ (d + 4) * R⁻¹ := by rw [hR_m1]
        _ ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * C_glob * Ct * 32 ^ (d + 4) * R⁻¹ := by nlinarith [show 0 ≤ C_glob * Ct * 32 ^ (d + 4) * R⁻¹ by positivity]
    have hH1 : ∀ y : E d, ‖fderiv ℝ H y‖ ≤ M_d * R⁻¹ := fun y => by
      refine (opNorm_clm_real_le_basis (fderiv ℝ H y) (by positivity) (M := C_glob * Ct * (32 : ℝ) ^ (d + 4) * R⁻¹) fun b => ?_).trans ?_
      · rw [hH_d1 y (EuclideanSpace.single b 1)]
        let B1 : ℝ := Ct * (32 : ℝ) ^ (d + 4) * R ^ (-(d : ℝ))
        have hcd_b : ContDiff ℝ 2 (fun η => fderiv ℝ (fun z => g_a a z η) y (EuclideanSpace.single b (1 : ℝ))) :=
          shift_grad_coord_d1_contDiff hf_cd R a b y
        have hgl := hCglob hN hx (by positivity : 0 ≤ B1) hcd_b
          (fun η => (hsg.2.2.2.2.2.2.1 y η (EuclideanSpace.single b 1)).trans (by
            simp only [norm_euc_single, mul_one]
            refine (mul_le_mul_of_nonneg_left (hf_bd 2 (by omega) (by omega) _) hR_pos.le).trans_eq ?_
            have h1 := hRpow 1 2 (by norm_num); rw [pow_one] at h1
            change R * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - (2 : ℝ))) = _
            calc R * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - 2)) = Ct * 32 ^ (d + 4) * (R * R ^ (-((d : ℝ) - 1) - 2)) := by ring
              _ = _ := by rw [h1]))
          (fun η => (hsg.2.2.2.2.2.2.2.2.2.2.1 y η (EuclideanSpace.single b 1)).trans (by
            simp only [norm_euc_single, mul_one]
            refine (mul_le_mul_of_nonneg_left (hf_bd 3 (by omega) (by omega) _) (sq_nonneg R)).trans_eq ?_
            have h2 := hRpow 2 3 (by norm_num)
            change R ^ 2 * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - (3 : ℝ))) = _
            calc R ^ 2 * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - 3)) = Ct * 32 ^ (d + 4) * (R ^ 2 * R ^ (-((d : ℝ) - 1) - 3)) := by ring
              _ = _ := by rw [h2]))
          (fun η => (hsg.2.2.2.2.2.2.2.2.2.2.2.1 y η (EuclideanSpace.single b 1)).trans (by
            simp only [norm_euc_single, mul_one]
            refine (mul_le_mul_of_nonneg_left (hf_bd 4 (by omega) (by omega) _) (by positivity)).trans_eq ?_
            have h3 := hRpow 3 4 (by norm_num)
            change R ^ 3 * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - (4 : ℝ))) = _
            calc R ^ 3 * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - 4)) = Ct * 32 ^ (d + 4) * (R ^ 3 * R ^ (-((d : ℝ) - 1) - 4)) := by ring
              _ = _ := by rw [h3]))
        refine hgl.trans_eq ?_
        dsimp [B1]
        calc C_glob * (Ct * 32 ^ (d + 4) * R ^ (-(d : ℝ))) * R ^ (d - 1)
            = C_glob * Ct * 32 ^ (d + 4) * (R ^ (-(d : ℝ)) * R ^ (d - 1)) := by ring
          _ = C_glob * Ct * 32 ^ (d + 4) * R⁻¹ := by rw [hR_m1]
      · dsimp [M_d]
        have hd1 : ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
          nlinarith
        nlinarith [show 0 ≤ C_glob * Ct * 32 ^ (d + 4) * R⁻¹ by positivity]
    have hH2 : ∀ y : E d, ‖iteratedFDeriv ℝ 2 H y‖ ≤ M_d * R⁻¹ := fun y => by
      refine (opNorm_cmm2_real_le_basis (iteratedFDeriv ℝ 2 H y) (by positivity)
        (M := C_glob * Ct * (32 : ℝ) ^ (d + 4) * R⁻¹) fun b c => ?_).trans_eq (by dsimp [M_d]; ring)
      rw [hH_d2 y (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)]
      let B2 : ℝ := Ct * (32 : ℝ) ^ (d + 4) * R ^ (-(d : ℝ))
      have hcd_bc : ContDiff ℝ 2 (fun η => iteratedFDeriv ℝ 2 (fun z => g_a a z η) y
          ![EuclideanSpace.single b (1 : ℝ), EuclideanSpace.single c (1 : ℝ)]) :=
        shift_grad_coord_d2_contDiff hf_cd R a b c y
      have hgl := hCglob hN hx (by positivity : 0 ≤ B2) hcd_bc
        (fun η => (hsg.2.2.2.2.2.2.2.1 y η (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)).trans (by
          simp only [norm_euc_single, mul_one]
          refine (mul_le_mul_of_nonneg_left (hf_bd 3 (by omega) (by omega) _) (sq_nonneg R)).trans_eq ?_
          have h2 := hRpow 2 3 (by norm_num)
          change R ^ 2 * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - (3 : ℝ))) = _
          calc R ^ 2 * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - 3)) = Ct * 32 ^ (d + 4) * (R ^ 2 * R ^ (-((d : ℝ) - 1) - 3)) := by ring
            _ = _ := by rw [h2]))
        (fun η => (hsg.2.2.2.2.2.2.2.2.2.2.2.2.1 y η (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)).trans (by
          simp only [norm_euc_single, mul_one]
          refine (mul_le_mul_of_nonneg_left (hf_bd 4 (by omega) (by omega) _) (by positivity)).trans_eq ?_
          have h3 := hRpow 3 4 (by norm_num)
          change R ^ 3 * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - (4 : ℝ))) = _
          calc R ^ 3 * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - 4)) = Ct * 32 ^ (d + 4) * (R ^ 3 * R ^ (-((d : ℝ) - 1) - 4)) := by ring
            _ = _ := by rw [h3]))
        (fun η => (hsg.2.2.2.2.2.2.2.2.2.2.2.2.2 y η (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)).trans (by
          simp only [norm_euc_single, mul_one]
          refine (mul_le_mul_of_nonneg_left (hf_bd 5 (by omega) (by omega) _) (by positivity)).trans_eq ?_
          have h4 := hRpow 4 5 (by norm_num)
          change R ^ 4 * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - (5 : ℝ))) = _
          calc R ^ 4 * (Ct * 32 ^ (d + 4) * R ^ (-((d : ℝ) - 1) - 5)) = Ct * 32 ^ (d + 4) * (R ^ 4 * R ^ (-((d : ℝ) - 1) - 5)) := by ring
            _ = _ := by rw [h4]))
      refine hgl.trans_eq ?_
      dsimp [B2]
      calc C_glob * (Ct * 32 ^ (d + 4) * R ^ (-(d : ℝ))) * R ^ (d - 1)
          = C_glob * Ct * 32 ^ (d + 4) * (R ^ (-(d : ℝ)) * R ^ (d - 1)) := by ring
        _ = C_glob * Ct * 32 ^ (d + 4) * R⁻¹ := by rw [hR_m1]
    let r0 : ℝ := 2 * T / R
    have hr0_pos : 0 < r0 := by positivity
    have hr0_14 : r0 ≤ 1 / 4 := by dsimp [r0]; rw [div_le_iff₀ hR_pos]; linarith
    have hr0_ge1 : (1 : ℝ) ≤ r0⁻¹ := by rw [one_le_inv₀ hr0_pos]; linarith
    have hr0_m2_ge1 : (1 : ℝ) ≤ r0 ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hr0_pos.le, Real.rpow_natCast, ← inv_pow]; nlinarith
    have hTR_r0_1 : (T / R)⁻¹ = 2 * r0⁻¹ := by dsimp [r0]; field_simp [hT_pos.ne', hR_pos.ne']
    have hTR_r0_2 : (T / R) ^ (-2 : ℝ) = 4 * r0 ^ (-2 : ℝ) := by
      have hEq : r0 = 2 * (T / R) := by dsimp [r0]; ring
      rw [hEq, Real.mul_rpow (by norm_num) (by positivity)]; norm_num; ring
    have hprod := norm_iteratedFDeriv_mul_le_two hH_cd hva_cd (Bf := M_d * R⁻¹) (Bg := 4 * C_v * B * T)
      (r := r0) (by positivity) (by positivity) hr0_pos
      hH0
      (fun y => (hH1 y).trans (le_mul_of_one_le_right (by positivity) hr0_ge1))
      (fun y => (hH2 y).trans (le_mul_of_one_le_right (by positivity) hr0_m2_ge1))
      (fun y => (hva0 y).trans (by nlinarith [show 0 ≤ C_v * B * T by positivity]))
      (fun y => (hva1 y).trans (by rw [hTR_r0_1]; nlinarith [show 0 ≤ C_v * B * T * r0⁻¹ by positivity]))
      (fun y => (hva2 y).trans_eq (by rw [hTR_r0_2]; ring))
    let z0 : Sphere d := restrictSphere U (e0 d)
    have hsupp_sph : ∀ ζ : Sphere d, r0 < ‖ζ.1 - z0.1‖ → H ζ.1 * v_a a ζ.1 = 0 := fun ζ hζ => by
      have hvz : vExt ζ.1 = 0 := by rw [hvExt_eq ζ]; exact eaMicroPush_zero_outside_cap hd U hR_pos hT_pos hTR hw_supp hζ
      dsimp [v_a]; rw [hvz]; simp
    have hcc := hC12 hN hx z0 (r := r0) (B := 4 * (M_d * R⁻¹ * (4 * C_v * B * T)))
      hr0_pos hr0_14 (by positivity) (hH_cd.mul hva_cd) hsupp_sph hprod.1 hprod.2.1 hprod.2.2
    have h1r : 1 + r0 / hScale d N ≤ 4 * T := by
      have hEq : r0 / hScale d N = 2 * T := by dsimp [r0, R, R_scale]; field_simp [(hScale_pos (d := d) (N := N) (by omega)).ne']
      rw [hEq]; linarith
    have hpow : (1 + r0 / hScale d N) ^ (d - 1) ≤ (4 * T) ^ (d - 1) :=
      pow_le_pow_left₀ (by have := hScale_pos (d := d) (N := N) (by omega); positivity) h1r (d - 1)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hTpow : T * T ^ (d - 1) = T ^ d := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    calc 2 * |sphDisc d N x (fun y => H y * v_a a y)|
        ≤ 2 * (C12 * (4 * (M_d * R⁻¹ * (4 * C_v * B * T))) * (4 * T) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left (hcc.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (by norm_num)
      _ = 2 * C12 * (4 * (M_d * (4 * C_v))) * (4 : ℝ) ^ (d - 1) * B * (T * T ^ (d - 1)) / R := by
          rw [mul_pow, div_eq_mul_inv]; ring
      _ = 2 * C12 * (4 * (M_d * (4 * C_v))) * (4 : ℝ) ^ (d - 1) * B * T ^ d / R := by rw [hTpow]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : Fin (d + 1), |B_loc d N x (fun _ => 1) (v_a a) (g_a a)|
      ≤ ∑ _a : Fin (d + 1), (2 * C12 * (4 * (M_d * (4 * C_v))) * (4 : ℝ) ^ (d - 1) * B * T ^ d / R) :=
        Finset.sum_le_sum fun a _ => ha_bd a
    _ = C_far * B * T ^ d / R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [C_far]; ring

/-! ### Section 3: Uniform `C^2` Bounds on `H_{t,a}(ζ)` on `Sphere d` and Medium-Scale Shell Bound -/

/-- For any dyadic shell `f_t = shellKVec ((2t)^(-2)) (t^(-2))` with `1 ≤ t ≤ R / 16`,
the centered shell force field `H_{t,a}(y) = sphDisc (fun η => fderiv f_t (R (y - η)) e_a)` is `C^2`
and satisfies `‖D^k H_{t,a} ζ‖ ≤ M_sh * t⁻¹ * (t / R)^(-k)` at every `ζ ∈ Sphere d` (`k = 0, 1, 2`). -/
theorem shell_H_sphere_bounds (d : ℕ) (hd : 2 ≤ d) :
    ∃ M_sh > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ {t : ℝ}, 1 ≤ t → t ≤ R_scale d N / 16 → ∀ a : Fin (d + 1),
        let R := R_scale d N
        let f := shellKVec (d + 1) ((d : ℝ) - 1) ((2 * t) ^ (-2 : ℝ)) (t ^ (-2 : ℝ))
        let H : E d → ℝ := fun y => sphDisc d N x (fun η => fderiv ℝ f (R • (y - η)) (EuclideanSpace.single a 1))
        ContDiff ℝ 2 H ∧
        (∀ ζ : Sphere d, |H ζ.1| ≤ M_sh * t⁻¹) ∧
        (∀ ζ : Sphere d, ‖fderiv ℝ H ζ.1‖ ≤ M_sh * t⁻¹ * (t / R)⁻¹) ∧
        (∀ ζ : Sphere d, ‖iteratedFDeriv ℝ 2 H ζ.1‖ ≤ M_sh * t⁻¹ * (t / R) ^ (-2 : ℝ)) := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C_sgc, hCsgc_pos, hCsgc⟩ := sphere_gauss_count_bound d hd (c_g := 8) (by norm_num)
  obtain ⟨Cs1, hCs1_pos, hCs1⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 1 hs_pos
  obtain ⟨Cs2, hCs2_pos, hCs2⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 2 hs_pos
  obtain ⟨Cs3, hCs3_pos, hCs3⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 3 hs_pos
  obtain ⟨Cs4, hCs4_pos, hCs4⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 4 hs_pos
  obtain ⟨Cs5, hCs5_pos, hCs5⟩ := shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) 5 hs_pos
  obtain ⟨Cs, hCs_pos, hCs_all⟩ : ∃ Cs > 0, ∀ {t : ℝ}, 0 < t → ∀ k ≤ 5, 1 ≤ k →
      ∀ z : E d, ‖iteratedFDeriv ℝ k (shellKVec (d + 1) ((d : ℝ) - 1) ((2 * t) ^ (-2 : ℝ)) (t ^ (-2 : ℝ))) z‖ ≤
        Cs * t ^ (-((d : ℝ) - 1) - (k : ℝ)) * Real.exp (-(‖z‖ ^ 2) / (8 * t ^ 2)) := by
    refine ⟨max Cs1 (max Cs2 (max Cs3 (max Cs4 Cs5))), by positivity, fun {t} ht k hk1 hk2 z => ?_⟩
    interval_cases k
    · exact (hCs1 t ht z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le)
    · exact (hCs2 t ht z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le)
    · exact (hCs3 t ht z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le)
    · exact (hCs4 t ht z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le)
    · exact (hCs5 t ht z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le)
  let M_sh : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2 * C_sgc * Cs
  refine ⟨M_sh, by positivity, fun {N} hN {x} hx {t} ht1 htR a => ?_⟩
  dsimp only
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have ht_pos : 0 < t := by linarith
  have htr_pos : 0 < t / R := div_pos ht_pos hR_pos
  let f := shellKVec (d + 1) ((d : ℝ) - 1) ((2 * t) ^ (-2 : ℝ)) (t ^ (-2 : ℝ))
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    shellKVec_contDiff_infty hs_pos (Real.rpow_pos_of_pos (by positivity) _) (by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_neg ht_pos.le,
        Real.rpow_natCast, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (by nlinarith))
  let g_a : E d → E d → ℝ := fun y η => fderiv ℝ f (R • (y - η)) (EuclideanSpace.single a 1)
  let H : E d → ℝ := fun y => sphDisc d N x (g_a y)
  have hsg := shift_grad_deriv_bounds hf_cd hR_pos a
  obtain ⟨hH_cd, hH_d1, hH_d2⟩ := sphDisc_contDiff_two x (fun η => (hsg.1 η).of_le (by simp))
    hsg.2.2.1 hsg.2.2.2.1 hsg.2.2.2.2.1
  -- Key algebraic identity: `R^q * t^(-(d-1) - (p+q+1)) = t^(-d) * (t/R)^(-p) * (t/R)^(-q)` (wait: `p, q ≤ 2`)!
  have hnorm_symm : ∀ (ζ : Sphere d) (η : E d), ‖R • (ζ.1 - η)‖ = R * ‖η - ζ.1‖ := fun ζ η => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, norm_sub_rev]
  have ht_mul : t ^ (-(d : ℝ)) * t ^ (d - 1) = t⁻¹ := by
    rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht_pos, ← Real.rpow_neg_one t]
    congr 1; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  have htr_inv : (t / R)⁻¹ = R / t := inv_div t R
  have htr_m2 : (t / R) ^ (-2 : ℝ) = (R / t) ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg htr_pos.le, Real.rpow_natCast, ← inv_pow, htr_inv]
  have hpow_shift : ∀ (m : ℕ), R ^ m * t ^ (-((d : ℝ) - 1) - ((m + 1 : ℕ) : ℝ)) = t ^ (-(d : ℝ)) * (R / t) ^ m := fun m => by
    rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast t m, ← Real.rpow_neg ht_pos.le]
    calc R ^ m * t ^ (-((d : ℝ) - 1) - ((m + 1 : ℕ) : ℝ))
        = R ^ m * (t ^ (-(d : ℝ)) * t ^ (-(m : ℝ))) := by
            rw [← Real.rpow_add ht_pos]; congr 2; push_cast; ring
      _ = _ := by ring
  refine ⟨hH_cd, fun ζ => ?_, fun ζ => ?_, fun ζ => ?_⟩
  · -- `|H ζ.1| ≤ M_sh * t⁻¹`
    have hsgc := hCsgc hN hx ζ ht1 htR (M := Cs * t ^ (-(d : ℝ))) (by positivity) ((hsg.2.1 ζ.1).of_le (by simp))
      (fun η => (hsg.2.2.2.2.2.1 ζ.1 η).trans ((hCs_all ht_pos 1 (by omega) le_rfl _).trans_eq (by
        rw [hnorm_symm ζ η, show (-((d : ℝ) - 1) - ((1 : ℕ) : ℝ)) = -(d : ℝ) by push_cast; ring])))
      (fun η => (hsg.2.2.2.2.2.2.2.2.1 ζ.1 η).trans (by
        refine (mul_le_mul_of_nonneg_left (hCs_all ht_pos 2 (by omega) (by omega) _) hR_pos.le).trans_eq ?_
        rw [hnorm_symm ζ η, htr_inv]
        have hp : R * t ^ (-((d : ℝ) - 1) - 2) = t ^ (-(d : ℝ)) * (R / t) := by
          have := hpow_shift 1; rw [pow_one, pow_one, Nat.cast_add, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] at this; exact this
        change R * (Cs * t ^ (-((d : ℝ) - 1) - (2 : ℝ)) * _) = _
        calc R * (Cs * t ^ (-((d : ℝ) - 1) - 2) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)))
            = Cs * (R * t ^ (-((d : ℝ) - 1) - 2)) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)) := by ring
          _ = Cs * t ^ (-(d : ℝ)) * (R / t) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)) := by rw [hp]; ring))
      (fun η => (hsg.2.2.2.2.2.2.2.2.2.1 ζ.1 η).trans (by
        refine (mul_le_mul_of_nonneg_left (hCs_all ht_pos 3 (by omega) (by omega) _) (sq_nonneg R)).trans_eq ?_
        rw [hnorm_symm ζ η, htr_m2]
        have hp : R ^ 2 * t ^ (-((d : ℝ) - 1) - 3) = t ^ (-(d : ℝ)) * (R / t) ^ 2 := by
          have := hpow_shift 2; rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, show (2 : ℝ) + 1 = 3 by norm_num] at this; exact this
        change R ^ 2 * (Cs * t ^ (-((d : ℝ) - 1) - (3 : ℝ)) * _) = _
        calc R ^ 2 * (Cs * t ^ (-((d : ℝ) - 1) - 3) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)))
            = Cs * (R ^ 2 * t ^ (-((d : ℝ) - 1) - 3)) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)) := by ring
          _ = Cs * t ^ (-(d : ℝ)) * (R / t) ^ 2 * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)) := by rw [hp]; ring))
    refine hsgc.trans ?_
    have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
      nlinarith
    calc C_sgc * (Cs * t ^ (-(d : ℝ))) * t ^ (d - 1)
        = C_sgc * Cs * (t ^ (-(d : ℝ)) * t ^ (d - 1)) := by ring
      _ = C_sgc * Cs * t⁻¹ := by rw [ht_mul]
      _ ≤ M_sh * t⁻¹ := by dsimp [M_sh]; nlinarith [show 0 ≤ C_sgc * Cs * t⁻¹ by positivity]
  · -- `‖fderiv ℝ H ζ.1‖ ≤ M_sh * t⁻¹ * (t / R)⁻¹`
    refine (opNorm_clm_real_le_basis (fderiv ℝ H ζ.1) (by positivity)
      (M := C_sgc * Cs * t⁻¹ * (t / R)⁻¹) fun b => ?_).trans ?_
    · rw [hH_d1 ζ.1 (EuclideanSpace.single b 1)]
      have hcd_b : ContDiff ℝ 2 (fun η => fderiv ℝ (fun z => g_a z η) ζ.1 (EuclideanSpace.single b (1 : ℝ))) :=
        shift_grad_coord_d1_contDiff hf_cd R a b ζ.1
      have hsgc := hCsgc hN hx ζ ht1 htR (M := Cs * t ^ (-(d : ℝ)) * (R / t)) (by positivity) hcd_b
        (fun η => (hsg.2.2.2.2.2.2.1 ζ.1 η (EuclideanSpace.single b 1)).trans (by
          simp only [norm_euc_single, mul_one]
          refine (mul_le_mul_of_nonneg_left (hCs_all ht_pos 2 (by omega) (by omega) _) hR_pos.le).trans_eq ?_
          rw [hnorm_symm ζ η]
          have hp : R * t ^ (-((d : ℝ) - 1) - 2) = t ^ (-(d : ℝ)) * (R / t) := by
            have := hpow_shift 1; rw [pow_one, pow_one, Nat.cast_add, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] at this; exact this
          change R * (Cs * t ^ (-((d : ℝ) - 1) - (2 : ℝ)) * _) = _
          calc R * (Cs * t ^ (-((d : ℝ) - 1) - 2) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)))
              = Cs * (R * t ^ (-((d : ℝ) - 1) - 2)) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)) := by ring
            _ = _ := by rw [hp]; ring))
        (fun η => (hsg.2.2.2.2.2.2.2.2.2.2.1 ζ.1 η (EuclideanSpace.single b 1)).trans (by
          simp only [norm_euc_single, mul_one]
          refine (mul_le_mul_of_nonneg_left (hCs_all ht_pos 3 (by omega) (by omega) _) (sq_nonneg R)).trans_eq ?_
          rw [hnorm_symm ζ η, htr_inv]
          have hp : R ^ 2 * t ^ (-((d : ℝ) - 1) - 3) = t ^ (-(d : ℝ)) * (R / t) ^ 2 := by
            have := hpow_shift 2; rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, show (2 : ℝ) + 1 = 3 by norm_num] at this; exact this
          change R ^ 2 * (Cs * t ^ (-((d : ℝ) - 1) - (3 : ℝ)) * _) = _
          calc R ^ 2 * (Cs * t ^ (-((d : ℝ) - 1) - 3) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)))
              = Cs * (R ^ 2 * t ^ (-((d : ℝ) - 1) - 3)) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)) := by ring
            _ = _ := by rw [hp]; ring))
        (fun η => (hsg.2.2.2.2.2.2.2.2.2.2.2.1 ζ.1 η (EuclideanSpace.single b 1)).trans (by
          simp only [norm_euc_single, mul_one]
          refine (mul_le_mul_of_nonneg_left (hCs_all ht_pos 4 (by omega) (by omega) _) (by positivity)).trans_eq ?_
          rw [hnorm_symm ζ η, htr_m2]
          have hp : R ^ 3 * t ^ (-((d : ℝ) - 1) - 4) = t ^ (-(d : ℝ)) * (R / t) ^ 3 := by
            have := hpow_shift 3; rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, show (3 : ℝ) + 1 = 4 by norm_num] at this; exact this
          change R ^ 3 * (Cs * t ^ (-((d : ℝ) - 1) - (4 : ℝ)) * _) = _
          calc R ^ 3 * (Cs * t ^ (-((d : ℝ) - 1) - 4) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)))
              = Cs * (R ^ 3 * t ^ (-((d : ℝ) - 1) - 4)) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)) := by ring
            _ = _ := by rw [hp]; ring))
      refine hsgc.trans_eq ?_
      rw [htr_inv]
      calc C_sgc * (Cs * t ^ (-(d : ℝ)) * (R / t)) * t ^ (d - 1)
          = C_sgc * Cs * (t ^ (-(d : ℝ)) * t ^ (d - 1)) * (R / t) := by ring
        _ = C_sgc * Cs * t⁻¹ * (R / t) := by rw [ht_mul]
    · dsimp [M_sh]
      have hd1 : ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
        nlinarith
      nlinarith [show 0 ≤ C_sgc * Cs * t⁻¹ * (t / R)⁻¹ by positivity]
  · -- `‖iteratedFDeriv ℝ 2 H ζ.1‖ ≤ M_sh * t⁻¹ * (t / R)^(-2)`
    refine (opNorm_cmm2_real_le_basis (iteratedFDeriv ℝ 2 H ζ.1) (by positivity)
      (M := C_sgc * Cs * t⁻¹ * (t / R) ^ (-2 : ℝ)) fun b c => ?_).trans_eq (by dsimp [M_sh]; ring)
    rw [hH_d2 ζ.1 (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)]
    have hcd_bc : ContDiff ℝ 2 (fun η => iteratedFDeriv ℝ 2 (fun z => g_a z η) ζ.1
        ![EuclideanSpace.single b (1 : ℝ), EuclideanSpace.single c (1 : ℝ)]) :=
      shift_grad_coord_d2_contDiff hf_cd R a b c ζ.1
    have hsgc := hCsgc hN hx ζ ht1 htR (M := Cs * t ^ (-(d : ℝ)) * (R / t) ^ 2) (by positivity) hcd_bc
      (fun η => (hsg.2.2.2.2.2.2.2.1 ζ.1 η (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)).trans (by
        simp only [norm_euc_single, mul_one]
        refine (mul_le_mul_of_nonneg_left (hCs_all ht_pos 3 (by omega) (by omega) _) (sq_nonneg R)).trans_eq ?_
        rw [hnorm_symm ζ η]
        have hp : R ^ 2 * t ^ (-((d : ℝ) - 1) - 3) = t ^ (-(d : ℝ)) * (R / t) ^ 2 := by
          have := hpow_shift 2; rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, show (2 : ℝ) + 1 = 3 by norm_num] at this; exact this
        change R ^ 2 * (Cs * t ^ (-((d : ℝ) - 1) - (3 : ℝ)) * _) = _
        calc R ^ 2 * (Cs * t ^ (-((d : ℝ) - 1) - 3) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)))
            = Cs * (R ^ 2 * t ^ (-((d : ℝ) - 1) - 3)) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)) := by ring
          _ = _ := by rw [hp]; ring))
      (fun η => (hsg.2.2.2.2.2.2.2.2.2.2.2.2.1 ζ.1 η (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)).trans (by
        simp only [norm_euc_single, mul_one]
        refine (mul_le_mul_of_nonneg_left (hCs_all ht_pos 4 (by omega) (by omega) _) (by positivity)).trans_eq ?_
        rw [hnorm_symm ζ η, htr_inv]
        have hp : R ^ 3 * t ^ (-((d : ℝ) - 1) - 4) = t ^ (-(d : ℝ)) * (R / t) ^ 3 := by
          have := hpow_shift 3; rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, show (3 : ℝ) + 1 = 4 by norm_num] at this; exact this
        change R ^ 3 * (Cs * t ^ (-((d : ℝ) - 1) - (4 : ℝ)) * _) = _
        calc R ^ 3 * (Cs * t ^ (-((d : ℝ) - 1) - 4) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)))
            = Cs * (R ^ 3 * t ^ (-((d : ℝ) - 1) - 4)) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)) := by ring
          _ = _ := by rw [hp]; ring))
      (fun η => (hsg.2.2.2.2.2.2.2.2.2.2.2.2.2 ζ.1 η (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)).trans (by
        simp only [norm_euc_single, mul_one]
        refine (mul_le_mul_of_nonneg_left (hCs_all ht_pos 5 (by omega) (by omega) _) (by positivity)).trans_eq ?_
        rw [hnorm_symm ζ η, htr_m2]
        have hp : R ^ 4 * t ^ (-((d : ℝ) - 1) - 5) = t ^ (-(d : ℝ)) * (R / t) ^ 4 := by
          have := hpow_shift 4; rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, show (4 : ℝ) + 1 = 5 by norm_num] at this; exact this
        change R ^ 4 * (Cs * t ^ (-((d : ℝ) - 1) - (5 : ℝ)) * _) = _
        calc R ^ 4 * (Cs * t ^ (-((d : ℝ) - 1) - 5) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)))
            = Cs * (R ^ 4 * t ^ (-((d : ℝ) - 1) - 5)) * Real.exp (-(R * ‖η - ζ.1‖) ^ 2 / (8 * t ^ 2)) := by ring
          _ = _ := by rw [hp]; ring))
    refine hsgc.trans_eq ?_
    rw [htr_m2]
    calc C_sgc * (Cs * t ^ (-(d : ℝ)) * (R / t) ^ 2) * t ^ (d - 1)
        = C_sgc * Cs * (t ^ (-(d : ℝ)) * t ^ (d - 1)) * (R / t) ^ 2 := by ring
      _ = C_sgc * Cs * t⁻¹ * (R / t) ^ 2 := by rw [ht_mul]

/-- Medium-scale single-shell bound (`T ≤ t ≤ R / 16`):
`|B_sph_smooth (fderiv shellKVec_t)| ≤ C_med * B * T^d / t`. -/
theorem B_sph_shell_med_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_med > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {T t B : ℝ}, 1 ≤ T → T ≤ t → t ≤ R_scale d N / 16 → 0 ≤ B →
        ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
          (∀ u : Ed d, T ≤ ‖u‖ → w u = 0) →
          (∀ u : Ed d, ‖w u‖ ≤ B * T) →
          (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
          (∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T) →
          |B_sph_smooth d N x (eaMicroPush d hd U (R_scale d N) w)
            (fderiv ℝ (shellKVec (d + 1) ((d : ℝ) - 1) ((2 * t) ^ (-2 : ℝ)) (t ^ (-2 : ℝ))))| ≤
            C_med * B * T ^ d / t := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C12, hC12_pos, hC12⟩ := coarse_smooth_count_bound hd
  obtain ⟨M_sh, hMsh_pos, hH_sh⟩ := shell_H_sphere_bounds d hd
  obtain ⟨C_v, hCv_pos, hvExt_ex⟩ := exists_vExt d hd
  obtain ⟨χ_ring, K_ring, hKring1, hχr_cd, hχr_sph, hχr_zero, hχr0, hχr1, hχr2⟩ := exists_sphere_ring_bump d
  let C_med : ℝ := 2 * ((d + 1 : ℕ) : ℝ) * C12 * (1024 * (M_sh * (4 * (K_ring * (4 * C_v))))) * (4 : ℝ) ^ (d - 1)
  refine ⟨C_med, by positivity, fun {N} hN {x} hx U {T t B} hT1 hTt htR hB {w} hw hw_supp hw0 hw1 hw2 => ?_⟩
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have hT_pos : 0 < T := by linarith
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hTR : T ≤ R / 16 := by linarith
  obtain ⟨vExt, hvExt_cd, hvExt_eq, hv0, hv1, hv2⟩ :=
    hvExt_ex U hR_pos hT_pos hTR hB (hw.of_le (by simp)) hw_supp hw0 hw1 hw2
  let f := shellKVec (d + 1) ((d : ℝ) - 1) ((2 * t) ^ (-2 : ℝ)) (t ^ (-2 : ℝ))
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    shellKVec_contDiff_infty hs_pos (Real.rpow_pos_of_pos (by positivity) _) (by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_neg ht_pos.le,
        Real.rpow_natCast, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (by nlinarith))
  have hf_even : ∀ z : E d, f (-z) = f z := fun z => by simp [f, shellKVec]
  let g_a : Fin (d + 1) → E d → E d → ℝ := fun a y η => fderiv ℝ f (R • (y - η)) (EuclideanSpace.single a 1)
  let v_a : Fin (d + 1) → E d → ℝ := fun a y => (vExt y).ofLp a
  rw [B_sph_smooth_coord_decomp hd x hf_cd hvExt_cd.continuous hvExt_eq]
  have ha_bd : ∀ a : Fin (d + 1), |B_loc d N x (fun _ => 1) (v_a a) (g_a a)| ≤
      2 * C12 * (1024 * (M_sh * (4 * (K_ring * (4 * C_v))))) * (4 : ℝ) ^ (d - 1) * B * T ^ d / t := fun a => by
    have hsg := shift_grad_deriv_bounds hf_cd hR_pos a
    have hTR_pos : 0 < T / R := div_pos hT_pos hR_pos
    obtain ⟨hva_cd, hva0, hva1, hva2⟩ := vExt_coord_deriv_bounds hvExt_cd hTR_pos hv0 hv1 hv2 a
    have hg_odd : ∀ y z : E d, g_a a z y = -g_a a y z := fun y z => by
      dsimp [g_a]; rw [show R • (z - y) = -(R • (y - z)) by rw [← smul_neg, neg_sub], fderiv_even_odd hf_cd hf_even]
    rw [B_loc_one_odd_eq x (v_a a) (g_a a) hva_cd.continuous hsg.2.2.1 hg_odd]
    let H : E d → ℝ := fun y => sphDisc d N x (g_a a y)
    obtain ⟨hH_cd, hH0, hH1, hH2⟩ := hH_sh hN hx ht1 htR a
    let r0 : ℝ := 2 * T / R
    have hr0_pos : 0 < r0 := by positivity
    have hr0_14 : r0 ≤ 1 / 4 := by dsimp [r0]; rw [div_le_iff₀ hR_pos]; linarith
    have hr0_ge1 : (1 : ℝ) ≤ r0⁻¹ := by rw [one_le_inv₀ hr0_pos]; linarith
    have hr0_m2_ge1 : (1 : ℝ) ≤ r0 ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hr0_pos.le, Real.rpow_natCast, ← inv_pow]; nlinarith
    -- Since `T ≤ t`, `(t / R)⁻¹ ≤ (T / R)⁻¹ = 2 * r0⁻¹` and `(t / R)^(-2) ≤ 4 * r0^(-2)`!
    have htr_inv_le : (t / R)⁻¹ ≤ 2 * r0⁻¹ := by
      rw [inv_div, show 2 * r0⁻¹ = R / T by dsimp [r0]; field_simp [hT_pos.ne', hR_pos.ne']]
      exact div_le_div_of_nonneg_left hR_pos.le hT_pos hTt
    have htr_m2_le : (t / R) ^ (-2 : ℝ) ≤ 4 * r0 ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (div_pos ht_pos hR_pos).le,
        Real.rpow_neg hr0_pos.le, Real.rpow_natCast, Real.rpow_natCast, ← inv_pow, ← inv_pow]
      have h1 : (t / R)⁻¹ ^ 2 ≤ (2 * r0⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) htr_inv_le 2
      linarith [show (2 * r0⁻¹) ^ 2 = 4 * r0⁻¹ ^ 2 by ring]
    have hTR_r0_1 : (T / R)⁻¹ = 2 * r0⁻¹ := by dsimp [r0]; field_simp [hT_pos.ne', hR_pos.ne']
    have hTR_r0_2 : (T / R) ^ (-2 : ℝ) = 4 * r0 ^ (-2 : ℝ) := by
      have hEq : r0 = 2 * (T / R) := by dsimp [r0]; ring
      rw [hEq, Real.mul_rpow (by norm_num) (by positivity)]; norm_num; ring
    -- Multiply `v_a a` by `χ_ring` so `ψ` vanishes on `‖y‖ ≤ 3/4` and equals `v_a a` on `Sphere d`
    let ψ : E d → ℝ := fun y => χ_ring y * v_a a y
    have hψ_cd : ContDiff ℝ 2 ψ := (hχr_cd.of_le (by simp)).mul hva_cd
    have hψ_bd := norm_iteratedFDeriv_mul_le_two (hχr_cd.of_le (by simp)) hva_cd
      (Bf := K_ring) (Bg := 4 * C_v * B * T) (r := r0) (by linarith) (by positivity) hr0_pos
      hχr0 (fun y => (hχr1 y).trans (le_mul_of_one_le_right (by linarith) hr0_ge1))
      (fun y => (hχr2 y).trans (le_mul_of_one_le_right (by linarith) hr0_m2_ge1))
      (fun y => (hva0 y).trans (by nlinarith [show 0 ≤ C_v * B * T by positivity]))
      (fun y => (hva1 y).trans (by rw [hTR_r0_1]; nlinarith [show 0 ≤ C_v * B * T * r0⁻¹ by positivity]))
      (fun y => (hva2 y).trans_eq (by rw [hTR_r0_2]; ring))
    -- Apply `radProj_mul_contDiff_bounds` to `H` and `ψ` at scale `r0` (with `M_H = 4 * M_sh * t⁻¹`)!
    have hH_r0 := radProj_mul_contDiff_bounds hH_cd hψ_cd
      (fun y hy => by dsimp [ψ]; rw [hχr_zero y hy, zero_mul])
      (M_H := 4 * M_sh * t⁻¹) (M_ψ := 4 * (K_ring * (4 * C_v * B * T))) (r := r0)
      (by positivity) (by positivity) hr0_pos (by linarith)
      (fun ζ => (hH0 ζ).trans (by nlinarith [show 0 ≤ M_sh * t⁻¹ by positivity]))
      (fun ζ => (hH1 ζ).trans (by
        have h1 := mul_le_mul_of_nonneg_left htr_inv_le (show 0 ≤ M_sh * t⁻¹ by positivity)
        nlinarith [show 0 ≤ M_sh * t⁻¹ * r0⁻¹ by positivity]))
      (fun ζ => (hH2 ζ).trans (by
        have h1 := mul_le_mul_of_nonneg_left htr_m2_le (show 0 ≤ M_sh * t⁻¹ by positivity)
        linarith))
      hψ_bd.1 hψ_bd.2.1 hψ_bd.2.2
    let F : E d → ℝ := fun y => if 1 / 2 < ‖y‖ then H (radProj y) * ψ y else 0
    have hF_sph : ∀ ζ : Sphere d, F ζ.1 = H ζ.1 * v_a a ζ.1 := fun ζ => by
      dsimp only [F, ψ]
      have h12 : (1 / 2 : ℝ) < ‖ζ.1‖ := by rw [norm_sphere_val ζ]; norm_num
      simp only [h12, ↓reduceIte, radProj_sphere ζ, hχr_sph ζ, one_mul]
    have hdisc_eq : sphDisc d N x (fun y => H y * v_a a y) = sphDisc d N x F := by
      unfold sphDisc
      have hs1 : ∑ j : Fin N, H (x j).1 * v_a a (x j).1 = ∑ j : Fin N, F (x j).1 :=
        Finset.sum_congr rfl fun j _ => (hF_sph (x j)).symm
      have hs2 : ∫ η : Sphere d, H η.1 * v_a a η.1 ∂(σ d) = ∫ η : Sphere d, F η.1 ∂(σ d) :=
        integral_congr_ae (Eventually.of_forall fun η => (hF_sph η).symm)
      rw [hs1, hs2]
    let z0 : Sphere d := restrictSphere U (e0 d)
    have hsupp_sph : ∀ ζ : Sphere d, r0 < ‖ζ.1 - z0.1‖ → F ζ.1 = 0 := fun ζ hζ => by
      rw [hF_sph ζ]
      have hvz : vExt ζ.1 = 0 := by rw [hvExt_eq ζ]; exact eaMicroPush_zero_outside_cap hd U hR_pos hT_pos hTR hw_supp hζ
      dsimp [v_a]; rw [hvz]; simp
    have hcc := hC12 hN hx z0 (r := r0) (B := 256 * (4 * M_sh * t⁻¹ * (4 * (K_ring * (4 * C_v * B * T)))))
      hr0_pos hr0_14 (by positivity) hH_r0.1 hsupp_sph hH_r0.2.2.1 hH_r0.2.2.2.1 hH_r0.2.2.2.2
    -- Wait: notice `256 * 4 = 1024`, so bump `C_med` factor `256` -> `1024`? Let's absorb via `M_H = M_sh * t⁻¹`?
    -- Wait: `hH1` has `2 * r0⁻¹` and `hH2` has `4 * r0^(-2)`, so `4 * M_sh * t⁻¹` is exact, and we just put `1024` in `C_med`!
    -- Wait: let's check `C_med` above: `256 * 4 = 1024`, so let's keep `M_H = 4 * M_sh * t⁻¹` and adjust `C_med` below!
    have h1r : 1 + r0 / hScale d N ≤ 4 * T := by
      have hEq : r0 / hScale d N = 2 * T := by dsimp [r0, R, R_scale]; field_simp [(hScale_pos (d := d) (N := N) (by omega)).ne']
      rw [hEq]; linarith
    have hpow : (1 + r0 / hScale d N) ^ (d - 1) ≤ (4 * T) ^ (d - 1) :=
      pow_le_pow_left₀ (by have := hScale_pos (d := d) (N := N) (by omega); positivity) h1r (d - 1)
    rw [hdisc_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hTpow : T * T ^ (d - 1) = T ^ d := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    calc 2 * |sphDisc d N x F|
        ≤ 2 * (C12 * (256 * (4 * M_sh * t⁻¹ * (4 * (K_ring * (4 * C_v * B * T))))) * (4 * T) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left (hcc.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (by norm_num)
      _ = 2 * C12 * (1024 * (M_sh * (4 * (K_ring * (4 * C_v))))) * (4 : ℝ) ^ (d - 1) * B * (T * T ^ (d - 1)) / t := by
          rw [mul_pow, div_eq_mul_inv]; ring
      _ = 2 * C12 * (1024 * (M_sh * (4 * (K_ring * (4 * C_v))))) * (4 : ℝ) ^ (d - 1) * B * T ^ d / t := by rw [hTpow]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : Fin (d + 1), |B_loc d N x (fun _ => 1) (v_a a) (g_a a)|
      ≤ ∑ _a : Fin (d + 1), (2 * C12 * (1024 * (M_sh * (4 * (K_ring * (4 * C_v))))) * (4 : ℝ) ^ (d - 1) * B * T ^ d / t) :=
        Finset.sum_le_sum fun a _ => ha_bd a
    _ = C_med * B * T ^ d / t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [C_med]; ring

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailFarMed
