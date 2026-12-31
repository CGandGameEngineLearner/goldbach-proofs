import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoundaryInversionSmooth
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv (exists_smooth_step)
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback

private def ambProj (d : ℕ) (i : Fin (d + 1)) : E d →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma ambProj_apply (d : ℕ) (i : Fin (d + 1)) (x : E d) :
    ambProj d i x = x.ofLp i := rfl

private lemma toMatrix_basisFun_apply {d : ℕ} (L : Ed d →L[ℝ] Ed d) (i j : Fin d) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap i j =
    (L (EuclideanSpace.single j 1)).ofLp i := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  rfl

private lemma norm_fderiv_fderiv_eq {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (f : E₁ → E₂) (x : E₁) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]

/-! ### Section 1: Scaling, Equal-Area Chart at Arbitrary Center, and Measure Pushforward -/

/-- Inverse total surface area of `S^d`, the constant flat density of `N • σ d` in microscopic
equal-area coordinates. -/
def ρ_sph (d : ℕ) : ℝ :=
  ((volume : Measure (E d)).toSphere Set.univ).toReal⁻¹

lemma toSphere_univ_toReal_pos (d : ℕ) :
    0 < ((volume : Measure (E d)).toSphere Set.univ).toReal :=
  ENNReal.toReal_pos (toSphere_univ_ne_zero d) (toSphere_univ_ne_top d)

lemma ρ_sph_pos (d : ℕ) : 0 < ρ_sph d :=
  inv_pos.mpr (toSphere_univ_toReal_pos d)

/-- Microscopic radius `R = hScale(d, N)⁻¹ = N^(1/d)`. -/
def R_scale (d N : ℕ) : ℝ := (hScale d N)⁻¹

lemma R_scale_pos {d N : ℕ} (hN : 1 ≤ N) : 0 < R_scale d N :=
  inv_pos.mpr (hScale_pos hN)

lemma R_scale_ge_one {d N : ℕ} (hN : 1 ≤ N) : 1 ≤ R_scale d N := by
  unfold R_scale
  exact one_le_inv₀ (hScale_pos hN) |>.mpr (hScale_le_one hN)

lemma R_scale_pow_d {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    (R_scale d N) ^ d = (N : ℝ) := by
  unfold R_scale
  rw [inv_pow, hScale_pow_d hd hN, inv_inv]

lemma R_scale_pow_sub_one {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    (R_scale d N) ^ (d - 1) = (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  unfold R_scale
  rw [inv_pow, ← inv_hScale_pow_sub_one hd hN, inv_pow]

lemma R_scale_rpow_neg_s {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    (R_scale d N) ^ (-((d : ℝ) - 1)) = ((N : ℝ) ^ (1 - 1 / (d : ℝ)))⁻¹ := by
  have hR : 0 < R_scale d N := R_scale_pos hN
  rw [Real.rpow_neg hR.le, ← R_scale_pow_sub_one hd hN]
  congr 1
  rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]

/-- Equal-area chart centered at `U (e0 d)` on the unit sphere `S^d`. -/
def eaUnit (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (u : Ed d) : E d :=
  U (eaChart0 d hd u)

/-- Sphere-valued equal-area chart centered at `U (e0 d)`. -/
def eaUnitSphere (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (u : Ed d) : Sphere d :=
  restrictSphere U (eaChart0Sphere d hd u)

/-- Microscopic equal-area chart `u ↦ R • U (eaChart0 (R⁻¹ • u))` into `S_R^d`. -/
def eaMicro (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (R : ℝ) (u : Ed d) : E d :=
  R • eaUnit d hd U (R⁻¹ • u)

lemma eaUnit_norm (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) {u : Ed d} (hu : ‖u‖ ≤ 1 / 2) :
    ‖eaUnit d hd U u‖ = 1 := by
  simp [eaUnit, U.norm_map, eaChart0_norm d hd hu]

lemma eaUnit_zero (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) :
    eaUnit d hd U 0 = U (e0 d).1 := by
  simp [eaUnit, eaChart0_zero, e0]

lemma eaUnitSphere_val_of_le (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {u : Ed d} (hu : ‖u‖ ≤ 1 / 2) :
    (eaUnitSphere d hd U u).1 = eaUnit d hd U u := by
  simp [eaUnitSphere, eaUnit, restrictSphere, eaChart0Sphere_val_of_le d hd hu]

lemma eaUnit_bilipschitz (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {u v : Ed d} (hu : u ∈ Metric.closedBall 0 (1 / 2)) (hv : v ∈ Metric.closedBall 0 (1 / 2)) :
    (1 / 2) * ‖u - v‖ ≤ ‖eaUnit d hd U u - eaUnit d hd U v‖ ∧
      ‖eaUnit d hd U u - eaUnit d hd U v‖ ≤ 2 * ‖u - v‖ := by
  have hnorm : ‖eaUnit d hd U u - eaUnit d hd U v‖ = ‖eaChart0 d hd u - eaChart0 d hd v‖ := by
    simp [eaUnit, ← map_sub, U.norm_map]
  rw [hnorm]
  exact eaChart0_bilipschitz d hd u hu v hv

lemma eaMicro_bilipschitz (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ} (hR : 0 < R)
    {u v : Ed d} (hu : ‖u‖ ≤ R / 2) (hv : ‖v‖ ≤ R / 2) :
    (1 / 2) * ‖u - v‖ ≤ ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ∧
      ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ≤ 2 * ‖u - v‖ := by
  have hu' : R⁻¹ • u ∈ Metric.closedBall (0 : Ed d) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 2) := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hR.le)
      _ = 1 / 2 := by field_simp [hR.ne']
  have hv' : R⁻¹ • v ∈ Metric.closedBall (0 : Ed d) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    calc R⁻¹ * ‖v‖ ≤ R⁻¹ * (R / 2) := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hR.le)
      _ = 1 / 2 := by field_simp [hR.ne']
  have hbi := eaUnit_bilipschitz d hd U hu' hv'
  have hdiff : ‖eaMicro d hd U R u - eaMicro d hd U R v‖ =
      R * ‖eaUnit d hd U (R⁻¹ • u) - eaUnit d hd U (R⁻¹ • v)‖ := by
    unfold eaMicro
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have huv : ‖R⁻¹ • u - R⁻¹ • v‖ = R⁻¹ * ‖u - v‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  rw [huv] at hbi
  rw [hdiff]
  constructor
  · calc (1 / 2) * ‖u - v‖ = R * ((1 / 2) * (R⁻¹ * ‖u - v‖)) := by field_simp [hR.ne']
      _ ≤ R * ‖eaUnit d hd U (R⁻¹ • u) - eaUnit d hd U (R⁻¹ • v)‖ :=
          mul_le_mul_of_nonneg_left hbi.1 hR.le
  · calc R * ‖eaUnit d hd U (R⁻¹ • u) - eaUnit d hd U (R⁻¹ • v)‖
        ≤ R * (2 * (R⁻¹ * ‖u - v‖)) := mul_le_mul_of_nonneg_left hbi.2 hR.le
      _ = 2 * ‖u - v‖ := by field_simp [hR.ne']

lemma eaUnit_contDiffOn (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (eaUnit d hd U) (Metric.ball 0 (3 / 4)) :=
  U.toContinuousLinearEquiv.contDiff.comp_contDiffOn (eaChart0_contDiffOn d hd)

lemma eaMicro_contDiffOn (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ (⊤ : ℕ∞) (eaMicro d hd U R) (Metric.ball 0 (3 / 4 * R)) := by
  have hmaps : MapsTo (fun u : Ed d => R⁻¹ • u) (Metric.ball 0 (3 / 4 * R)) (Metric.ball 0 (3 / 4)) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc R⁻¹ * ‖u‖ < R⁻¹ * (3 / 4 * R) := mul_lt_mul_of_pos_left hu (inv_pos.mpr hR)
      _ = 3 / 4 := by field_simp [hR.ne']
  exact ((eaUnit_contDiffOn d hd U).comp
    (contDiffOn_id.const_smul R⁻¹) hmaps).const_smul R

lemma eaUnit_iteratedFDeriv_bound (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    ∃ C > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d), ∀ u ∈ Metric.closedBall (0 : Ed d) (1 / 2),
      ‖iteratedFDeriv ℝ k (eaUnit d hd U) u‖ ≤ C := by
  obtain ⟨C, hC, hbd⟩ := eaChart0_iteratedFDeriv_bound d hd k
  refine ⟨C, hC, fun U u hu => ?_⟩
  change ‖iteratedFDeriv ℝ k (U ∘ eaChart0 d hd) u‖ ≤ C
  rw [U.norm_iteratedFDeriv_comp_left (eaChart0 d hd) u]
  exact hbd u hu

lemma eaMicro_iteratedFDeriv_bound (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    ∃ C > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}, 0 < R →
      ∀ u ∈ Metric.closedBall (0 : Ed d) (R / 2),
        ‖iteratedFDeriv ℝ k (eaMicro d hd U R) u‖ ≤ C * R ^ (1 - (k : ℤ)) := by
  obtain ⟨C, hC, hbd⟩ := eaUnit_iteratedFDeriv_bound d hd k
  refine ⟨C, hC, fun U R hR u hu => ?_⟩
  have hu' : R⁻¹ • u ∈ Metric.closedBall (0 : Ed d) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 2) := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hR.le)
      _ = 1 / 2 := by field_simp [hR.ne']
  have hcd_at : ContDiffAt ℝ k (fun v : Ed d => eaUnit d hd U (R⁻¹ • v)) u := by
    have hmem : u ∈ Metric.ball (0 : Ed d) (3 / 4 * R) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hmaps : MapsTo (fun v : Ed d => R⁻¹ • v) (Metric.ball 0 (3 / 4 * R)) (Metric.ball 0 (3 / 4)) := by
      intro v hv
      rw [Metric.mem_ball, dist_zero_right] at hv ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      calc R⁻¹ * ‖v‖ < R⁻¹ * (3 / 4 * R) := mul_lt_mul_of_pos_left hv (inv_pos.mpr hR)
        _ = 3 / 4 := by field_simp [hR.ne']
    exact (((eaUnit_contDiffOn d hd U).comp (contDiffOn_id.const_smul R⁻¹) hmaps).of_le
      (by simp)).contDiffAt (Metric.isOpen_ball.mem_nhds hmem)
  have hcd_u' : ContDiffAt ℝ k (eaUnit d hd U) (R⁻¹ • u) :=
    ((eaUnit_contDiffOn d hd U).of_le (by simp)).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by norm_num) hu'))
  let L : Ed d →L[ℝ] Ed d := R⁻¹ • ContinuousLinearMap.id ℝ (Ed d)
  have hL_norm : ‖L‖ ≤ R⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hR.le) fun v => by
      simp [L, norm_smul, abs_of_pos hR]
  have h1 : iteratedFDeriv ℝ k (eaMicro d hd U R) u =
      R • iteratedFDeriv ℝ k (eaUnit d hd U ∘ L) u :=
    iteratedFDeriv_const_smul_apply' (a := R) hcd_at
  have h2 : iteratedFDeriv ℝ k (eaUnit d hd U ∘ L) u =
      (iteratedFDeriv ℝ k (eaUnit d hd U) (L u)).compContinuousLinearMap (fun _ => L) := by
    have hs_open : IsOpen (Metric.ball (0 : Ed d) (3 / 4)) := Metric.isOpen_ball
    have hpre_open : IsOpen (L ⁻¹' Metric.ball (0 : Ed d) (3 / 4)) := hs_open.preimage L.continuous
    have hu_pre : u ∈ L ⁻¹' Metric.ball (0 : Ed d) (3 / 4) := by
      show R⁻¹ • u ∈ Metric.ball (0 : Ed d) (3 / 4)
      exact Metric.closedBall_subset_ball (by norm_num) hu'
    have hcw := L.iteratedFDerivWithin_comp_right ((eaUnit_contDiffOn d hd U).of_le (by simp))
      hs_open.uniqueDiffOn hpre_open.uniqueDiffOn (x := u) hu_pre (i := k) le_rfl
    rwa [iteratedFDerivWithin_of_isOpen k hpre_open hu_pre,
      iteratedFDerivWithin_of_isOpen k hs_open hu_pre] at hcw
  rw [h1, h2, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have h3 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k (eaUnit d hd U) (R⁻¹ • u)) (fun _ : Fin k => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
  have hpow : R * (R⁻¹) ^ k = R ^ (1 - (k : ℤ)) := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_one_add₀ hR.ne', sub_eq_add_neg]
  calc R * ‖(iteratedFDeriv ℝ k (eaUnit d hd U) (L u)).compContinuousLinearMap (fun _ => L)‖
      ≤ R * (‖iteratedFDeriv ℝ k (eaUnit d hd U) (R⁻¹ • u)‖ * ‖L‖ ^ k) :=
        mul_le_mul_of_nonneg_left h3 hR.le
    _ ≤ R * (C * (R⁻¹) ^ k) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hbd U (R⁻¹ • u) hu') (pow_le_pow_left₀ (norm_nonneg _) hL_norm k)
            (pow_nonneg (norm_nonneg _) _) hC.le) hR.le
    _ = C * (R * (R⁻¹) ^ k) := by ring
    _ = C * R ^ (1 - (k : ℤ)) := by rw [hpow]

/-- Exact equal-area integral identity at unit scale with arbitrary rotation `U`. -/
theorem integral_eaUnit_eq_sigma (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {S : Set (Ed d)} (hSm : MeasurableSet S) (hS : S ⊆ Metric.ball 0 (1 / 2))
    {f : E d → ℝ}
    (hf : AEStronglyMeasurable (fun y : Sphere d => f y.1)
      ((σ d).restrict ((Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' S)))) :
    ρ_sph d * ∫ u in S, f (eaUnit d hd U u) ∂volume =
      ∫ y in ((Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' S)), f y.1 ∂(σ d) := by
  let A0 : Set (Sphere d) := (Subtype.val : Sphere d → E d) ⁻¹' (eaChart0 d hd '' S)
  let A : Set (Sphere d) := (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' S)
  have hA0_m : MeasurableSet A0 := eaChart0_sphere_preimage_measurableSet d hd hSm hS
  have hpre : restrictSphere U ⁻¹' A = A0 := by
    ext y
    change U y.1 ∈ eaUnit d hd U '' S ↔ y.1 ∈ eaChart0 d hd '' S
    simp only [eaUnit, mem_image]
    constructor
    · rintro ⟨u, hu, heq⟩; exact ⟨u, hu, U.injective heq⟩
    · rintro ⟨u, hu, heq⟩; exact ⟨u, hu, congrArg U heq⟩
  have hA_m : MeasurableSet A := by
    have h1 : A = (restrictSphere U).symm ⁻¹' A0 := by
      ext y
      rw [mem_preimage, ← hpre, mem_preimage]
      change y ∈ A ↔ restrictSphere U ((restrictSphere U).symm y) ∈ A
      rw [Homeomorph.apply_symm_apply]
    rw [h1]
    exact hA0_m.preimage (restrictSphere U).symm.continuous.measurable
  have hmp_sph : MeasurePreserving (restrictSphere U) (σ d) (σ d) :=
    measurePreserving_restrictSphere U
  have hmp_rest : MeasurePreserving (restrictSphere U) ((σ d).restrict A0) ((σ d).restrict A) := by
    have h := hmp_sph.restrict_preimage hA_m
    rwa [hpre] at h
  have hf_toSph : AEStronglyMeasurable (fun y : Sphere d => f (U y.1))
      (((volume : Measure (E d)).toSphere).restrict A0) := by
    have hf_σ0 : AEStronglyMeasurable (fun y : Sphere d => f (U y.1)) ((σ d).restrict A0) :=
      hf.comp_measurePreserving hmp_rest
    have hsm : ((volume : Measure (E d)).toSphere Set.univ) • ((σ d).restrict A0) =
        ((volume : Measure (E d)).toSphere).restrict A0 := by
      unfold σ
      rw [Measure.restrict_smul, smul_smul,
        ENNReal.mul_inv_cancel (toSphere_univ_ne_zero d) (toSphere_univ_ne_top d), one_smul]
    rw [← hsm]
    exact hf_σ0.smul_measure _
  have hint_ea := integral_eaChart0_eq_toSphere d hd hSm hS (f := fun x => f (U x)) hf_toSph
  have hσ_def : (σ d).restrict A0 =
      ((volume : Measure (E d)).toSphere Set.univ)⁻¹ • ((volume : Measure (E d)).toSphere.restrict A0) := by
    unfold σ; rw [Measure.restrict_smul]
  rw [← hmp_rest.integral_comp (restrictSphere U).measurableEmbedding (fun y : Sphere d => f y.1)]
  change ρ_sph d * ∫ u in S, f (U (eaChart0 d hd u)) ∂volume =
    ∫ y in A0, f (U y.1) ∂(σ d)
  rw [hint_ea, hσ_def, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

/-- Exact equal-area integral identity at microscopic scale `R = N^(1/d)`. -/
theorem integral_eaMicro_eq_sigma (d N : ℕ) (hd : 2 ≤ d) (hN : 1 ≤ N)
    (U : E d ≃ₗᵢ[ℝ] E d)
    {S : Set (Ed d)} (hSm : MeasurableSet S) (hS : S ⊆ Metric.ball 0 (R_scale d N / 2))
    {f : E d → ℝ}
    (hf : AEStronglyMeasurable (fun y : Sphere d => f y.1)
      ((σ d).restrict ((Subtype.val : Sphere d → E d) ⁻¹'
        (eaUnit d hd U '' ((fun u : Ed d => (R_scale d N)⁻¹ • u) '' S))))) :
    ρ_sph d * ∫ u in S, f (eaUnit d hd U ((R_scale d N)⁻¹ • u)) ∂volume =
      (N : ℝ) * ∫ y in ((Subtype.val : Sphere d → E d) ⁻¹'
        (eaUnit d hd U '' ((fun u : Ed d => (R_scale d N)⁻¹ • u) '' S))), f y.1 ∂(σ d) := by
  let R := R_scale d N
  have hR : 0 < R := R_scale_pos hN
  let S' : Set (Ed d) := (fun u : Ed d => R⁻¹ • u) '' S
  have hS'_eq : S' = (fun v : Ed d => R • v) ⁻¹' S := by
    ext v; simp only [S', mem_image, mem_preimage]
    constructor
    · rintro ⟨u, hu, rfl⟩; rwa [smul_inv_smul₀ hR.ne']
    · intro hv; exact ⟨R • v, hv, inv_smul_smul₀ hR.ne' v⟩
  have hS'_m : MeasurableSet S' := by
    rw [hS'_eq]; exact hSm.preimage (continuous_const_smul R).measurable
  have hS'_sub : S' ⊆ Metric.ball 0 (1 / 2) := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : ‖u‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hS hu
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    calc R⁻¹ * ‖u‖ < R⁻¹ * (R / 2) := mul_lt_mul_of_pos_left hu' (inv_pos.mpr hR)
      _ = 1 / 2 := by field_simp [hR.ne']
  have hscale : ∫ u in S, f (eaUnit d hd U (R⁻¹ • u)) ∂volume =
      (N : ℝ) * ∫ v in S', f (eaUnit d hd U v) ∂volume := by
    rw [← integral_indicator hSm, ← integral_indicator hS'_m]
    have hcomp := Measure.integral_comp_smul (volume : Measure (Ed d))
      (S.indicator (fun u => f (eaUnit d hd U (R⁻¹ • u)))) R
    have hdet : |(R ^ Module.finrank ℝ (Ed d))⁻¹| = (N : ℝ)⁻¹ := by
      rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hR d)), R_scale_pow_d (by omega) hN]
    rw [hdet, smul_eq_mul] at hcomp
    have hfn : (fun v : Ed d => S.indicator (fun u => f (eaUnit d hd U (R⁻¹ • u))) (R • v)) =
        S'.indicator (fun v => f (eaUnit d hd U v)) := by
      funext v
      by_cases hv : v ∈ S'
      · have hvS : R • v ∈ S := by rwa [hS'_eq] at hv
        simp [Set.indicator_of_mem hv, Set.indicator_of_mem hvS, inv_smul_smul₀ hR.ne']
      · have hvS : R • v ∉ S := by rwa [hS'_eq] at hv
        simp [Set.indicator_of_notMem hv, Set.indicator_of_notMem hvS]
    rw [hfn] at hcomp
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    calc ∫ u : Ed d, S.indicator (fun u => f (eaUnit d hd U (R⁻¹ • u))) u ∂volume
        = (N : ℝ) * ((N : ℝ)⁻¹ * ∫ u : Ed d, S.indicator (fun u => f (eaUnit d hd U (R⁻¹ • u))) u ∂volume) := by
            field_simp [hN_pos.ne']
      _ = (N : ℝ) * ∫ v : Ed d, S'.indicator (fun v => f (eaUnit d hd U v)) v ∂volume := by
            rw [← hcomp]
  rw [hscale, ← mul_assoc, mul_comm (ρ_sph d) (N : ℝ), mul_assoc,
    integral_eaUnit_eq_sigma d hd U hS'_m hS'_sub hf]

/-! ### Section 2: Pulling Back Minimizer Points and CoarseCountHyp to `Ed d` -/

/-- Indices of particles `x j` falling inside the chart ball `eaUnitSphere U (ball 0 (1/4))`. -/
def chartIdx (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (N : ℕ) (x : Fin N → Sphere d) :
    Finset (Fin N) :=
  letI := Classical.decPred fun j : Fin N =>
    0 < (U.symm (x j).1).ofLp 0 ∧ ‖eaChart0Inv d hd (U.symm (x j).1)‖ < 1 / 4
  Finset.univ.filter fun j =>
    0 < (U.symm (x j).1).ofLp 0 ∧ ‖eaChart0Inv d hd (U.symm (x j).1)‖ < 1 / 4

/-- Number of particles inside the chart ball `eaUnitSphere U (ball 0 (1/4))`. -/
def chartCard (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (N : ℕ) (x : Fin N → Sphere d) : ℕ :=
  (chartIdx d hd U N x).card

/-- Equivalence enumerating `chartIdx`. -/
def chartEquiv (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (N : ℕ) (x : Fin N → Sphere d) :
    Fin (chartCard d hd U N x) ≃ {j : Fin N // j ∈ chartIdx d hd U N x} :=
  (Fintype.equivFinOfCardEq (by simp [chartCard])).symm

/-- Microscopic flat coordinates `R • eaChart0Inv (U.symm (x j))` of particles in the chart. -/
def chartPts (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (N : ℕ) (x : Fin N → Sphere d) :
    Fin (chartCard d hd U N x) → Ed d :=
  fun p => R_scale d N • eaChart0Inv d hd (U.symm (x (chartEquiv d hd U N x p).1).1)

lemma mem_chartIdx_iff (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (N : ℕ)
    (x : Fin N → Sphere d) (j : Fin N) :
    j ∈ chartIdx d hd U N x ↔
      0 < (U.symm (x j).1).ofLp 0 ∧ ‖eaChart0Inv d hd (U.symm (x j).1)‖ < 1 / 4 := by
  classical
  simp [chartIdx]

lemma chartPts_norm_lt (d N : ℕ) (hd : 2 ≤ d) (hN : 1 ≤ N)
    (U : E d ≃ₗᵢ[ℝ] E d) (x : Fin N → Sphere d) (p : Fin (chartCard d hd U N x)) :
    ‖chartPts d hd U N x p‖ < R_scale d N / 4 := by
  have hmem := (mem_chartIdx_iff d hd U N x _).mp (chartEquiv d hd U N x p).2
  have hR : 0 < R_scale d N := R_scale_pos hN
  unfold chartPts
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  calc R_scale d N * ‖eaChart0Inv d hd (U.symm (x (chartEquiv d hd U N x p).1).1)‖
      < R_scale d N * (1 / 4) := mul_lt_mul_of_pos_left hmem.2 hR
    _ = R_scale d N / 4 := by ring

lemma chartPts_eaUnit (d N : ℕ) (hd : 2 ≤ d) (hN : 1 ≤ N)
    (U : E d ≃ₗᵢ[ℝ] E d) (x : Fin N → Sphere d) (p : Fin (chartCard d hd U N x)) :
    eaUnit d hd U ((R_scale d N)⁻¹ • chartPts d hd U N x p) =
      (x (chartEquiv d hd U N x p).1).1 := by
  have hR : 0 < R_scale d N := R_scale_pos hN
  have hmem := (mem_chartIdx_iff d hd U N x _).mp (chartEquiv d hd U N x p).2
  unfold eaUnit chartPts
  rw [inv_smul_smul₀ hR.ne']
  have hn1 : ‖U.symm (x (chartEquiv d hd U N x p).1).1‖ = 1 := by
    rw [U.symm.norm_map, norm_sphere_val]
  rw [eaChart0_eaChart0Inv_of_pos d hd hn1 hmem.1, U.apply_symm_apply]

lemma chartPts_eaMicro (d N : ℕ) (hd : 2 ≤ d) (hN : 1 ≤ N)
    (U : E d ≃ₗᵢ[ℝ] E d) (x : Fin N → Sphere d) (p : Fin (chartCard d hd U N x)) :
    eaMicro d hd U (R_scale d N) (chartPts d hd U N x p) =
      R_scale d N • (x (chartEquiv d hd U N x p).1).1 := by
  unfold eaMicro
  rw [chartPts_eaUnit d N hd hN U x p]

/-- Flat separation of pulled-back minimizer points (`c_sep d / 2`). -/
theorem chartPts_separation {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (U : E d ≃ₗᵢ[ℝ] E d) {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x) :
    ∀ p q : Fin (chartCard d hd U N x), p ≠ q →
      c_sep d / 2 ≤ ‖chartPts d hd U N x p - chartPts d hd U N x q‖ := by
  intro p q hpq
  have hR : 0 < R_scale d N := R_scale_pos (by omega)
  have hp_lt : ‖chartPts d hd U N x p‖ ≤ R_scale d N / 2 :=
    (chartPts_norm_lt d N hd (by omega) U x p).le.trans (by linarith)
  have hq_lt : ‖chartPts d hd U N x q‖ ≤ R_scale d N / 2 :=
    (chartPts_norm_lt d N hd (by omega) U x q).le.trans (by linarith)
  have hbi := (eaMicro_bilipschitz d hd U hR hp_lt hq_lt).2
  rw [chartPts_eaMicro d N hd (by omega) U x p, chartPts_eaMicro d N hd (by omega) U x q,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at hbi
  have hneq : (chartEquiv d hd U N x p).1 ≠ (chartEquiv d hd U N x q).1 := fun h =>
    hpq ((chartEquiv d hd U N x).injective (Subtype.ext h))
  have hsep := minimizer_separation hd hN hx hneq
  have hprod : c_sep d ≤ R_scale d N * ‖(x (chartEquiv d hd U N x p).1).1 -
      (x (chartEquiv d hd U N x q).1).1‖ := by
    calc c_sep d = R_scale d N * (c_sep d * hScale d N) := by
          unfold R_scale; field_simp [(hScale_pos (d := d) (N := N) (by omega)).ne']
      _ ≤ R_scale d N * ‖(x (chartEquiv d hd U N x p).1).1 -
            (x (chartEquiv d hd U N x q).1).1‖ := mul_le_mul_of_nonneg_left hsep hR.le
  linarith

/-- Sum over `chartPts p ∈ S` equals sum over sphere particles `x j ∈ eaUnit(R⁻¹ S)`. -/
lemma sum_chartPts_eq_sphere {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (U : E d ≃ₗᵢ[ℝ] E d) (x : Fin N → Sphere d)
    {S : Set (Ed d)} (hS : S ⊆ Metric.ball 0 (R_scale d N / 4))
    (g : E d → ℝ) :
    letI := Classical.decPred fun p : Fin (chartCard d hd U N x) => chartPts d hd U N x p ∈ S
    letI := Classical.decPred fun j : Fin N =>
      (x j).1 ∈ eaUnit d hd U '' ((fun u : Ed d => (R_scale d N)⁻¹ • u) '' S)
    ∑ p ∈ Finset.univ.filter (fun p => chartPts d hd U N x p ∈ S),
        g (eaUnit d hd U ((R_scale d N)⁻¹ • chartPts d hd U N x p)) =
      ∑ j ∈ Finset.univ.filter (fun j =>
          (x j).1 ∈ eaUnit d hd U '' ((fun u : Ed d => (R_scale d N)⁻¹ • u) '' S)),
        g (x j).1 := by
  classical
  let R := R_scale d N
  have hR : 0 < R := R_scale_pos hN
  refine Finset.sum_bij (fun p _ => (chartEquiv d hd U N x p).1) ?_ ?_ ?_ ?_
  · intro p hp
    have hpS : chartPts d hd U N x p ∈ S := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← chartPts_eaUnit d N hd hN U x p]
    exact ⟨R⁻¹ • chartPts d hd U N x p, ⟨chartPts d hd U N x p, hpS, rfl⟩, rfl⟩
  · intro p1 _ p2 _ heq
    exact (chartEquiv d hd U N x).injective (Subtype.ext heq)
  · intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨v, ⟨u, huS, rfl⟩, hxj⟩
    have hu_lt : ‖u‖ < R / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hS huS
    have hv_lt : ‖R⁻¹ • u‖ < 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      calc R⁻¹ * ‖u‖ < R⁻¹ * (R / 4) := mul_lt_mul_of_pos_left hu_lt (inv_pos.mpr hR)
        _ = 1 / 4 := by field_simp [hR.ne']
    have hv_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := by linarith
    have hUsymm : U.symm (x j).1 = eaChart0 d hd (R⁻¹ • u) := by
      rw [← hxj]; unfold eaUnit; exact U.symm_apply_apply _
    have hinv_eq : eaChart0Inv d hd (U.symm (x j).1) = R⁻¹ • u := by
      rw [hUsymm, eaChart0Inv_eaChart0 d hd hv_le]
    have h0_pos : 0 < (U.symm (x j).1).ofLp 0 := by
      rw [hUsymm, eaChart0_coord_zero]
      have hr : rSq d hd (R⁻¹ • u) ≤ 1 / 4 := by
        have := rSq_le_norm_sq d hd (R⁻¹ • u); nlinarith [norm_nonneg (R⁻¹ • u)]
      have hth : |(R⁻¹ • u).ofLp ⟨d - 1, by omega⟩| ≤ 1 / 2 :=
        (abs_last_le_norm d hd _).trans hv_le
      have hcos : 0 < Real.cos ((R⁻¹ • u).ofLp ⟨d - 1, by omega⟩) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hth).1, Real.pi_gt_three],
          by linarith [(abs_le.mp hth).2, Real.pi_gt_three]⟩
      exact mul_pos (Real.sqrt_pos.mpr (by linarith)) hcos
    have hj_idx : j ∈ chartIdx d hd U N x :=
      (mem_chartIdx_iff d hd U N x j).mpr ⟨h0_pos, by rwa [hinv_eq]⟩
    let p := (chartEquiv d hd U N x).symm ⟨j, hj_idx⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have heq : chartPts d hd U N x p = u := by
        unfold chartPts
        change R • eaChart0Inv d hd (U.symm (x (chartEquiv d hd U N x p).1).1) = u
        simp only [p, Equiv.apply_symm_apply, hinv_eq, smul_inv_smul₀ hR.ne']
      rwa [heq]
    · simp [p]
  · intro p _
    rw [chartPts_eaUnit d N hd hN U x p]

/-- Exact bridge between `eucSigned` on `S ⊆ ball 0 (R/4)` and the sphere signed measure. -/
theorem eucSigned_chartPts_eq_sphere {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (U : E d ≃ₗᵢ[ℝ] E d) (x : Fin N → Sphere d)
    {S : Set (Ed d)} (hSm : MeasurableSet S) (hS : S ⊆ Metric.ball 0 (R_scale d N / 4))
    {g : E d → ℝ}
    (hg : AEStronglyMeasurable (fun y : Sphere d => g y.1)
      ((σ d).restrict ((Subtype.val : Sphere d → E d) ⁻¹'
        (eaUnit d hd U '' ((fun u : Ed d => (R_scale d N)⁻¹ • u) '' S))))) :
    letI := Classical.decPred fun j : Fin N =>
      (x j).1 ∈ eaUnit d hd U '' ((fun u : Ed d => (R_scale d N)⁻¹ • u) '' S)
    eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) S
        (fun u => g (eaUnit d hd U ((R_scale d N)⁻¹ • u))) =
      (∑ j ∈ Finset.univ.filter (fun j =>
          (x j).1 ∈ eaUnit d hd U '' ((fun u : Ed d => (R_scale d N)⁻¹ • u) '' S)), g (x j).1) -
      (N : ℝ) * ∫ y in ((Subtype.val : Sphere d → E d) ⁻¹'
        (eaUnit d hd U '' ((fun u : Ed d => (R_scale d N)⁻¹ • u) '' S))), g y.1 ∂(σ d) := by
  classical
  have hS_half : S ⊆ Metric.ball 0 (R_scale d N / 2) :=
    hS.trans (Metric.ball_subset_ball (by linarith [R_scale_pos (d := d) hN]))
  unfold eucSigned
  rw [sum_chartPts_eq_sphere hd hN U x hS g,
    integral_eaMicro_eq_sigma d N hd hN U hSm hS_half hg]

/-! ### Section 3: Chain Rule Helper and Flat `CoarseCountHyp` -/

private lemma norm_iteratedFDeriv_comp_le_two
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E₂ → ℝ} {g : E₁ → E₂} {y : E₁}
    (hf : ContDiffAt ℝ 2 f (g y)) (hg : ContDiffAt ℝ 2 g y)
    {Bf Bg s : ℝ} (hBf : 0 ≤ Bf) (hBg : 1 ≤ Bg) (hs : 0 < s) (hs1 : s ≤ 1)
    (hf_bd : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f (g y)‖ ≤ Bf * s ^ (-(k : ℤ)))
    (hg_bd : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k g y‖ ≤ Bg) :
    ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (f ∘ g) y‖ ≤ (2 * Bg ^ 2 * Bf) * s ^ (-(k : ℤ)) := by
  intro k hk
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · simp only [norm_iteratedFDeriv_zero, Function.comp_apply, Nat.cast_zero, neg_zero, zpow_zero,
      mul_one]
    have h0 := hf_bd 0 (by omega)
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at h0
    calc ‖f (g y)‖ ≤ Bf := h0
      _ = 1 * Bf := (one_mul Bf).symm
      _ ≤ (2 * Bg ^ 2) * Bf := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg Bg]) hBf
      _ = 2 * Bg ^ 2 * Bf := by ring
  · rw [norm_iteratedFDeriv_one]
    have hfd : fderiv ℝ (f ∘ g) y = (fderiv ℝ f (g y)).comp (fderiv ℝ g y) :=
      ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp y
        (hg.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [hfd]
    have h1f : ‖fderiv ℝ f (g y)‖ ≤ Bf * s ^ (-(1 : ℤ)) := by
      simpa [norm_iteratedFDeriv_one] using hf_bd 1 (by omega)
    have h1g : ‖fderiv ℝ g y‖ ≤ Bg := by
      simpa [norm_iteratedFDeriv_one] using hg_bd 1 (by omega)
    calc ‖(fderiv ℝ f (g y)).comp (fderiv ℝ g y)‖
        ≤ ‖fderiv ℝ f (g y)‖ * ‖fderiv ℝ g y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (Bf * s ^ (-(1 : ℤ))) * Bg :=
          mul_le_mul h1f h1g (norm_nonneg _) (mul_nonneg hBf (zpow_nonneg hs.le _))
      _ = (Bg * Bf) * s ^ (-(1 : ℤ)) := by ring
      _ ≤ (2 * Bg ^ 2 * Bf) * s ^ (-(1 : ℤ)) :=
          mul_le_mul_of_nonneg_right
            (by
              have hBg2 : Bg ≤ 2 * Bg ^ 2 := by nlinarith [sq_nonneg Bg]
              exact mul_le_mul_of_nonneg_right hBg2 hBf)
            (zpow_nonneg hs.le _)
  · have hfd_eq : fderiv ℝ (f ∘ g) =ᶠ[𝓝 y] fun z => (fderiv ℝ f (g z)).comp (fderiv ℝ g z) := by
      have hf_ev := hf.eventually (by simp)
      have hg_ev := hg.eventually (by simp)
      filter_upwards [hg.continuousAt.preimage_mem_nhds hf_ev, hg_ev] with z hfz hgz
      have hfz' : ContDiffAt ℝ 2 f (g z) := hfz
      exact ((hfz'.differentiableAt (by norm_num)).hasFDerivAt.comp z
        (hgz.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have hdf_at : DifferentiableAt ℝ (fun z => fderiv ℝ f (g z)) y :=
      ((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero).comp y
        (hg.differentiableAt (by norm_num))
    have hdg_at : DifferentiableAt ℝ (fderiv ℝ g) y :=
      (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hbil := hdf_at.hasFDerivAt.clm_comp hdg_at.hasFDerivAt
    have hfd2 : fderiv ℝ (fderiv ℝ (f ∘ g)) y =
        (fderiv ℝ f (g y)).compL ℝ E₁ E₂ ℝ ∘L fderiv ℝ (fderiv ℝ g) y +
        ((ContinuousLinearMap.compL ℝ E₁ E₂ ℝ).flip (fderiv ℝ g y)) ∘L
          fderiv ℝ (fun z => fderiv ℝ f (g z)) y :=
      (hbil.congr_of_eventuallyEq hfd_eq).fderiv
    rw [← norm_fderiv_fderiv_eq, hfd2]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
    have hchain_f : fderiv ℝ (fun z => fderiv ℝ f (g z)) y =
        (fderiv ℝ (fderiv ℝ f) (g y)).comp (fderiv ℝ g y) :=
      (((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp y
        (hg.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have h1f : ‖fderiv ℝ f (g y)‖ ≤ Bf * s ^ (-(1 : ℤ)) := by
      simpa [norm_iteratedFDeriv_one] using hf_bd 1 (by omega)
    have h2f : ‖fderiv ℝ (fderiv ℝ f) (g y)‖ ≤ Bf * s ^ (-(2 : ℤ)) := by
      simpa [norm_fderiv_fderiv_eq] using hf_bd 2 (by omega)
    have h1g : ‖fderiv ℝ g y‖ ≤ Bg := by
      simpa [norm_iteratedFDeriv_one] using hg_bd 1 (by omega)
    have h2g : ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ Bg := by
      simpa [norm_fderiv_fderiv_eq] using hg_bd 2 (by omega)
    have hs_mono : s ^ (-(1 : ℤ)) ≤ s ^ (-(2 : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_one, zpow_two]
      exact inv_anti₀ (mul_pos hs hs) (by nlinarith)
    have ht1 : ‖(fderiv ℝ f (g y)).comp (fderiv ℝ (fderiv ℝ g) y v)‖ ≤
        Bg ^ 2 * Bf * s ^ (-(2 : ℤ)) * ‖v‖ := by
      calc ‖(fderiv ℝ f (g y)).comp (fderiv ℝ (fderiv ℝ g) y v)‖
          ≤ ‖fderiv ℝ f (g y)‖ * ‖fderiv ℝ (fderiv ℝ g) y v‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ f (g y)‖ * (‖fderiv ℝ (fderiv ℝ g) y‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ (fderiv ℝ g) y).le_opNorm v) (norm_nonneg _)
        _ ≤ (Bf * s ^ (-(2 : ℤ))) * (Bg * ‖v‖) :=
            mul_le_mul (h1f.trans (mul_le_mul_of_nonneg_left hs_mono hBf))
              (mul_le_mul_of_nonneg_right h2g (norm_nonneg _)) (by positivity) (by positivity)
        _ = (Bg * Bf) * s ^ (-(2 : ℤ)) * ‖v‖ := by ring
        _ ≤ Bg ^ 2 * Bf * s ^ (-(2 : ℤ)) * ‖v‖ := by
            have h1 : Bg * Bf ≤ Bg ^ 2 * Bf :=
              mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg Bg]) hBf
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (zpow_nonneg hs.le _)) (norm_nonneg _)
    have ht2 : ‖(fderiv ℝ (fun z => fderiv ℝ f (g z)) y v).comp (fderiv ℝ g y)‖ ≤
        Bg ^ 2 * Bf * s ^ (-(2 : ℤ)) * ‖v‖ := by
      rw [hchain_f]
      calc ‖((fderiv ℝ (fderiv ℝ f) (g y)).comp (fderiv ℝ g y) v).comp (fderiv ℝ g y)‖
          ≤ ‖(fderiv ℝ (fderiv ℝ f) (g y)) (fderiv ℝ g y v)‖ * ‖fderiv ℝ g y‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ f) (g y)‖ * (‖fderiv ℝ g y‖ * ‖v‖)) * ‖fderiv ℝ g y‖ :=
            mul_le_mul_of_nonneg_right
              (((fderiv ℝ (fderiv ℝ f) (g y)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left ((fderiv ℝ g y).le_opNorm v) (norm_nonneg _)))
              (norm_nonneg _)
        _ ≤ ((Bf * s ^ (-(2 : ℤ))) * (Bg * ‖v‖)) * Bg :=
            mul_le_mul
              (mul_le_mul h2f (mul_le_mul_of_nonneg_right h1g (norm_nonneg _)) (by positivity) (by positivity))
              h1g (norm_nonneg _) (by positivity)
        _ = Bg ^ 2 * Bf * s ^ (-(2 : ℤ)) * ‖v‖ := by ring
    change ‖(fderiv ℝ f (g y)).comp (fderiv ℝ (fderiv ℝ g) y v) +
        (fderiv ℝ (fun z => fderiv ℝ f (g z)) y v).comp (fderiv ℝ g y)‖ ≤
        2 * Bg ^ 2 * Bf * s ^ (-(2 : ℤ)) * ‖v‖
    exact (norm_add_le _ _).trans (by linarith)

/-- Pulled-back minimizer points satisfy `CoarseCountHyp` on `ball 0 (R / 16)` for scales `1 ≤ t ≤ R / 64`. -/
theorem chartPts_coarseCountHyp (d : ℕ) (hd : 2 ≤ d) :
    ∃ C12_flat > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ (U : E d ≃ₗᵢ[ℝ] E d),
      ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
        CoarseCountHyp d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
          (R_scale d N / 16) (R_scale d N / 64) C12_flat := by
  obtain ⟨C12, hC12_pos, hC12⟩ := coarse_smooth_count_bound hd
  obtain ⟨Cinv0, hCinv0_pos, hCinv0⟩ := eaChart0Inv_iteratedFDeriv_bound d hd 0
  obtain ⟨Cinv1, hCinv1_pos, hCinv1⟩ := eaChart0Inv_iteratedFDeriv_bound d hd 1
  obtain ⟨Cinv2, hCinv2_pos, hCinv2⟩ := eaChart0Inv_iteratedFDeriv_bound d hd 2
  obtain ⟨θ, hθ_s, hθ_01, hθ_0, hθ_1⟩ := exists_smooth_step
  -- Smooth ambient cutoff `χ(x) = 1 - θ((‖x - e0‖^2 - (1/8)^2) / ((1/4)^2 - (1/8)^2))`
  let χ : E d → ℝ := fun y =>
    1 - θ ((inner ℝ (y - (e0 d).1) (y - (e0 d).1) - (1 / 8 : ℝ) ^ 2) / ((1 / 4 : ℝ) ^ 2 - (1 / 8 : ℝ) ^ 2))
  have hχ_s : ContDiff ℝ (⊤ : ℕ∞) χ :=
    contDiff_const.sub (hθ_s.comp (((contDiff_id.sub contDiff_const).inner ℝ
      (contDiff_id.sub contDiff_const)).sub contDiff_const |>.div_const _))
  have hχ_one : ∀ y : E d, ‖y - (e0 d).1‖ ≤ 1 / 8 → χ y = 1 := fun y hy => by
    have hsq : inner ℝ (y - (e0 d).1) (y - (e0 d).1) ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg (y - (e0 d).1)]
    have harg : (inner ℝ (y - (e0 d).1) (y - (e0 d).1) - (1 / 8 : ℝ) ^ 2) /
        ((1 / 4 : ℝ) ^ 2 - (1 / 8 : ℝ) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
    dsimp only [χ]; rw [hθ_0 _ harg, sub_zero]
  have hχ_zero : ∀ y : E d, 1 / 4 ≤ ‖y - (e0 d).1‖ → χ y = 0 := fun y hy => by
    have hsq : (1 / 4 : ℝ) ^ 2 ≤ inner ℝ (y - (e0 d).1) (y - (e0 d).1) := by
      rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg (y - (e0 d).1)]
    have harg : 1 ≤ (inner ℝ (y - (e0 d).1) (y - (e0 d).1) - (1 / 8 : ℝ) ^ 2) /
        ((1 / 4 : ℝ) ^ 2 - (1 / 8 : ℝ) ^ 2) := by
      rw [one_le_div (by norm_num)]; linarith
    dsimp only [χ]; rw [hθ_1 _ harg, sub_self]
  have hexMχ : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E d, ‖iteratedFDeriv ℝ k χ y‖ ≤ M := by
    intro k
    have hcont : Continuous (iteratedFDeriv ℝ k χ) := hχ_s.continuous_iteratedFDeriv (by simp)
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (e0 d).1 (1 / 2)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : y ∈ Metric.closedBall (e0 d).1 (1 / 2)
    · exact (hM0 y hy).trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      have hev : χ =ᶠ[𝓝 y] 0 := by
        have hopen : IsOpen {z : E d | (1 / 4 : ℝ) < ‖z - (e0 d).1‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        filter_upwards [hopen.mem_nhds (show (1 / 4 : ℝ) < ‖y - (e0 d).1‖ by linarith)] with z hz
        exact hχ_zero z (le_of_lt hz)
      rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev k, norm_zero]
      exact le_max_right _ _
  choose Mχ hMχ0 hMχ using hexMχ
  let Cχ : ℝ := max 1 (max (Mχ 0) (max (Mχ 1) (Mχ 2)))
  let Cinv : ℝ := max 1 (max Cinv0 (max Cinv1 Cinv2))
  let C12_flat : ℝ := C12 * (4 * Cχ * (2 * Cinv ^ 2 * 16)) * (5 : ℝ) ^ (d - 1)
  refine ⟨C12_flat, by positivity, fun {N} hN U {x} hx z0 t B ht1 htR hdom hB φ hφ_s hφ_supp hφ_bd => ?_⟩
  let R := R_scale d N
  have hR : 0 < R := R_scale_pos (by omega)
  have ht_pos : 0 < t := by linarith
  let r : ℝ := 4 * t / R
  have hr_pos : 0 < r := div_pos (by linarith) hR
  have hr_le : r ≤ 1 / 4 := by
    dsimp [r]; rw [div_le_iff₀ hR]; linarith
  let z0_u : Ed d := R⁻¹ • z0
  have hz0_norm : ‖z0_u‖ ≤ 1 / 16 := by
    dsimp [z0_u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc R⁻¹ * ‖z0‖ ≤ R⁻¹ * (R / 16) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hR.le)
      _ = 1 / 16 := by field_simp [hR.ne']
  let z0_sph : Sphere d := eaUnitSphere d hd U z0_u
  have hz0_sph_val : z0_sph.1 = eaUnit d hd U z0_u :=
    eaUnitSphere_val_of_le d hd U (by linarith)
  -- Define smooth sphere pushforward `ψ(y) = χ(U.symm y) * φ(R • eaChart0Inv(U.symm y))`
  let ψ : E d → ℝ := fun y => χ (U.symm y) * φ (R • eaChart0Inv d hd (U.symm y))
  have hopen_pos : IsOpen {y : E d | 0 < (U.symm y).ofLp 0} :=
    isOpen_lt continuous_const ((ambProj d 0).continuous.comp U.symm.continuous)
  have hball_pos : ∀ y : E d, ‖U.symm y - (e0 d).1‖ ≤ 1 / 2 → 0 < (U.symm y).ofLp 0 := fun y hy => by
    have h0 := PiLp.norm_apply_le (U.symm y - (e0 d).1) 0
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h0
    have he0 : ((e0 d).1).ofLp 0 = 1 := by simp [e0, EuclideanSpace.single]
    rw [he0, abs_le] at h0; linarith
  have hψ_cd : ContDiff ℝ 2 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖U.symm y - (e0 d).1‖ < 3 / 8
    · have hmem : U.symm y ∈ {w : Amb d | 0 < w.ofLp 0} := hball_pos y (by linarith)
      have hinv_at : ContDiffAt ℝ 2 (fun w => R • eaChart0Inv d hd (U.symm w)) y := by
        have h1 := ((eaChart0Inv_contDiffOn d hd).of_le
          (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
          ((isOpen_lt continuous_const (ambProj d 0).continuous).mem_nhds hmem)
        exact (h1.comp y U.symm.toContinuousLinearEquiv.contDiff.contDiffAt).const_smul R
      have hχ_at : ContDiffAt ℝ 2 (fun w => χ (U.symm w)) y :=
        (hχ_s.of_le (by simp)).contDiffAt.comp y U.symm.toContinuousLinearEquiv.contDiff.contDiffAt
      exact hχ_at.mul (hφ_s.contDiffAt.comp y hinv_at)
    · push Not at hy
      have hev : ψ =ᶠ[𝓝 y] 0 := by
        have hopen : IsOpen {w : E d | (1 / 4 : ℝ) < ‖U.symm w - (e0 d).1‖} :=
          isOpen_lt continuous_const (U.symm.continuous.sub continuous_const).norm
        filter_upwards [hopen.mem_nhds (show (1 / 4 : ℝ) < ‖U.symm y - (e0 d).1‖ by linarith)] with w hw
        simp [ψ, hχ_zero (U.symm w) (le_of_lt hw)]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Support of `ψ` on `S^d` lies in `‖ζ - z0_sph‖ ≤ r`
  have hψ_supp : ∀ ζ : Sphere d, r < ‖ζ.1 - z0_sph.1‖ → ψ ζ.1 = 0 := by
    intro ζ hζ
    by_cases hclose : ‖U.symm ζ.1 - (e0 d).1‖ ≤ 1 / 4
    · have hinv := eaChart0_eaChart0Inv d hd (by rw [U.symm.norm_map, norm_sphere_val]) hclose
      let v : Ed d := eaChart0Inv d hd (U.symm ζ.1)
      have hbi := (eaChart0_bilipschitz d hd v (by simpa [Metric.mem_closedBall, dist_zero_right] using hinv.2)
        z0_u (by simpa [Metric.mem_closedBall, dist_zero_right] using hz0_norm.trans (by norm_num))).2
      have hdist_eq : ‖ζ.1 - z0_sph.1‖ = ‖eaChart0 d hd v - eaChart0 d hd z0_u‖ := by
        rw [hz0_sph_val]; unfold eaUnit
        rw [← U.symm.norm_map, map_sub, U.symm_apply_apply, hinv.1]
      have hv_gt : 2 * t < ‖R • v - z0‖ := by
        have h1 : 2 * t / R < ‖v - z0_u‖ := by
          have hr_lt : r < 2 * ‖v - z0_u‖ := by linarith [hdist_eq, hbi]
          have hr_eq : r = 2 * (2 * t / R) := by dsimp [r]; ring
          linarith
        have h2 : ‖R • v - z0‖ = R * ‖v - z0_u‖ := by
          have hsub_eq : R • (v - z0_u) = R • v - z0 := by
            dsimp [z0_u]; rw [smul_sub, smul_inv_smul₀ hR.ne']
          rw [← hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
        rw [h2]
        have h3 := (div_lt_iff₀ hR).mp h1
        linarith
      simp [ψ, v, hφ_supp _ hv_gt]
    · push Not at hclose
      simp [ψ, hχ_zero (U.symm ζ.1) hclose.le]
  -- Derivative bounds on `ψ` at scale `r`
  have hψ_bd : ∀ k ≤ 2, ∀ y : E d,
      ‖iteratedFDeriv ℝ k ψ y‖ ≤ (4 * Cχ * (2 * Cinv ^ 2 * 16) * B) * r ^ (-(k : ℤ)) := by
    intro k hk y
    by_cases hy : ‖U.symm y - (e0 d).1‖ ≤ 1 / 4
    · -- On `closedBall (e0 d) (1/4)`, apply Leibniz + chain rule!
      have hχ_bd_u : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun w => χ (U.symm w)) y‖ ≤ Cχ * r ^ (-(j : ℤ)) := by
        intro j hj
        change ‖iteratedFDeriv ℝ j (χ ∘ U.symm) y‖ ≤ _
        rw [U.symm.norm_iteratedFDeriv_comp_right χ y]
        have hMle : ‖iteratedFDeriv ℝ j χ (U.symm y)‖ ≤ Cχ := by
          have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases this with rfl | rfl | rfl
          · exact (hMχ 0 _).trans ((le_max_left _ _).trans (le_max_right _ _))
          · exact (hMχ 1 _).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
          · exact (hMχ 2 _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        have h1_le : (1 : ℝ) ≤ r ^ (-(j : ℤ)) := by
          rw [zpow_neg, zpow_natCast, one_le_inv₀ (pow_pos hr_pos j)]
          exact pow_le_one₀ hr_pos.le (by linarith)
        nlinarith [show 0 ≤ Cχ by positivity]
      let f_sc : Ed d → ℝ := fun v => φ (R • v)
      have hf_sc_at : ContDiffAt ℝ 2 f_sc (eaChart0Inv d hd (U.symm y)) :=
        hφ_s.contDiffAt.comp _ (contDiff_id.const_smul R).contDiffAt
      have hf_sc_bd : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j f_sc (eaChart0Inv d hd (U.symm y))‖ ≤
          (16 * B) * r ^ (-(j : ℤ)) := by
        intro j hj
        let LR : Ed d →L[ℝ] Ed d := R • ContinuousLinearMap.id ℝ (Ed d)
        have hLR_norm : ‖LR‖ ≤ R :=
          ContinuousLinearMap.opNorm_le_bound _ hR.le fun v => by simp [LR, norm_smul, abs_of_pos hR]
        change ‖iteratedFDeriv ℝ j (φ ∘ LR) _‖ ≤ _
        rw [LR.iteratedFDeriv_comp_right hφ_s _ (by change ((j : ℕ) : WithTop ℕ∞) ≤ ((2 : ℕ) : WithTop ℕ∞); exact_mod_cast hj)]
        have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ j φ (R • eaChart0Inv d hd (U.symm y))) (fun _ : Fin j => LR)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
        have hpow : t ^ (-(j : ℤ)) * R ^ j = (4 : ℝ) ^ j * r ^ (-(j : ℤ)) := by
          dsimp [r]
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow, mul_pow, inv_div]
          field_simp [ht_pos.ne', hR.ne']
        have h4j : (4 : ℝ) ^ j ≤ 16 := by
          have : (4 : ℝ) ^ j ≤ 4 ^ 2 := pow_le_pow_right₀ (by norm_num) hj
          linarith
        calc ‖(iteratedFDeriv ℝ j φ (LR (eaChart0Inv d hd (U.symm y)))).compContinuousLinearMap (fun _ => LR)‖
            ≤ ‖iteratedFDeriv ℝ j φ (R • eaChart0Inv d hd (U.symm y))‖ * ‖LR‖ ^ j := h1
          _ ≤ (B * t ^ (-(j : ℤ))) * R ^ j :=
              mul_le_mul (hφ_bd j hj _) (pow_le_pow_left₀ (norm_nonneg _) hLR_norm j)
                (pow_nonneg (norm_nonneg _) _) (mul_nonneg hB (zpow_nonneg ht_pos.le _))
          _ = B * (t ^ (-(j : ℤ)) * R ^ j) := by ring
          _ = B * ((4 : ℝ) ^ j * r ^ (-(j : ℤ))) := by rw [hpow]
          _ ≤ (16 * B) * r ^ (-(j : ℤ)) := by
              have hnn : 0 ≤ B * r ^ (-(j : ℤ)) := mul_nonneg hB (zpow_nonneg hr_pos.le _)
              nlinarith
      have hinv_at : ContDiffAt ℝ 2 (fun w => eaChart0Inv d hd (U.symm w)) y :=
        ((eaChart0Inv_contDiffOn d hd).of_le (by simp)).contDiffAt
          ((isOpen_lt continuous_const (ambProj d 0).continuous).mem_nhds (hball_pos y (by linarith)))
          |>.comp y U.symm.toContinuousLinearEquiv.contDiff.contDiffAt
      have hinv_bd : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun w => eaChart0Inv d hd (U.symm w)) y‖ ≤ Cinv := by
        intro j hj
        change ‖iteratedFDeriv ℝ j (eaChart0Inv d hd ∘ U.symm) y‖ ≤ Cinv
        rw [U.symm.norm_iteratedFDeriv_comp_right (eaChart0Inv d hd) y]
        have hy_cb : U.symm y ∈ Metric.closedBall (EuclideanSpace.single 0 1) (1 / 4) := by
          simpa [e0, Metric.mem_closedBall, dist_eq_norm] using hy
        have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact (hCinv0 _ hy_cb).trans ((le_max_left _ _).trans (le_max_right _ _))
        · exact (hCinv1 _ hy_cb).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        · exact (hCinv2 _ hy_cb).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      have hcomp_bd := norm_iteratedFDeriv_comp_le_two (f := f_sc)
        (g := fun w => eaChart0Inv d hd (U.symm w)) hf_sc_at hinv_at (by positivity)
        (le_max_left _ _) hr_pos (by linarith) hf_sc_bd hinv_bd
      let sy : Set (E d) := {w : E d | ‖U.symm w - (e0 d).1‖ < 3 / 8}
      have hsy_open : IsOpen sy := isOpen_lt (U.symm.continuous.sub continuous_const).norm continuous_const
      have hy_sy : y ∈ sy := by show ‖U.symm y - (e0 d).1‖ < 3 / 8; linarith
      have hχ_on : ContDiffOn ℝ 2 (fun w => χ (U.symm w)) sy :=
        ((hχ_s.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
          U.symm.toContinuousLinearEquiv.contDiff).contDiffOn
      have hcomp_on : ContDiffOn ℝ 2 (f_sc ∘ fun w => eaChart0Inv d hd (U.symm w)) sy := by
        have hinv_on : ContDiffOn ℝ 2 (fun w => eaChart0Inv d hd (U.symm w)) sy :=
          ((eaChart0Inv_contDiffOn d hd).of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
            U.symm.toContinuousLinearEquiv.contDiff.contDiffOn
            fun w hw => hball_pos w (by show ‖U.symm w - (e0 d).1‖ ≤ 1 / 2; have : ‖U.symm w - (e0 d).1‖ < 3 / 8 := hw; linarith)
        exact (hφ_s.comp (contDiff_id.const_smul R)).comp_contDiffOn hinv_on
      have hmul_le : ‖iteratedFDeriv ℝ k ψ y‖ ≤ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w => χ (U.symm w)) y‖ *
            ‖iteratedFDeriv ℝ (k - i) (f_sc ∘ fun w => eaChart0Inv d hd (U.symm w)) y‖ := by
        have h1 := norm_iteratedFDerivWithin_mul_le hχ_on hcomp_on hsy_open.uniqueDiffOn hy_sy
          (n := k) (by change ((k : ℕ) : WithTop ℕ∞) ≤ ((2 : ℕ) : WithTop ℕ∞); exact_mod_cast hk)
        rw [iteratedFDerivWithin_of_isOpen k hsy_open hy_sy] at h1
        refine h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
        rw [iteratedFDerivWithin_of_isOpen i hsy_open hy_sy,
          iteratedFDerivWithin_of_isOpen (k - i) hsy_open hy_sy]
      refine hmul_le.trans ?_
      have hterm : ∀ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w => χ (U.symm w)) y‖ *
            ‖iteratedFDeriv ℝ (k - i) (f_sc ∘ fun w => eaChart0Inv d hd (U.symm w)) y‖ ≤
          (k.choose i : ℝ) * (Cχ * (2 * Cinv ^ 2 * (16 * B)) * r ^ (-(k : ℤ))) := by
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : r ^ (-(i : ℤ)) * r ^ (-((k - i : ℕ) : ℤ)) = r ^ (-(k : ℤ)) := by
          rw [← zpow_add₀ hr_pos.ne']; congr 1; omega
        have hm : ‖iteratedFDeriv ℝ i (fun w => χ (U.symm w)) y‖ *
            ‖iteratedFDeriv ℝ (k - i) (f_sc ∘ fun w => eaChart0Inv d hd (U.symm w)) y‖ ≤
            Cχ * (2 * Cinv ^ 2 * (16 * B)) * r ^ (-(k : ℤ)) := by
          calc _ ≤ (Cχ * r ^ (-(i : ℤ))) * ((2 * Cinv ^ 2 * (16 * B)) * r ^ (-((k - i : ℕ) : ℤ))) :=
                mul_le_mul (hχ_bd_u i (by omega)) (hcomp_bd (k - i) (by omega))
                  (norm_nonneg _) (by positivity)
            _ = Cχ * (2 * Cinv ^ 2 * (16 * B)) * (r ^ (-(i : ℤ)) * r ^ (-((k - i : ℕ) : ℤ))) := by ring
            _ = _ := by rw [hpow]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hbin : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = (2 ^ k : ℝ) := by
        exact_mod_cast Nat.sum_range_choose k
      rw [hbin]
      have h2k : (2 ^ k : ℝ) ≤ 4 := by
        have : (2 ^ k : ℝ) ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hk
        linarith
      have hnn : 0 ≤ Cχ * (2 * Cinv ^ 2 * (16 * B)) * r ^ (-(k : ℤ)) := by positivity
      calc (2 ^ k : ℝ) * (Cχ * (2 * Cinv ^ 2 * (16 * B)) * r ^ (-(k : ℤ)))
          ≤ 4 * (Cχ * (2 * Cinv ^ 2 * (16 * B)) * r ^ (-(k : ℤ))) :=
            mul_le_mul_of_nonneg_right h2k hnn
        _ = (4 * Cχ * (2 * Cinv ^ 2 * 16) * B) * r ^ (-(k : ℤ)) := by ring
    · push Not at hy
      have hev : ψ =ᶠ[𝓝 y] 0 := by
        have hopen : IsOpen {w : E d | (1 / 4 : ℝ) < ‖U.symm w - (e0 d).1‖} :=
          isOpen_lt continuous_const (U.symm.continuous.sub continuous_const).norm
        filter_upwards [hopen.mem_nhds hy] with w hw
        simp [ψ, hχ_zero (U.symm w) (le_of_lt hw)]
      rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev k, norm_zero]
      positivity
  -- Identity `eucSigned ... Set.univ φ = ∑ j, ψ (x j) - N ∫ ψ dσ`
  let S : Set (Ed d) := Metric.closedBall 0 (R / 16)
  have hS_m : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hS_sub : S ⊆ Metric.ball 0 (R / 4) :=
    Metric.closedBall_subset_ball (by linarith)
  have hφ_outside_S : ∀ u : Ed d, u ∉ S → φ u = 0 := fun u hu => by
    have hgt : R / 16 < ‖u‖ := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
    apply hφ_supp u
    have htri : ‖u‖ ≤ ‖u - z0‖ + ‖z0‖ := by simpa using norm_add_le (u - z0) z0
    linarith
  have hψ_on_S : ∀ u ∈ S, ψ (eaUnit d hd U (R⁻¹ • u)) = φ u := fun u hu => by
    have hu_le : ‖u‖ ≤ R / 16 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
    have hv_le16 : ‖R⁻¹ • u‖ ≤ 1 / 16 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 16) := mul_le_mul_of_nonneg_left hu_le (inv_nonneg.mpr hR.le)
        _ = 1 / 16 := by field_simp [hR.ne']
    have hv_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := by linarith
    have hbi := (eaChart0_bilipschitz d hd (R⁻¹ • u)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hv_le)
      (0 : Ed d) (Metric.mem_closedBall_self (by norm_num))).2
    rw [sub_zero, eaChart0_zero] at hbi
    have hclose8 : ‖eaChart0 d hd (R⁻¹ • u) - (e0 d).1‖ ≤ 1 / 8 := by
      change ‖eaChart0 d hd (R⁻¹ • u) - EuclideanSpace.single 0 1‖ ≤ 1 / 8; linarith
    simp [ψ, eaUnit, U.symm_apply_apply, hχ_one _ hclose8, eaChart0Inv_eaChart0 d hd hv_le,
      smul_inv_smul₀ hR.ne']
  let A_sph : Set (Sphere d) :=
    (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' S))
  have hψ_outside_A : ∀ y : Sphere d, y ∉ A_sph → ψ y.1 = 0 := by
    intro y hy
    by_cases hclose : ‖U.symm y.1 - (e0 d).1‖ ≤ 1 / 4
    · have hinv := eaChart0_eaChart0Inv d hd (by rw [U.symm.norm_map, norm_sphere_val]) hclose
      let v : Ed d := eaChart0Inv d hd (U.symm y.1)
      have hv_not : R • v ∉ S := by
        intro hmem
        apply hy
        refine ⟨v, ⟨R • v, hmem, inv_smul_smul₀ hR.ne' v⟩, ?_⟩
        unfold eaUnit; rw [hinv.1, U.apply_symm_apply]
      simp [ψ, v, hφ_outside_S (R • v) hv_not]
    · push Not at hclose
      simp [ψ, hχ_zero (U.symm y.1) hclose.le]
  have heuc_S : eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) Set.univ φ =
      eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) S
        (fun u => ψ (eaUnit d hd U (R⁻¹ • u))) := by
    unfold eucSigned
    congr 1
    · symm
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : chartPts d hd U N x p ∈ S
      · simp [hp, hψ_on_S _ hp]
      · simp [hp, hφ_outside_S _ hp]
    · congr 1
      rw [Measure.restrict_univ, ← integral_indicator hS_m]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ S
      · rw [Set.indicator_of_mem hu, hψ_on_S u hu]
      · rw [Set.indicator_of_notMem hu, hφ_outside_S u hu]
  have heuc_sph : eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) Set.univ φ =
      (∑ j : Fin N, ψ (x j).1) - (N : ℝ) * ∫ y : Sphere d, ψ y.1 ∂(σ d) := by
    classical
    rw [heuc_S, eucSigned_chartPts_eq_sphere hd (by omega) U x hS_m hS_sub
      (hψ_cd.continuous.comp continuous_subtype_val).aestronglyMeasurable]
    have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin N =>
        (x j).1 ∈ eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' S)), ψ (x j).1 =
        ∑ j : Fin N, ψ (x j).1 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      have hnot : x j ∉ A_sph := fun hm => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      exact hψ_outside_A (x j) hnot
    have hA_meas : MeasurableSet A_sph := by
      let S' : Set (Ed d) := (fun u : Ed d => R⁻¹ • u) '' S
      have hS'_eq : S' = (fun v : Ed d => R • v) ⁻¹' S := by
        ext v; simp only [S', mem_image, mem_preimage]
        exact ⟨fun ⟨u, hu, heq⟩ => by rw [← heq, smul_inv_smul₀ hR.ne']; exact hu,
               fun hv => ⟨R • v, hv, inv_smul_smul₀ hR.ne' v⟩⟩
      have hS'_m : MeasurableSet S' := by
        rw [hS'_eq]; exact hS_m.preimage (continuous_const_smul R).measurable
      have hS'_sub : S' ⊆ Metric.ball 0 (1 / 2) := by
        rintro _ ⟨u, hu, rfl⟩
        have hu' : ‖u‖ ≤ R / 16 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 16) := mul_le_mul_of_nonneg_left hu' (inv_nonneg.mpr hR.le)
          _ < 1 / 2 := by
              have h16 : R⁻¹ * (R / 16) = 1 / 16 := by field_simp [hR.ne']
              linarith
      have hA0_m : MeasurableSet ((Subtype.val : Sphere d → E d) ⁻¹' (eaChart0 d hd '' S')) :=
        eaChart0_sphere_preimage_measurableSet d hd hS'_m hS'_sub
      have hA_eq : A_sph = (restrictSphere U).symm ⁻¹'
          ((Subtype.val : Sphere d → E d) ⁻¹' (eaChart0 d hd '' S')) := by
        ext y
        change y.1 ∈ eaUnit d hd U '' S' ↔ U.symm y.1 ∈ eaChart0 d hd '' S'
        simp only [eaUnit, mem_image]
        constructor
        · rintro ⟨v, hv, heq⟩; exact ⟨v, hv, by rw [← heq, U.symm_apply_apply]⟩
        · rintro ⟨v, hv, heq⟩; exact ⟨v, hv, by rw [heq, U.apply_symm_apply]⟩
      rw [hA_eq]
      exact hA0_m.preimage (restrictSphere U).symm.continuous.measurable
    have hint_eq : ∫ y in A_sph, ψ y.1 ∂(σ d) = ∫ y : Sphere d, ψ y.1 ∂(σ d) := by
      rw [← integral_indicator hA_meas]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ A_sph
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]; exact (hψ_outside_A y hy).symm
    rw [hsum_eq, hint_eq]
  rw [heuc_sph]
  have h0 : ∀ y : E d, |ψ y| ≤ 4 * Cχ * (2 * Cinv ^ 2 * 16) * B := fun y => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hψ_bd 0 (by omega) y
  have h1 : ∀ y : E d, ‖fderiv ℝ ψ y‖ ≤ (4 * Cχ * (2 * Cinv ^ 2 * 16) * B) * r⁻¹ := fun y => by
    simpa [norm_iteratedFDeriv_one, zpow_neg_one] using hψ_bd 1 (by omega) y
  have h2 : ∀ y : E d, ‖iteratedFDeriv ℝ 2 ψ y‖ ≤ (4 * Cχ * (2 * Cinv ^ 2 * 16) * B) * r ^ (-2 : ℝ) := fun y => by
    have h := hψ_bd 2 (by omega) y
    rwa [show (-(2 : ℕ) : ℤ) = (-2 : ℤ) by rfl, ← Real.rpow_intCast, Int.cast_neg, Int.cast_ofNat] at h
  have hbound := hC12 hN hx z0_sph hr_pos hr_le (by positivity) hψ_cd hψ_supp h0 h1 h2
  have hrat : r / hScale d N = 4 * t := by
    dsimp [r, R, R_scale]; field_simp [(hScale_pos (d := d) (N := N) (by omega)).ne']
  rw [hrat] at hbound
  have h14t : (1 + 4 * t) ^ (d - 1) ≤ (5 : ℝ) ^ (d - 1) * t ^ (d - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
  calc |(∑ j : Fin N, ψ (x j).1) - (N : ℝ) * ∫ y : Sphere d, ψ y.1 ∂(σ d)|
      ≤ C12 * (4 * Cχ * (2 * Cinv ^ 2 * 16) * B) * (1 + 4 * t) ^ (d - 1) := hbound
    _ ≤ C12 * (4 * Cχ * (2 * Cinv ^ 2 * 16) * B) * ((5 : ℝ) ^ (d - 1) * t ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left h14t (by positivity)
    _ = C12_flat * B * t ^ (d - 1) := by dsimp [C12_flat]; ring

/-! ### Section 4: Local Tangent Frame `tanFrame`, Distortion `chartDist`, Determinant = 1, Trace = 0 -/

/-- Projection `Amb d →L[ℝ] Ed d` dropping coordinate `0` (left inverse of `stdEmbed d`). -/
def stdProj (d : ℕ) : Amb d →L[ℝ] Ed d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin d => x.ofLp i.succ)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }

lemma stdProj_apply (d : ℕ) (x : Amb d) (i : Fin d) : (stdProj d x).ofLp i = x.ofLp i.succ := rfl

lemma norm_stdProj_le_one (d : ℕ) : ‖stdProj d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖stdProj d x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [stdProj_apply]
    linarith [sq_nonneg ‖x.ofLp 0‖]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

lemma stdProj_stdEmbed (d : ℕ) (u : Ed d) : stdProj d (stdEmbed d u) = u := by
  ext i; simp [stdProj_apply, stdEmbed_apply_succ]

lemma stdEmbed_stdProj_of_zero (d : ℕ) {x : Amb d} (hx : x.ofLp 0 = 0) :
    stdEmbed d (stdProj d x) = x := by
  ext j
  cases j using Fin.cases with
  | zero => simp [stdEmbed_apply_zero, hx]
  | succ i => simp [stdEmbed_apply_succ, stdProj_apply]

/-- Negated standard embedding `Ed d →ₗᵢ[ℝ] Amb d` so `householderIso (e0 d) (e0 d) ∘ negStdEmbed = +stdEmbed`. -/
def negStdEmbed (d : ℕ) : Ed d →ₗᵢ[ℝ] Amb d where
  toLinearMap := -(stdEmbed d).toLinearMap
  norm_map' u := by simp [(stdEmbed d).norm_map u]

lemma eaChart0_mem_ball_half (d : ℕ) (hd : 2 ≤ d) {u0 : Ed d} (hu0 : ‖u0‖ < 1 / 4) :
    eaChart0 d hd u0 ∈ Metric.ball (e0 d).1 (1 / 2) := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hbi := (eaChart0_bilipschitz d hd u0
    (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
    (0 : Ed d) (Metric.mem_closedBall_self (by norm_num))).2
  rw [sub_zero, eaChart0_zero] at hbi
  change ‖eaChart0 d hd u0 - EuclideanSpace.single 0 1‖ < 1 / 2
  linarith

/-- Orthonormal tangent frame `Ed d →ₗᵢ[ℝ] E d` at `eaUnit U u0`. -/
def tanFrame (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (u0 : Ed d) (hu0 : ‖u0‖ < 1 / 4) :
    Ed d →ₗᵢ[ℝ] E d :=
  (U.toLinearIsometry.comp
    (householderIso (e0 d) (eaChart0_mem_ball_half d hd hu0)).toLinearIsometry).comp (negStdEmbed d)

/-- Adjoint projection `E d →L[ℝ] Ed d` onto the tangent frame at `eaUnit U u0`. -/
def tanFrameAdj (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (u0 : Ed d) : E d →L[ℝ] Ed d :=
  (-(stdProj d)).comp ((householderCLM (e0 d) (eaChart0 d hd u0)).comp U.symm.toContinuousLinearMap)

/-- Local distortion matrix `A(u0) : Ed d →L[ℝ] Ed d` of `eaChart0` relative to `tanFrame`. -/
def chartDist (d : ℕ) (hd : 2 ≤ d) (u0 : Ed d) : Ed d →L[ℝ] Ed d :=
  (-(stdProj d)).comp ((householderCLM (e0 d) (eaChart0 d hd u0)).comp (fderiv ℝ (eaChart0 d hd) u0))

lemma tanFrame_comp_chartDist (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {u0 : Ed d} (hu0 : ‖u0‖ < 1 / 4) (v : Ed d) :
    tanFrame d hd U u0 hu0 (chartDist d hd u0 v) = fderiv ℝ (eaUnit d hd U) u0 v := by
  have hy := eaChart0_mem_ball_half d hd hu0
  have htan : inner ℝ (fderiv ℝ (eaChart0 d hd) u0 v) (eaChart0 d hd u0) = 0 :=
    eaChart0_fderiv_tangent d hd u0 (by rw [Metric.mem_ball, dist_zero_right]; linarith) v
  have h0 : (householderCLM (e0 d) (eaChart0 d hd u0) (fderiv ℝ (eaChart0 d hd) u0 v)).ofLp 0 = 0 := by
    rw [← inner_e0_eq]
    have hz : householderIso (e0 d) hy (e0 d).1 = eaChart0 d hd u0 := by
      rw [householderIso_apply, householderCLM_z0 (e0 d) hy,
        unitProj_eq_inv_norm (norm_ne_zero_iff.mp (by rw [eaChart0_norm d hd (by linarith)]; norm_num)),
        eaChart0_norm d hd (by linarith), inv_one, one_smul]
    change inner ℝ (householderIso (e0 d) hy (fderiv ℝ (eaChart0 d hd) u0 v)) (e0 d).1 = 0
    rw [← (householderIso (e0 d) hy).inner_map_map, hz, householderIso_apply, householderIso_apply,
      householderCLM_invol (e0 d) hy, htan]
  have hneg : negStdEmbed d (chartDist d hd u0 v) =
      householderCLM (e0 d) (eaChart0 d hd u0) (fderiv ℝ (eaChart0 d hd) u0 v) := by
    simp only [negStdEmbed, chartDist, LinearIsometry.coe_mk,
      LinearMap.neg_apply, ContinuousLinearMap.comp_apply, neg_apply, map_neg, neg_neg]
    exact stdEmbed_stdProj_of_zero d h0
  have hfd : fderiv ℝ (eaUnit d hd U) u0 v = U (fderiv ℝ (eaChart0 d hd) u0 v) := by
    have hda : DifferentiableAt ℝ (eaChart0 d hd) u0 :=
      ((eaChart0_contDiffOn d hd).differentiableOn (by simp) u0
        (by rw [Metric.mem_ball, dist_zero_right]; linarith)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))
    have hc := (U.toContinuousLinearEquiv.hasFDerivAt.comp u0 hda.hasFDerivAt).fderiv
    exact congrArg (fun L => L v) hc
  change U (householderIso (e0 d) hy (negStdEmbed d (chartDist d hd u0 v))) = _
  rw [hneg, householderIso_apply, householderCLM_invol (e0 d) hy, hfd]

lemma chartDist_zero (d : ℕ) (hd : 2 ≤ d) :
    chartDist d hd 0 = ContinuousLinearMap.id ℝ (Ed d) := by
  have hy := eaChart0_mem_ball_half d hd (by simp : ‖(0 : Ed d)‖ < 1 / 4)
  have hfd0 : fderiv ℝ (eaChart0 d hd) 0 = (stdEmbed d).toContinuousLinearMap := by
    have h1 := eaChart0_fderiv_near_isometry d hd
    obtain ⟨C, _, hC⟩ := h1
    have h0 := hC 0 (Metric.mem_closedBall_self (by norm_num))
    rw [norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  apply ContinuousLinearMap.ext
  intro v
  simp only [chartDist, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, hfd0, eaChart0_zero]
  have hhh : householderCLM (e0 d) (EuclideanSpace.single 0 1) (stdEmbed d v) = -(stdEmbed d v) := by
    rw [householderCLM_apply]
    have hu : unitProj (EuclideanSpace.single 0 (1 : ℝ)) = (e0 d).1 := by
      change unitProj (e0 d).1 = (e0 d).1; exact unitProj_sphere (e0 d)
    rw [hu]
    have hinner : inner ℝ ((e0 d).1 + (e0 d).1) (stdEmbed d v) = 0 := by
      rw [inner_add_left, real_inner_comm, inner_e0_eq, stdEmbed_apply_zero, add_zero]
    simp [hinner]
  change -(stdProj d (householderCLM (e0 d) (EuclideanSpace.single 0 1) (stdEmbed d v))) = v
  rw [hhh, map_neg, neg_neg, stdProj_stdEmbed]

lemma chartDist_contDiffOn (d : ℕ) (hd : 2 ≤ d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (chartDist d hd) (Metric.ball 0 (1 / 4)) := by
  have hmaps : MapsTo (eaChart0 d hd) (Metric.ball 0 (1 / 4)) (Metric.ball (e0 d).1 (1 / 2)) :=
    fun u hu => eaChart0_mem_ball_half d hd (by simpa [Metric.mem_ball, dist_zero_right] using hu)
  have hhh : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => householderCLM (e0 d) (eaChart0 d hd u))
      (Metric.ball 0 (1 / 4)) :=
    (contDiffOn_householderCLM (e0 d)).comp
      ((eaChart0_contDiffOn d hd).mono (Metric.ball_subset_ball (by norm_num))) hmaps
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (eaChart0 d hd)) (Metric.ball 0 (1 / 4)) :=
    ((eaChart0_contDiffOn d hd).fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono
      (Metric.ball_subset_ball (by norm_num))
  have hcomp1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => (householderCLM (e0 d) (eaChart0 d hd u)).comp (fderiv ℝ (eaChart0 d hd) u))
      (Metric.ball 0 (1 / 4)) := hhh.clm_comp hfd
  exact contDiffOn_const.clm_comp hcomp1

theorem norm_chartDist_sub_id (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_dist > 0, ∀ u0 : Ed d, ‖u0‖ ≤ 1 / 8 →
      ‖chartDist d hd u0 - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ C_dist * ‖u0‖ := by
  have hsub : Metric.closedBall (0 : Ed d) (1 / 8) ⊆ Metric.ball (0 : Ed d) (1 / 4) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hcd1 : ContDiffOn ℝ 1 (chartDist d hd) (Metric.ball 0 (1 / 4)) :=
    (chartDist_contDiffOn d hd).of_le (by simp)
  have hcont : ContinuousOn (fun u => ‖fderiv ℝ (chartDist d hd) u‖) (Metric.closedBall 0 (1 / 8)) :=
    ((hcd1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono hsub).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Ed d) (1 / 8)).exists_bound_of_continuousOn hcont
  refine ⟨max C 1, by positivity, fun u0 hu0 => ?_⟩
  rw [← chartDist_zero d hd]
  have hdiff : ∀ w ∈ Metric.closedBall (0 : Ed d) (1 / 8), DifferentiableAt ℝ (chartDist d hd) w :=
    fun w hw => (hcd1.differentiableOn one_ne_zero w (hsub hw)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hsub hw))
  have hbd : ∀ w ∈ Metric.closedBall (0 : Ed d) (1 / 8), ‖fderiv ℝ (chartDist d hd) w‖ ≤ max C 1 := by
    intro w hw
    have h1 := hC w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (fderiv ℝ (chartDist d hd) w))] at h1
    exact h1.trans (le_max_left _ _)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd
    (convex_closedBall (0 : Ed d) (1 / 8)) (Metric.mem_closedBall_self (by norm_num))
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hu0)
  simpa using hmvt

/-- Coordinate derivative of `eaChart0` along a standard basis vector. -/
private lemma eaChart0_coord_hasDeriv (d : ℕ) (hd : 2 ≤ d) {u : Ed d} (hu : ‖u‖ < 1 / 2)
    (k : Fin d) (idx : Fin (d + 1)) :
    HasDerivAt (fun t : ℝ => (eaChart0 d hd (u + t • EuclideanSpace.single k 1)).ofLp idx)
      ((fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single k 1)).ofLp idx) 0 := by
  have hda : DifferentiableAt ℝ (eaChart0 d hd) u :=
    ((eaChart0_contDiffOn d hd).differentiableOn (by simp) u
      (by rw [Metric.mem_ball, dist_zero_right]; linarith)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  have hline : HasDerivAt (fun t : ℝ => u + t • EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k 1)).const_add u
  have h0eq : u + (0 : ℝ) • EuclideanSpace.single k 1 = u := by simp
  have hc := (ambProj d idx).hasFDerivAt.comp u hda.hasFDerivAt
  rw [← h0eq] at hc
  have hcd := hc.comp_hasDerivAt 0 hline
  exact hcd.congr_deriv (by rw [h0eq]; rfl)

private lemma eaChart0_rSq_hasDeriv (d : ℕ) (hd : 2 ≤ d) (u : Ed d) (k : Fin d) :
    HasDerivAt (fun t : ℝ => rSq d hd (u + t • EuclideanSpace.single k 1))
      (if k.1 < d - 1 then 2 * u.ofLp k else 0) 0 := by
  have hsingle : ∀ (j : Fin d), (EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then 1 else 0 :=
    fun j => by simp [EuclideanSpace.single]
  unfold rSq
  have hterm : ∀ m : Fin (d - 1),
      HasDerivAt (fun t : ℝ => ((u + t • EuclideanSpace.single k 1).ofLp ⟨m.1, by omega⟩) ^ 2)
        (if k.1 = m.1 then 2 * u.ofLp ⟨m.1, by omega⟩ else 0) 0 := fun m => by
    have hlin : HasDerivAt (fun t : ℝ => (u + t • EuclideanSpace.single k 1).ofLp ⟨m.1, by omega⟩)
        (if k.1 = m.1 then 1 else 0) 0 := by
      have heq : (fun t : ℝ => (u + t • EuclideanSpace.single k 1).ofLp ⟨m.1, by omega⟩) =
          fun t => u.ofLp ⟨m.1, by omega⟩ + t * (if k.1 = m.1 then 1 else 0) := by
        funext t
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsingle ⟨m.1, by omega⟩]
        by_cases hkm : k.1 = m.1
        · have hfe : (⟨m.1, by omega⟩ : Fin d) = k := Fin.ext hkm.symm
          simp [hkm, hfe]
        · have hfe : (⟨m.1, by omega⟩ : Fin d) ≠ k := fun h => hkm (congrArg Fin.val h).symm
          simp [hkm, hfe]
      rw [heq]
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (if k.1 = m.1 then (1 : ℝ) else 0)).const_add
        (u.ofLp ⟨m.1, by omega⟩)
      simpa using h1
    have hsq := hlin.fun_pow 2
    have hval : (u + (0 : ℝ) • EuclideanSpace.single k 1).ofLp ⟨m.1, by omega⟩ =
        u.ofLp ⟨m.1, by omega⟩ := by simp
    rw [hval] at hsq
    refine hsq.congr_deriv ?_
    by_cases hkm : k.1 = m.1 <;> simp [hkm]
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (d - 1)))) fun m _ => hterm m
  refine hsum.congr_deriv ?_
  by_cases hk : k.1 < d - 1
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨k.1, hk⟩]
    · simp
    · intro m _ hm
      have hne : k.1 ≠ m.1 := fun h => hm (Fin.ext h.symm)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hne : k.1 ≠ m.1 := by omega
    simp [hne]

private lemma eaChart0_sqrt_hasDeriv (d : ℕ) (hd : 2 ≤ d) {u : Ed d} (hu : ‖u‖ < 1 / 2) (k : Fin d) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - rSq d hd (u + t • EuclideanSpace.single k 1)))
      (if k.1 < d - 1 then -(u.ofLp k / Real.sqrt (1 - rSq d hd u)) else 0) 0 := by
  have h1r_pos : 0 < 1 - rSq d hd u := by
    have h1 := rSq_le_norm_sq d hd u; nlinarith [norm_nonneg u]
  have hs_pos : 0 < Real.sqrt (1 - rSq d hd u) := Real.sqrt_pos.mpr h1r_pos
  have hsub : HasDerivAt (fun t : ℝ => 1 - rSq d hd (u + t • EuclideanSpace.single k 1))
      (-(if k.1 < d - 1 then 2 * u.ofLp k else 0)) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (eaChart0_rSq_hasDeriv d hd u k)
  have hval : 1 - rSq d hd (u + (0 : ℝ) • EuclideanSpace.single k 1) = 1 - rSq d hd u := by simp
  have hsq := (Real.hasDerivAt_sqrt (by rw [hval]; exact h1r_pos.ne')).comp 0 hsub
  rw [hval] at hsq
  refine hsq.congr_deriv ?_
  by_cases hk : k.1 < d - 1 <;> simp only [hk, ↓reduceIte]
  · field_simp [hs_pos.ne']
  · ring

private lemma eaChart0_theta_hasDeriv (d : ℕ) (hd : 2 ≤ d) (u : Ed d) (k : Fin d) :
    HasDerivAt (fun t : ℝ => (u + t • EuclideanSpace.single k 1).ofLp ⟨d - 1, by omega⟩)
      (if k.1 < d - 1 then 0 else 1) 0 := by
  have hsingle : ∀ (j : Fin d), (EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then 1 else 0 :=
    fun j => by simp [EuclideanSpace.single]
  have heq : (fun t : ℝ => (u + t • EuclideanSpace.single k 1).ofLp ⟨d - 1, by omega⟩) =
      fun t => u.ofLp ⟨d - 1, by omega⟩ + t * (if k.1 < d - 1 then 0 else 1) := by
    funext t
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsingle ⟨d - 1, by omega⟩]
    by_cases hk : k.1 < d - 1
    · have hne : (⟨d - 1, by omega⟩ : Fin d) ≠ k := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hk, hne]
    · have heq' : (⟨d - 1, by omega⟩ : Fin d) = k := Fin.ext (by dsimp; omega)
      simp [hk, heq']
  rw [heq]
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (if k.1 < d - 1 then (0 : ℝ) else 1)).const_add
    (u.ofLp ⟨d - 1, by omega⟩)
  simpa using h1

private lemma eaChart0_fderiv_single_zero (d : ℕ) (hd : 2 ≤ d) {u : Ed d} (hu : ‖u‖ < 1 / 2)
    (k : Fin d) :
    (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single k 1)).ofLp 0 =
      if k.1 < d - 1 then
        -(u.ofLp k / Real.sqrt (1 - rSq d hd u)) * Real.cos (u.ofLp ⟨d - 1, by omega⟩)
      else -Real.sqrt (1 - rSq d hd u) * Real.sin (u.ofLp ⟨d - 1, by omega⟩) := by
  have h0 := eaChart0_coord_hasDeriv d hd hu k 0
  have h0_eq : (fun t : ℝ => (eaChart0 d hd (u + t • EuclideanSpace.single k 1)).ofLp 0) =
      fun t => Real.sqrt (1 - rSq d hd (u + t • EuclideanSpace.single k 1)) *
        Real.cos ((u + t • EuclideanSpace.single k 1).ofLp ⟨d - 1, by omega⟩) :=
    funext fun t => eaChart0_coord_zero d hd _
  rw [h0_eq] at h0
  have hv1 : Real.sqrt (1 - rSq d hd (u + (0 : ℝ) • EuclideanSpace.single k 1)) =
      Real.sqrt (1 - rSq d hd u) := by simp
  have hv2 : (u + (0 : ℝ) • EuclideanSpace.single k 1).ofLp ⟨d - 1, by omega⟩ =
      u.ofLp ⟨d - 1, by omega⟩ := by simp
  have hcos_d := (Real.hasDerivAt_cos ((u + (0 : ℝ) • EuclideanSpace.single k 1).ofLp ⟨d - 1, by omega⟩)).comp
    0 (eaChart0_theta_hasDeriv d hd u k)
  rw [hv2] at hcos_d
  have hmul := (eaChart0_sqrt_hasDeriv d hd hu k).fun_mul hcos_d
  dsimp only [Function.comp_apply] at hmul
  rw [hv1, hv2] at hmul
  rw [h0.unique hmul]
  by_cases hk : k.1 < d - 1 <;> simp only [hk, ↓reduceIte] <;> ring

private lemma eaChart0_fderiv_single_last (d : ℕ) (hd : 2 ≤ d) {u : Ed d} (hu : ‖u‖ < 1 / 2)
    (k : Fin d) :
    (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single k 1)).ofLp ⟨d, by omega⟩ =
      if k.1 < d - 1 then
        -(u.ofLp k / Real.sqrt (1 - rSq d hd u)) * Real.sin (u.ofLp ⟨d - 1, by omega⟩)
      else Real.sqrt (1 - rSq d hd u) * Real.cos (u.ofLp ⟨d - 1, by omega⟩) := by
  have hd' := eaChart0_coord_hasDeriv d hd hu k ⟨d, by omega⟩
  have hd_eq : (fun t : ℝ => (eaChart0 d hd (u + t • EuclideanSpace.single k 1)).ofLp ⟨d, by omega⟩) =
      fun t => Real.sqrt (1 - rSq d hd (u + t • EuclideanSpace.single k 1)) *
        Real.sin ((u + t • EuclideanSpace.single k 1).ofLp ⟨d - 1, by omega⟩) :=
    funext fun t => eaChart0_coord_last d hd _
  rw [hd_eq] at hd'
  have hv1 : Real.sqrt (1 - rSq d hd (u + (0 : ℝ) • EuclideanSpace.single k 1)) =
      Real.sqrt (1 - rSq d hd u) := by simp
  have hv2 : (u + (0 : ℝ) • EuclideanSpace.single k 1).ofLp ⟨d - 1, by omega⟩ =
      u.ofLp ⟨d - 1, by omega⟩ := by simp
  have hsin_d := (Real.hasDerivAt_sin ((u + (0 : ℝ) • EuclideanSpace.single k 1).ofLp ⟨d - 1, by omega⟩)).comp
    0 (eaChart0_theta_hasDeriv d hd u k)
  rw [hv2] at hsin_d
  have hmul := (eaChart0_sqrt_hasDeriv d hd hu k).fun_mul hsin_d
  dsimp only [Function.comp_apply] at hmul
  rw [hv1, hv2] at hmul
  rw [hd'.unique hmul]
  by_cases hk : k.1 < d - 1 <;> simp only [hk, ↓reduceIte] <;> ring

private lemma eaChart0_fderiv_single_mid (d : ℕ) (hd : 2 ≤ d) {u : Ed d} (hu : ‖u‖ < 1 / 2)
    (k : Fin d) (m : Fin (d - 1)) :
    (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single k 1)).ofLp ⟨m.1 + 1, by omega⟩ =
      if k.1 = m.1 then 1 else 0 := by
  have hsingle : ∀ (j : Fin d), (EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then 1 else 0 :=
    fun j => by simp [EuclideanSpace.single]
  have hm := eaChart0_coord_hasDeriv d hd hu k ⟨m.1 + 1, by omega⟩
  have hm_eq : (fun t : ℝ => (eaChart0 d hd (u + t • EuclideanSpace.single k 1)).ofLp ⟨m.1 + 1, by omega⟩) =
      fun t => u.ofLp ⟨m.1, by omega⟩ + t * (if k.1 = m.1 then 1 else 0) := by
    funext t
    rw [eaChart0_coord_mid d hd _ m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hsingle ⟨m.1, by omega⟩]
    by_cases hkm : k.1 = m.1
    · have hfe : (⟨m.1, by omega⟩ : Fin d) = k := Fin.ext hkm.symm
      simp [hkm, hfe]
    · have hfe : (⟨m.1, by omega⟩ : Fin d) ≠ k := fun h => hkm (congrArg Fin.val h).symm
      simp [hkm, hfe]
  rw [hm_eq] at hm
  have hlin : HasDerivAt (fun t : ℝ => u.ofLp ⟨m.1, by omega⟩ + t * (if k.1 = m.1 then 1 else 0))
      (if k.1 = m.1 then 1 else 0) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (if k.1 = m.1 then (1 : ℝ) else 0)).const_add
      (u.ofLp ⟨m.1, by omega⟩)
    simpa using h1
  exact hm.unique hlin

/-- Exact Gram inner product of the Jacobian of `eaChart0` at `u ∈ ball 0 (1/2)`. -/
private lemma eaChart0_gram_inner (d : ℕ) (hd : 2 ≤ d) {u : Ed d} (hu : ‖u‖ < 1 / 2)
    (i j : Fin d) :
    inner ℝ (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single i 1))
      (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single j 1)) =
      if i.1 = d - 1 ∧ j.1 = d - 1 then 1 - rSq d hd u
      else if i.1 < d - 1 ∧ j.1 < d - 1 then
        (if i = j then 1 else 0) + (1 - rSq d hd u)⁻¹ * u.ofLp i * u.ofLp j
      else 0 := by
  have hru : rSq d hd u < 1 := by
    have h1 := rSq_le_norm_sq d hd u; nlinarith [norm_nonneg u]
  have h1r_pos : 0 < 1 - rSq d hd u := by linarith
  set s := Real.sqrt (1 - rSq d hd u)
  have hs_sq : s ^ 2 = 1 - rSq d hd u := Real.sq_sqrt h1r_pos.le
  set θ := u.ofLp ⟨d - 1, by omega⟩
  -- Expand inner product using the coordinate derivatives
  have hinner_exp : ∀ v w : Amb d,
      inner ℝ v w = v.ofLp 0 * w.ofLp 0 +
        (∑ m : Fin (d - 1), v.ofLp ⟨m.1 + 1, by omega⟩ * w.ofLp ⟨m.1 + 1, by omega⟩) +
        v.ofLp ⟨d, by omega⟩ * w.ofLp ⟨d, by omega⟩ := by
    intro v w
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
    simp only [star_trivial]
    have hsplit : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
        ∑ r : Fin (n + 1), f r = (∑ m : Fin n, f ⟨m.1, Nat.lt_succ_of_lt m.2⟩) + f ⟨n, Nat.lt_succ_self n⟩ :=
      fun n f => Fin.sum_univ_castSucc f
    have hcast : ∀ (g : Fin d → ℝ),
        ∑ r : Fin d, g r = (∑ m : Fin (d - 1), g ⟨m.1, by omega⟩) + g ⟨d - 1, by omega⟩ := by
      obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
      exact fun g => hsplit n g
    rw [hcast (fun r : Fin d => w.ofLp r.succ * v.ofLp r.succ)]
    simp only [Fin.succ_mk]
    have hlast : (⟨d - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hlast]
    have hmid : ∑ m : Fin (d - 1), w.ofLp ⟨m.1 + 1, by omega⟩ * v.ofLp ⟨m.1 + 1, by omega⟩ =
        ∑ m : Fin (d - 1), v.ofLp ⟨m.1 + 1, by omega⟩ * w.ofLp ⟨m.1 + 1, by omega⟩ :=
      Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [hmid]; ring
  rw [hinner_exp, eaChart0_fderiv_single_zero d hd hu i, eaChart0_fderiv_single_zero d hd hu j,
    eaChart0_fderiv_single_last d hd hu i, eaChart0_fderiv_single_last d hd hu j]
  have hmid_eq : ∑ m : Fin (d - 1),
      (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single i 1)).ofLp ⟨m.1 + 1, by omega⟩ *
      (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single j 1)).ofLp ⟨m.1 + 1, by omega⟩ =
      if i.1 < d - 1 ∧ j.1 < d - 1 then (if i = j then 1 else 0) else 0 := by
    have hcongr : ∀ m : Fin (d - 1),
        (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single i 1)).ofLp ⟨m.1 + 1, by omega⟩ *
        (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single j 1)).ofLp ⟨m.1 + 1, by omega⟩ =
        if i.1 = m.1 ∧ j.1 = m.1 then 1 else 0 := fun m => by
      rw [eaChart0_fderiv_single_mid d hd hu i m, eaChart0_fderiv_single_mid d hd hu j m]
      split_ifs <;> simp_all
    simp_rw [hcongr]
    by_cases hlt : i.1 < d - 1 ∧ j.1 < d - 1
    · simp only [hlt]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        rw [Finset.sum_eq_single ⟨i.1, hlt.1⟩]
        · simp
        · intro m _ hm; have : i.1 ≠ m.1 := fun h => hm (Fin.ext h.symm); simp [this]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ => ?_
        split_ifs with h
        · exact False.elim (hij (Fin.ext (by omega)))
        · rfl
    · simp only [hlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with h
      · exact False.elim (hlt ⟨by omega, by omega⟩)
      · rfl
  rw [hmid_eq]
  have hcs := Real.cos_sq_add_sin_sq θ
  by_cases hi : i.1 < d - 1 <;> by_cases hj : j.1 < d - 1
  · have hi_ne : i.1 ≠ d - 1 := by omega
    simp only [hi, hj, hi_ne, and_self, false_and, ↓reduceIte]
    have hcalc : (-(u.ofLp i / s) * Real.cos θ) * (-(u.ofLp j / s) * Real.cos θ) +
        (-(u.ofLp i / s) * Real.sin θ) * (-(u.ofLp j / s) * Real.sin θ) =
        (1 - rSq d hd u)⁻¹ * u.ofLp i * u.ofLp j := by
      have h1 : (-(u.ofLp i / s) * Real.cos θ) * (-(u.ofLp j / s) * Real.cos θ) +
          (-(u.ofLp i / s) * Real.sin θ) * (-(u.ofLp j / s) * Real.sin θ) =
          (u.ofLp i * u.ofLp j / s ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      rw [h1, hcs, mul_one, hs_sq]; ring
    linarith
  · have hi_ne : i.1 ≠ d - 1 := by omega
    simp only [hi, hj, hi_ne, and_false, false_and, ↓reduceIte]
    ring
  · have hj_ne : j.1 ≠ d - 1 := by omega
    simp only [hi, hj, hj_ne, false_and, and_false, ↓reduceIte]
    ring
  · have hi_eq : i.1 = d - 1 := by omega
    have hj_eq : j.1 = d - 1 := by omega
    simp only [hi_eq, hj_eq, lt_irrefl, and_self, ↓reduceIte]
    have h1 : -s * Real.sin θ * (-s * Real.sin θ) + 0 + s * Real.cos θ * (s * Real.cos θ) =
        s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    rw [h1, hcs, mul_one, hs_sq]

/-- Determinant of the Gram matrix `(df(u))^T (df(u))` of `eaChart0` equals `1` identically! -/
lemma eaChart0_gram_det_eq_one (d : ℕ) (hd : 2 ≤ d) {u : Ed d} (hu : ‖u‖ < 1 / 2) :
    Matrix.det (Matrix.of fun i j : Fin d =>
      inner ℝ (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single i 1))
        (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single j 1))) = 1 := by
  have hru : rSq d hd u < 1 := by
    have h1 := rSq_le_norm_sq d hd u; nlinarith [norm_nonneg u]
  have h1r_pos : 0 < 1 - rSq d hd u := by linarith
  let v : Fin d → ℝ := fun i => if i.1 < d - 1 then u.ofLp i else 0
  let w : Fin d → ℝ := fun i => (1 - rSq d hd u)⁻¹ * v i
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i : Fin d =>
    if i.1 = d - 1 then 1 - rSq d hd u else 1
  let M : Matrix (Fin d) (Fin d) ℝ :=
    1 + Matrix.replicateCol (Fin 1) w * Matrix.replicateRow (Fin 1) v
  have hG_eq : Matrix.of (fun i j : Fin d =>
      inner ℝ (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single i 1))
        (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single j 1))) = D * M := by
    ext i j
    rw [Matrix.of_apply, eaChart0_gram_inner d hd hu i j, Matrix.diagonal_mul]
    simp only [M, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, w, v]
    by_cases hi : i.1 < d - 1 <;> by_cases hj : j.1 < d - 1
    · have hi_ne : i.1 ≠ d - 1 := by omega
      simp only [hi, hj, hi_ne, and_self, false_and, ↓reduceIte, one_mul]
    · have hi_ne : i.1 ≠ d - 1 := by omega
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hi, hj, hi_ne, hij, and_false, false_and, ↓reduceIte, mul_zero, add_zero]
    · have hi_eq : i.1 = d - 1 := by omega
      have hj_ne : j.1 ≠ d - 1 := by omega
      have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp only [hj, hi_eq, hj_ne, hij, and_false, false_and, lt_irrefl, ↓reduceIte,
        mul_zero, zero_mul, add_zero]
    · have hi_eq : i.1 = d - 1 := by omega
      have hj_eq : j.1 = d - 1 := by omega
      have hij : i = j := Fin.ext (by omega)
      simp only [hj_eq, hij, lt_irrefl, and_self, ↓reduceIte, mul_zero, add_zero, mul_one]
  rw [hG_eq, Matrix.det_mul, Matrix.det_diagonal]
  have hdetM : M.det = 1 + dotProduct v w :=
    Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) w v
  rw [hdetM]
  have hprod_D : (∏ i : Fin d, if i.1 = d - 1 then 1 - rSq d hd u else 1) = 1 - rSq d hd u := by
    rw [Finset.prod_eq_single ⟨d - 1, by omega⟩]
    · simp
    · intro i _ hi; have : i.1 ≠ d - 1 := fun h => hi (Fin.ext h); simp [this]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hdot : dotProduct v w = (1 - rSq d hd u)⁻¹ * rSq d hd u := by
    unfold dotProduct
    have hsum_eq : ∑ i : Fin d, v i * w i =
        ∑ i : Fin (d - 1), (1 - rSq d hd u)⁻¹ * (u.ofLp ⟨i.1, by omega⟩) ^ 2 := by
      have hcast : ∀ (g : Fin d → ℝ),
          ∑ i : Fin d, g i = (∑ m : Fin (d - 1), g ⟨m.1, by omega⟩) + g ⟨d - 1, by omega⟩ := by
        obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
        exact fun g => Fin.sum_univ_castSucc g
      rw [hcast]
      have hlast : v ⟨d - 1, by omega⟩ * w ⟨d - 1, by omega⟩ = 0 := by simp [v, w]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [v, w, m.2, ↓reduceIte]; ring
    rw [hsum_eq, ← Finset.mul_sum]; rfl
  rw [hprod_D, hdot]
  field_simp [h1r_pos.ne']
  ring

private lemma continuousOn_finset_sum_aux {ι : Type*} {s : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (f i) s) (S : Finset ι) :
    ContinuousOn (fun t => ∑ i ∈ S, f i t) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a).add ih

/-- Continuity of `t ↦ Matrix.det (Matrix.of (A t))` from entrywise continuity. -/
private lemma continuousOn_matrix_det {d : ℕ} {s : Set ℝ} {A : ℝ → Fin d → Fin d → ℝ}
    (hA : ∀ i j : Fin d, ContinuousOn (fun t => A t i j) s) :
    ContinuousOn (fun t => Matrix.det (Matrix.of (A t))) s := by
  simp_rw [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  refine continuousOn_finset_sum_aux (fun σ => continuousOn_const.mul ?_) Finset.univ
  exact continuousOn_finsetProd Finset.univ fun i _ => hA (σ i) i

/-- Express `LinearMap.det L.toLinearMap` as determinant of its coordinate matrix. -/
private lemma det_eq_matrix_det {d : ℕ} (L : Ed d →L[ℝ] Ed d) :
    LinearMap.det L.toLinearMap =
      Matrix.det (Matrix.of fun i j : Fin d => (L (EuclideanSpace.single j 1)).ofLp i) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hA : LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap =
      Matrix.of fun i j : Fin d => (L (EuclideanSpace.single j 1)).ofLp i := by
    ext i j; exact toMatrix_basisFun_apply L i j
  exact (LinearMap.det_toMatrix b.toBasis L.toLinearMap).symm.trans (congrArg Matrix.det hA)

private lemma chartDist_det_sq_eq_one (d : ℕ) (hd : 2 ≤ d) {u : Ed d} (hu : ‖u‖ < 1 / 4) :
    (LinearMap.det (chartDist d hd u).toLinearMap) ^ 2 = 1 := by
  let M : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j : Fin d => (chartDist d hd u (EuclideanSpace.single j 1)).ofLp i
  have hdetM : LinearMap.det (chartDist d hd u).toLinearMap = Matrix.det M :=
    det_eq_matrix_det (chartDist d hd u)
  have hMtM : M.transpose * M = Matrix.of (fun i j : Fin d =>
      inner ℝ (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single i 1))
        (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single j 1))) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    have hinner_chart : inner ℝ (chartDist d hd u (EuclideanSpace.single i 1))
        (chartDist d hd u (EuclideanSpace.single j 1)) =
        inner ℝ (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single i 1))
          (fderiv ℝ (eaChart0 d hd) u (EuclideanSpace.single j 1)) := by
      have h1 := tanFrame_comp_chartDist d hd (LinearIsometryEquiv.refl ℝ (E d)) hu (EuclideanSpace.single i 1)
      have h2 := tanFrame_comp_chartDist d hd (LinearIsometryEquiv.refl ℝ (E d)) hu (EuclideanSpace.single j 1)
      rw [← (tanFrame d hd (LinearIsometryEquiv.refl ℝ (E d)) u hu).inner_map_map, h1, h2]
      rfl
    rw [← hinner_chart, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [M, Matrix.transpose_apply, Matrix.of_apply, star_trivial]
    ring
  rw [hdetM, sq]
  nth_rw 1 [← Matrix.det_transpose M]
  rw [← Matrix.det_mul, hMtM]
  exact eaChart0_gram_det_eq_one d hd (hu.trans (by norm_num))

private lemma continuousOn_clm_entry {d : ℕ} {s : Set ℝ} {L : ℝ → (Ed d →L[ℝ] Ed d)}
    (hL : ContinuousOn L s) (i j : Fin d) :
    ContinuousOn (fun t => (L t (EuclideanSpace.single j 1)).ofLp i) s :=
  (EuclideanSpace.proj i).continuous.comp_continuousOn
    ((ContinuousLinearMap.apply ℝ (Ed d) (EuclideanSpace.single j 1)).continuous.comp_continuousOn hL)

/-- `chartDist d hd u0` has determinant `+1` for every `‖u0‖ < 1 / 4`! -/
theorem chartDist_det_eq_one (d : ℕ) (hd : 2 ≤ d) {u0 : Ed d} (hu0 : ‖u0‖ < 1 / 4) :
    LinearMap.det (chartDist d hd u0).toLinearMap = 1 := by
  let A : ℝ → Fin d → Fin d → ℝ := fun t i j =>
    (chartDist d hd (t • u0) (EuclideanSpace.single j 1)).ofLp i
  let g : ℝ → ℝ := fun t => Matrix.det (Matrix.of (A t))
  have hg_eq : ∀ t : ℝ, g t = LinearMap.det (chartDist d hd (t • u0)).toLinearMap := fun t =>
    (det_eq_matrix_det (chartDist d hd (t • u0))).symm
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have hmap : MapsTo (fun t : ℝ => t • u0) (Icc 0 1) (Metric.ball 0 (1 / 4)) := fun t ht => by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖u0‖ ≤ 1 * ‖u0‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ < 1 / 4 := by rw [one_mul]; exact hu0
    have hline_c : Continuous (fun t : ℝ => t • u0) :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u0).continuous
    have hcd : ContinuousOn (fun t : ℝ => chartDist d hd (t • u0)) (Icc 0 1) :=
      (chartDist_contDiffOn d hd).continuousOn.comp hline_c.continuousOn hmap
    exact continuousOn_matrix_det (A := A) (fun i j => continuousOn_clm_entry hcd i j)
  have hg_sq : ∀ t ∈ Icc (0 : ℝ) 1, g t = 1 ∨ g t = -1 := fun t ht => by
    rw [hg_eq t]
    have ht_lt : ‖t • u0‖ < 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖u0‖ ≤ 1 * ‖u0‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ < 1 / 4 := by rw [one_mul]; exact hu0
    exact sq_eq_one_iff.mp (chartDist_det_sq_eq_one d hd ht_lt)
  have hg0 : g 0 = 1 := by rw [hg_eq 0]; simp [chartDist_zero]
  by_contra hne
  have hg1 : g 1 = -1 := by
    rcases hg_sq 1 (right_mem_Icc.mpr zero_le_one) with h1 | hm1
    · rw [hg_eq 1, one_smul] at h1
      exact False.elim (hne h1)
    · exact hm1
  have h0_mem : (0 : ℝ) ∈ g '' Icc 0 1 := by
    have hconn := isConnected_Icc (a := (0 : ℝ)) (b := 1) zero_le_one
    have himg := hconn.image g hg_cont
    exact himg.Icc_subset ⟨1, right_mem_Icc.mpr zero_le_one, hg1⟩ ⟨0, left_mem_Icc.mpr zero_le_one, hg0⟩
      ⟨by norm_num, by norm_num⟩
  rcases h0_mem with ⟨t, ht, hgt⟩
  rcases hg_sq t ht with h1 | hm1 <;> linarith

/-- Chord approximation across a `W`-box centered at `R • u0`: error is `O((W / R) * ‖z - w‖)`. -/
theorem eaMicro_chord_approx (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_ch > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R W : ℝ} (u0 z w : Ed d),
      0 < R → 0 < W → (hu0 : ‖u0‖ ≤ 1 / 8) →
      ‖z - R • u0‖ ≤ 2 * W → ‖w - R • u0‖ ≤ 2 * W → 2 * W ≤ R / 8 →
      ‖eaMicro d hd U R z - eaMicro d hd U R w -
        tanFrame d hd U u0 (by linarith) (chartDist d hd u0 (z - w))‖ ≤
        C_ch * (W / R) * ‖z - w‖ := by
  obtain ⟨C2, hC2_pos, hC2⟩ := eaUnit_iteratedFDeriv_bound d hd 2
  refine ⟨2 * C2, by positivity, fun U R W u0 z w hR hW hu0 hz hw h2W => ?_⟩
  let a : Ed d := R⁻¹ • z
  let b : Ed d := R⁻¹ • w
  have ha_u0 : ‖a - u0‖ ≤ 2 * W / R := by
    have h1 : a - u0 = R⁻¹ • (z - R • u0) := by dsimp [a]; rw [smul_sub, inv_smul_smul₀ hR.ne']
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hz hR.le
  have hb_u0 : ‖b - u0‖ ≤ 2 * W / R := by
    have h1 : b - u0 = R⁻¹ • (w - R • u0) := by dsimp [b]; rw [smul_sub, inv_smul_smul₀ hR.ne']
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hw hR.le
  have h2WR : 2 * W / R ≤ 1 / 8 := by rw [div_le_iff₀ hR]; linarith
  -- Apply MVT to `g(v) := eaUnit U v - fderiv (eaUnit U) u0 v` on `closedBall u0 (2 * W / R)`!
  let g : Ed d → E d := fun v => eaUnit d hd U v - fderiv ℝ (eaUnit d hd U) u0 v
  let B := Metric.closedBall u0 (2 * W / R)
  have hB_sub : B ⊆ Metric.closedBall 0 (1 / 2) := fun v hv => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hv
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖v‖ ≤ ‖v - u0‖ + ‖u0‖ := by simpa using norm_add_le (v - u0) u0
    linarith
  have hcd2 : ContDiffOn ℝ 2 (eaUnit d hd U) (Metric.ball 0 (3 / 4)) :=
    (eaUnit_contDiffOn d hd U).of_le (by simp)
  have hdiff_g : ∀ v ∈ B, DifferentiableAt ℝ g v := fun v hv => by
    have hv_ball : v ∈ Metric.ball (0 : Ed d) (3 / 4) :=
      Metric.closedBall_subset_ball (by norm_num) (hB_sub hv)
    exact ((hcd2.differentiableOn (by norm_num) v hv_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds hv_ball)).sub (fderiv ℝ (eaUnit d hd U) u0).differentiableAt
  have hderiv_bd : ∀ v ∈ B, ‖fderiv ℝ g v‖ ≤ C2 * (2 * W / R) := by
    intro v hv
    have hv_ball : v ∈ Metric.ball (0 : Ed d) (3 / 4) :=
      Metric.closedBall_subset_ball (by norm_num) (hB_sub hv)
    have hfg : fderiv ℝ g v = fderiv ℝ (eaUnit d hd U) v - fderiv ℝ (eaUnit d hd U) u0 :=
      (((hcd2.differentiableOn (by norm_num) v hv_ball).differentiableAt
        (Metric.isOpen_ball.mem_nhds hv_ball)).hasFDerivAt.sub
        (fderiv ℝ (eaUnit d hd U) u0).hasFDerivAt).fderiv
    rw [hfg]
    have hfd_diff : ∀ q ∈ B, DifferentiableAt ℝ (fderiv ℝ (eaUnit d hd U)) q := fun q hq => by
      have hq_ball : q ∈ Metric.ball (0 : Ed d) (3 / 4) :=
        Metric.closedBall_subset_ball (by norm_num) (hB_sub hq)
      exact ((hcd2.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).differentiableOn one_ne_zero q
        hq_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hq_ball)
    have hfd_bd : ∀ q ∈ B, ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) q‖ ≤ C2 := fun q hq => by
      simpa [norm_fderiv_fderiv_eq] using hC2 U q (hB_sub hq)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hfd_diff hfd_bd
      (convex_closedBall u0 (2 * W / R)) (Metric.mem_closedBall_self (by positivity)) hv
    have hv_dist : ‖v - u0‖ ≤ 2 * W / R := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hv
    exact hmvt.trans (mul_le_mul_of_nonneg_left hv_dist hC2_pos.le)
  have hmvt_g := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_g hderiv_bd
    (convex_closedBall u0 (2 * W / R))
    (by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hb_u0)
    (by simpa [B, Metric.mem_closedBall, dist_eq_norm] using ha_u0)
  have hrew : eaMicro d hd U R z - eaMicro d hd U R w -
      tanFrame d hd U u0 (by linarith) (chartDist d hd u0 (z - w)) = R • (g a - g b) := by
    rw [tanFrame_comp_chartDist d hd U (by linarith)]
    unfold eaMicro g
    have hzw : z - w = R • (a - b) := by dsimp [a, b]; rw [smul_sub, smul_inv_smul₀ hR.ne', smul_inv_smul₀ hR.ne']
    rw [hzw, map_smul, map_sub]
    simp only [smul_sub]
    abel
  have hab_norm : ‖a - b‖ = R⁻¹ * ‖z - w‖ := by
    dsimp [a, b]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  calc R * ‖g a - g b‖
      ≤ R * (C2 * (2 * W / R) * ‖a - b‖) := mul_le_mul_of_nonneg_left hmvt_g hR.le
    _ = R * (C2 * (2 * W / R) * (R⁻¹ * ‖z - w‖)) := by rw [hab_norm]
    _ = 2 * C2 * (W / R) * ‖z - w‖ := by field_simp [hR.ne']

/-- Scalar chord-vs-flat norm approximation across a `W`-box. -/
theorem eaMicro_chord_norm_approx (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_ch > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R W : ℝ} (u0 z w : Ed d),
      0 < R → 0 < W → ‖u0‖ ≤ 1 / 8 →
      ‖z - R • u0‖ ≤ 2 * W → ‖w - R • u0‖ ≤ 2 * W → 2 * W ≤ R / 8 →
      |‖eaMicro d hd U R z - eaMicro d hd U R w‖ - ‖chartDist d hd u0 (z - w)‖| ≤
        C_ch * (W / R) * ‖z - w‖ := by
  obtain ⟨C_ch, hC_ch_pos, hch⟩ := eaMicro_chord_approx d hd
  refine ⟨C_ch, hC_ch_pos, fun U R W u0 z w hR hW hu0 hz hw h2W => ?_⟩
  have h1 := hch U u0 z w hR hW hu0 hz hw h2W
  have hnorm_tan : ‖tanFrame d hd U u0 (by linarith) (chartDist d hd u0 (z - w))‖ =
      ‖chartDist d hd u0 (z - w)‖ := (tanFrame d hd U u0 (by linarith)).norm_map _
  rw [← hnorm_tan]
  exact (abs_norm_sub_norm_le _ _).trans h1

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ} (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s ha ih =>
    have hf_a := h a (Finset.mem_insert_self a s)
    have hf_s := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      funext t; exact Finset.prod_insert ha
    rw [hfun]
    have hmul := hf_a.fun_mul hf_s
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, mul_comm (f' a)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun heq => ha (heq ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun hm => ha (Finset.mem_of_mem_erase hm))]
    ring

/-- Derivative of `Matrix.det` at the identity matrix equals `Matrix.trace`! -/
private lemma hasDerivAt_det_at_one {n : ℕ} {B : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hB0 : B 0 = 1)
    (hB' : ∀ i j : Fin n, HasDerivAt (fun t => B t i j) (M i j) 0) :
    HasDerivAt (fun t => Matrix.det (B t)) (Matrix.trace M) 0 := by
  have hdet_eq : (fun t => Matrix.det (B t)) =
      fun t => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, B t (σ i) i := by
    funext t; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt (fun t => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, B t (σ i) i)
        (if σ = 1 then Matrix.trace M else 0) 0 := by
    intro σ
    have hprod := hasDerivAt_finset_prod (Finset.univ : Finset (Fin n))
      (f := fun i t => B t (σ i) i) (f' := fun i => M (σ i) i) (fun i _ => hB' (σ i) i)
    have hmul := hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
    convert hmul using 1
    by_cases hσ : σ = 1
    · subst hσ
      simp only [↓reduceIte, map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply,
        Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hprod1 : ∏ j ∈ Finset.univ.erase i, B 0 j j = 1 :=
        Finset.prod_eq_one fun j _ => by rw [hB0]; simp
      rw [hprod1, one_mul]
    · simp only [hσ, ↓reduceIte]
      have hsum0 : ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, B 0 (σ j) j) * M (σ i) i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hex : ∃ j : Fin n, j ≠ i ∧ σ j ≠ j := by
          by_cases hsi : σ i = i
          · obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
              by_contra hall; push Not at hall
              exact hσ (Equiv.ext hall)
            exact ⟨j, fun h => hj (h ▸ hsi), hj⟩
          · refine ⟨σ i, hsi, fun h => hsi (σ.injective h)⟩
        obtain ⟨j, hji, hσj⟩ := hex
        have hzero_fac : B 0 (σ j) j = 0 := by rw [hB0]; exact Matrix.one_apply_ne hσj
        have hprod0 : ∏ k ∈ Finset.univ.erase i, B 0 (σ k) k = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hzero_fac
        rw [hprod0, zero_mul]
      rw [hsum0, mul_zero]
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n)))) fun σ _ => hterm σ
  convert hsum using 1
  simp

/-- Helper 1 for `chartDist_deriv_trace_zero`: determinant of the pulled-back Gram matrix is 1. -/
private lemma chartDist_gram_det_one (d : ℕ) (hd : 2 ≤ d) {u0 v : Ed d}
    (hu0 : ‖u0‖ < 1 / 4) (hv : ‖v‖ < 1 / 2)
    (eA : Ed d ≃L[ℝ] Ed d) (heA : eA.toContinuousLinearMap = chartDist d hd u0) :
    Matrix.det (Matrix.of fun i j : Fin d =>
      inner ℝ (fderiv ℝ (eaChart0 d hd) v (eA.symm (EuclideanSpace.single i 1)))
        (fderiv ℝ (eaChart0 d hd) v (eA.symm (EuclideanSpace.single j 1)))) = 1 := by
  let E_inv : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun p k : Fin d => (eA.symm (EuclideanSpace.single k 1)).ofLp p
  let G0 : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun p q : Fin d =>
    inner ℝ (fderiv ℝ (eaChart0 d hd) v (EuclideanSpace.single p 1))
      (fderiv ℝ (eaChart0 d hd) v (EuclideanSpace.single q 1))
  have hexp : ∀ k : Fin d, eA.symm (EuclideanSpace.single k 1) =
      ∑ p : Fin d, E_inv p k • EuclideanSpace.single p 1 := fun k => by
    ext r
    change (EuclideanSpace.proj r) (eA.symm (EuclideanSpace.single k 1)) =
      (EuclideanSpace.proj r) (∑ p : Fin d, E_inv p k • EuclideanSpace.single p 1)
    rw [map_sum, Finset.sum_eq_single r]
    · rw [map_smul, smul_eq_mul]
      change (eA.symm (EuclideanSpace.single k 1)).ofLp r =
        E_inv r k * (EuclideanSpace.single r (1 : ℝ)).ofLp r
      simp [EuclideanSpace.single, E_inv]
    · intro p _ hp
      rw [map_smul, smul_eq_mul]
      change E_inv p k * (EuclideanSpace.single p (1 : ℝ)).ofLp r = 0
      simp [EuclideanSpace.single, Ne.symm hp]
    · intro hr; exact False.elim (hr (Finset.mem_univ _))
  have hG_fac : (Matrix.of fun i j : Fin d =>
      inner ℝ (fderiv ℝ (eaChart0 d hd) v (eA.symm (EuclideanSpace.single i 1)))
        (fderiv ℝ (eaChart0 d hd) v (eA.symm (EuclideanSpace.single j 1)))) =
      E_inv.transpose * G0 * E_inv := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply]
    rw [hexp i, hexp j, map_sum, map_sum]
    simp_rw [map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    dsimp only [G0, Matrix.of_apply]
    ring
  have hdet_E : Matrix.det E_inv = 1 := by
    have hE_det : Matrix.det E_inv = LinearMap.det eA.symm.toLinearMap :=
      (det_eq_matrix_det eA.symm.toContinuousLinearMap).symm
    have h1 : Matrix.det E_inv * LinearMap.det (chartDist d hd u0).toLinearMap = 1 := by
      rw [hE_det, ← heA, ← LinearMap.det_comp]
      have hcomp : eA.symm.toLinearMap.comp eA.toContinuousLinearMap.toLinearMap = LinearMap.id := by
        ext w; simp
      rw [hcomp, LinearMap.det_id]
    rw [chartDist_det_eq_one d hd hu0, mul_one] at h1
    exact h1
  rw [hG_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_E,
    eaChart0_gram_det_eq_one d hd hv]
  ring

/-- Helper 2 for `chartDist_deriv_trace_zero`: tangential-normal Pythagorean split of the Gram matrix. -/
private lemma chartDist_gram_sub_BtB (d : ℕ) (hd : 2 ≤ d) {u0 : Ed d} (hu0 : ‖u0‖ < 1 / 4)
    (eA : Ed d ≃L[ℝ] Ed d) (v : Ed d) (i j : Fin d) :
    let P_tan : Amb d →L[ℝ] Ed d := (-(stdProj d)).comp (householderCLM (e0 d) (eaChart0 d hd u0))
    let Bmat : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r k : Fin d =>
      (P_tan (fderiv ℝ (eaChart0 d hd) v (eA.symm (EuclideanSpace.single k 1)))).ofLp r
    let cvec : Fin d → ℝ := fun k =>
      inner ℝ (fderiv ℝ (eaChart0 d hd) v (eA.symm (EuclideanSpace.single k 1))) (eaChart0 d hd u0)
    inner ℝ (fderiv ℝ (eaChart0 d hd) v (eA.symm (EuclideanSpace.single i 1)))
        (fderiv ℝ (eaChart0 d hd) v (eA.symm (EuclideanSpace.single j 1))) =
      (Bmat.transpose * Bmat) i j + cvec i * cvec j := by
  let hy := eaChart0_mem_ball_half d hd hu0
  let w1 := fderiv ℝ (eaChart0 d hd) v (eA.symm (EuclideanSpace.single i 1))
  let w2 := fderiv ℝ (eaChart0 d hd) v (eA.symm (EuclideanSpace.single j 1))
  let z1 := householderIso (e0 d) hy w1
  let z2 := householderIso (e0 d) hy w2
  have hinner_eq : inner ℝ w1 w2 = inner ℝ z1 z2 :=
    ((householderIso (e0 d) hy).inner_map_map w1 w2).symm
  have h0_c : ∀ k : Fin d,
      (householderIso (e0 d) hy (fderiv ℝ (eaChart0 d hd) v (eA.symm (EuclideanSpace.single k 1)))).ofLp 0 =
      inner ℝ (fderiv ℝ (eaChart0 d hd) v (eA.symm (EuclideanSpace.single k 1))) (eaChart0 d hd u0) := fun k => by
    rw [← inner_e0_eq]
    have hz : householderIso (e0 d) hy (e0 d).1 = eaChart0 d hd u0 := by
      rw [householderIso_apply, householderCLM_z0 (e0 d) hy,
        unitProj_eq_inv_norm (norm_ne_zero_iff.mp (by rw [eaChart0_norm d hd (by linarith)]; norm_num)),
        eaChart0_norm d hd (by linarith), inv_one, one_smul]
    rw [← (householderIso (e0 d) hy).inner_map_map, hz, householderIso_apply, householderIso_apply,
      householderCLM_invol (e0 d) hy]
  have hBtB_ij : ((Matrix.of fun r k : Fin d =>
      (((-(stdProj d)).comp (householderCLM (e0 d) (eaChart0 d hd u0)))
        (fderiv ℝ (eaChart0 d hd) v (eA.symm (EuclideanSpace.single k 1)))).ofLp r).transpose *
      (Matrix.of fun r k : Fin d =>
      (((-(stdProj d)).comp (householderCLM (e0 d) (eaChart0 d hd u0)))
        (fderiv ℝ (eaChart0 d hd) v (eA.symm (EuclideanSpace.single k 1)))).ofLp r)) i j =
      ∑ r : Fin d, z1.ofLp r.succ * z2.ofLp r.succ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, ContinuousLinearMap.comp_apply,
      neg_apply, PiLp.neg_apply]
    change (-(z1.ofLp r.succ)) * (-(z2.ofLp r.succ)) = z1.ofLp r.succ * z2.ofLp r.succ
    ring
  dsimp only
  rw [hBtB_ij]
  change inner ℝ w1 w2 = (∑ r : Fin d, z1.ofLp r.succ * z2.ofLp r.succ) +
    inner ℝ w1 (eaChart0 d hd u0) * inner ℝ w2 (eaChart0 d hd u0)
  rw [hinner_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  simp only [star_trivial]
  rw [h0_c i, h0_c j]
  have hcomm : ∑ r : Fin d, z2.ofLp r.succ * z1.ofLp r.succ =
      ∑ r : Fin d, z1.ofLp r.succ * z2.ofLp r.succ := Finset.sum_congr rfl fun r _ => mul_comm _ _
  rw [hcomm]; ring

/-- Helper 3 for `chartDist_deriv_trace_zero`: derivative of `t ↦ B t i j` at `0`. -/
private lemma chartDist_B_hasDeriv (d : ℕ) (hd : 2 ≤ d) {u0 : Ed d} (hu0 : ‖u0‖ < 1 / 4)
    (eA : Ed d ≃L[ℝ] Ed d) (ξ : Ed d) (i j : Fin d) :
    let P_tan : Amb d →L[ℝ] Ed d := (-(stdProj d)).comp (householderCLM (e0 d) (eaChart0 d hd u0))
    HasDerivAt
      (fun t : ℝ => (P_tan (fderiv ℝ (eaChart0 d hd) (u0 + t • ξ) (eA.symm (EuclideanSpace.single j 1)))).ofLp i)
      ((P_tan (fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0 ξ (eA.symm (EuclideanSpace.single j 1)))).ofLp i) 0 := by
  let P_tan : Amb d →L[ℝ] Ed d := (-(stdProj d)).comp (householderCLM (e0 d) (eaChart0 d hd u0))
  have hfd_at : DifferentiableAt ℝ (fderiv ℝ (eaChart0 d hd)) u0 := by
    have h2 : ContDiffOn ℝ 2 (eaChart0 d hd) (Metric.ball 0 (3 / 4)) :=
      (eaChart0_contDiffOn d hd).of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ (eaChart0 d hd)) (Metric.ball 0 (3 / 4)) :=
      h2.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
    exact (h1.differentiableOn one_ne_zero u0 (by rw [Metric.mem_ball, dist_zero_right]; linarith)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  have hline : HasDerivAt (fun t : ℝ => u0 + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add u0
  have h0eq : u0 + (0 : ℝ) • ξ = u0 := by simp
  have hfd0 := hfd_at.hasFDerivAt
  rw [← h0eq] at hfd0
  have h1 := hfd0.comp_hasDerivAt 0 hline
  rw [h0eq] at h1
  let ev : (Ed d →L[ℝ] Amb d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (P_tan.comp (ContinuousLinearMap.apply ℝ (Amb d) (eA.symm (EuclideanSpace.single j 1))))
  exact ev.hasFDerivAt.comp_hasDerivAt 0 h1

/-- Key area-preservation trace identity: the curvature term in `d(dΦ(u)[w(u)])` has EXACTLY trace 0! -/
theorem chartDist_deriv_trace_zero (d : ℕ) (hd : 2 ≤ d) {u0 : Ed d} (hu0 : ‖u0‖ < 1 / 4)
    (eA : Ed d ≃L[ℝ] Ed d) (heA : eA.toContinuousLinearMap = chartDist d hd u0) (ξ : Ed d) :
    LinearMap.trace ℝ (Ed d)
      ((((-(stdProj d)).comp ((householderCLM (e0 d) (eaChart0 d hd u0)).comp
        (fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0 ξ))).comp
        eA.symm.toContinuousLinearMap).toLinearMap) = 0 := by
  let P_tan : Amb d →L[ℝ] Ed d := (-(stdProj d)).comp (householderCLM (e0 d) (eaChart0 d hd u0))
  let D_op : Ed d →L[ℝ] Ed d :=
    (P_tan.comp (fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0 ξ)).comp eA.symm.toContinuousLinearMap
  let B : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t => Matrix.of fun r k : Fin d =>
    (P_tan (fderiv ℝ (eaChart0 d hd) (u0 + t • ξ) (eA.symm (EuclideanSpace.single k 1)))).ofLp r
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r k : Fin d =>
    (D_op (EuclideanSpace.single k 1)).ofLp r
  let G : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t => Matrix.of fun i j : Fin d =>
    inner ℝ (fderiv ℝ (eaChart0 d hd) (u0 + t • ξ) (eA.symm (EuclideanSpace.single i 1)))
      (fderiv ℝ (eaChart0 d hd) (u0 + t • ξ) (eA.symm (EuclideanSpace.single j 1)))
  let c : ℝ → Fin d → ℝ := fun t i =>
    inner ℝ (fderiv ℝ (eaChart0 d hd) (u0 + t • ξ) (eA.symm (EuclideanSpace.single i 1)))
      (eaChart0 d hd u0)
  have hB0 : B 0 = 1 := by
    ext r k
    simp only [B, Matrix.of_apply, zero_smul, add_zero, Matrix.one_apply]
    have hcd : P_tan (fderiv ℝ (eaChart0 d hd) u0 (eA.symm (EuclideanSpace.single k 1))) =
        EuclideanSpace.single k 1 := by
      change chartDist d hd u0 (eA.symm (EuclideanSpace.single k 1)) = EuclideanSpace.single k 1
      rw [← heA]; exact eA.apply_symm_apply _
    rw [hcd]; simp [EuclideanSpace.single]
  have hB_deriv : ∀ i j : Fin d, HasDerivAt (fun t => B t i j) (M i j) 0 := fun i j =>
    chartDist_B_hasDeriv d hd hu0 eA ξ i j
  have hG_det_one : ∀ᶠ t in 𝓝 (0 : ℝ), Matrix.det (G t) = 1 := by
    have hline_c : Continuous (fun t : ℝ => u0 + t • ξ) :=
      continuous_const.add (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ξ).continuous
    have hopen : IsOpen {t : ℝ | ‖u0 + t • ξ‖ < 1 / 2} :=
      isOpen_lt hline_c.norm continuous_const
    have h0_mem : (0 : ℝ) ∈ {t : ℝ | ‖u0 + t • ξ‖ < 1 / 2} := by
      show ‖u0 + (0 : ℝ) • ξ‖ < 1 / 2
      rw [zero_smul, add_zero]
      exact hu0.trans (by norm_num)
    filter_upwards [hopen.mem_nhds h0_mem] with t ht
    exact chartDist_gram_det_one d hd hu0 ht eA heA
  have hc0 : ∀ i : Fin d, c 0 i = 0 := fun i => by
    dsimp only [c]; rw [zero_smul, add_zero]
    exact eaChart0_fderiv_tangent d hd u0
      (by rw [Metric.mem_ball, dist_zero_right]; exact hu0.trans (by norm_num)) _
  have hc_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun t => c t i) 0 := fun i => by
    have h2 : ContDiffOn ℝ 2 (eaChart0 d hd) (Metric.ball 0 (3 / 4)) :=
      (eaChart0_contDiffOn d hd).of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ (eaChart0 d hd)) (Metric.ball 0 (3 / 4)) :=
      h2.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ (eaChart0 d hd)) u0 :=
      (h1.differentiableOn one_ne_zero u0
        (by rw [Metric.mem_ball, dist_zero_right]; exact hu0.trans (by norm_num))).differentiableAt
        (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hu0.trans (by norm_num)))
    have hline : DifferentiableAt ℝ (fun t : ℝ => u0 + t • ξ) (0 : ℝ) :=
      (differentiableAt_const u0).add ((differentiableAt_id : DifferentiableAt ℝ id (0 : ℝ)).smul_const ξ)
    have h0eq : u0 + (0 : ℝ) • ξ = u0 := by simp
    rw [← h0eq] at hfd_at
    have hcomp := hfd_at.comp (0 : ℝ) hline
    have happ := (ContinuousLinearMap.apply ℝ (Amb d) (eA.symm (EuclideanSpace.single i 1))).differentiableAt.comp 0 hcomp
    exact ((innerSL ℝ (eaChart0 d hd u0)).differentiableAt.comp 0 happ).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [c, real_inner_comm])
  have hG_sub_BtB : ∀ t : ℝ, ∀ i j : Fin d,
      G t i j = ((B t).transpose * B t) i j + c t i * c t j := fun t i j =>
    chartDist_gram_sub_BtB d hd hu0 eA (u0 + t • ξ) i j
  have hBtB_0 : (B 0).transpose * B 0 = 1 := by rw [hB0]; simp
  have hG0 : G 0 = 1 := by
    ext i j; rw [hG_sub_BtB 0 i j, hc0 i, hc0 j, mul_zero, add_zero, hBtB_0]
  have hBtB_deriv : ∀ i j : Fin d,
      HasDerivAt (fun t => ((B t).transpose * B t) i j) ((M.transpose + M) i j) 0 := fun i j => by
    have heq : (fun t => ((B t).transpose * B t) i j) = fun t => ∑ r : Fin d, B t r i * B t r j := by
      funext t; rw [Matrix.mul_apply]; simp [Matrix.transpose_apply]
    rw [heq]
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d))) fun r _ =>
      (hB_deriv r i).fun_mul (hB_deriv r j)
    refine hsum.congr_deriv ?_
    simp only [hB0, Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hs1 : ∑ r : Fin d, M r i * (if r = j then 1 else 0) = M j i := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hs2 : ∑ r : Fin d, (if r = i then 1 else 0) * M r j = M i j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [Finset.sum_add_distrib, hs1, hs2]
  have hG_deriv : ∀ i j : Fin d, HasDerivAt (fun t => G t i j) ((M.transpose + M) i j) 0 := fun i j => by
    have heq : (fun t => G t i j) = fun t => ((B t).transpose * B t) i j + c t i * c t j :=
      funext fun t => hG_sub_BtB t i j
    rw [heq]
    have hc_prod : HasDerivAt (fun t => c t i * c t j) 0 0 := by
      have h := (hc_diff i).hasDerivAt.fun_mul (hc_diff j).hasDerivAt
      rw [hc0 i, hc0 j, mul_zero, zero_mul, add_zero] at h
      exact h
    simpa using (hBtB_deriv i j).fun_add hc_prod
  have hdetG_d1 : HasDerivAt (fun t => Matrix.det (G t)) (Matrix.trace (M.transpose + M)) 0 :=
    hasDerivAt_det_at_one hG0 hG_deriv
  have hdetG_d0 : HasDerivAt (fun t => Matrix.det (G t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hG_det_one
  have htr0 : Matrix.trace (M.transpose + M) = 0 := hdetG_d1.unique hdetG_d0
  rw [Matrix.trace_add, Matrix.trace_transpose] at htr0
  have htrM : Matrix.trace M = 0 := by
    have h2 : (2 : ℝ) * Matrix.trace M = 0 := by rw [two_mul]; exact htr0
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hM_eq : LinearMap.toMatrix b.toBasis b.toBasis D_op.toLinearMap = M := by
    ext r k; exact toMatrix_basisFun_apply D_op r k
  have htr_eq : LinearMap.trace ℝ (Ed d) D_op.toLinearMap = Matrix.trace M := by
    rw [← hM_eq]; exact LinearMap.trace_eq_matrix_trace ℝ b.toBasis D_op.toLinearMap
  change LinearMap.trace ℝ (Ed d) D_op.toLinearMap = 0
  rw [htr_eq, htrM]

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
