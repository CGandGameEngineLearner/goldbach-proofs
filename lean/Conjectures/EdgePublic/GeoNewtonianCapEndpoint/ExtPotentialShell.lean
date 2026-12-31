import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotentialNear

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotential

lemma cd2 {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma norm_itFDeriv_eq_zero_of_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {c w : V} {r : ℝ} (hw : ‖w - c‖ < r) (hf : ∀ z, ‖z - c‖ < r → f z = 0) (k : ℕ) :
    ‖iteratedFDeriv ℝ k f w‖ = 0 := by
  have hev : f =ᶠ[𝓝 w] 0 := by
    filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hw] with z hz; exact hf z hz
  rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev k, norm_zero]


lemma norm_iteratedFDeriv_dirDeriv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : V) (j : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ f y v) x‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
  let ev : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hf' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  change ‖iteratedFDeriv ℝ j (ev ∘ fderiv ℝ f) x‖ ≤ _
  rw [ev.iteratedFDeriv_comp_left hf'.contDiffAt (by simp)]
  refine (ev.norm_compContinuousMultilinearMap_le _).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L => by
    simpa [ev, mul_comm] using L.le_opNorm v) (norm_nonneg _)

lemma norm_iteratedFDeriv_dirDeriv2_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v₁ v₂ : V) (j : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ (fderiv ℝ f) y v₁ v₂) x‖ ≤
      ‖v₁‖ * ‖v₂‖ * ‖iteratedFDeriv ℝ (j + 2) f x‖ := by
  have hf' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hfn : (fun y : V => fderiv ℝ (fderiv ℝ f) y v₁ v₂) = fun y => fderiv ℝ (fun z => fderiv ℝ f z v₂) y v₁ := funext fun y => by
    let ev : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v₂
    exact (congrArg (fun L : V →L[ℝ] ℝ => L v₁) (ev.hasFDerivAt.comp y (hf'.differentiable (by simp) y).hasFDerivAt).fderiv).symm
  rw [hfn]
  have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : V => fderiv ℝ f z v₂) := (ContinuousLinearMap.apply ℝ ℝ v₂).contDiff.comp hf'
  exact (norm_iteratedFDeriv_dirDeriv_le hf1 v₁ j x).trans
    ((mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_dirDeriv_le hf v₂ (j + 1) x) (norm_nonneg v₁)).trans_eq (by ring))

lemma norm_iteratedFDeriv_comp_neg_scale_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {R : ℝ} (hR : 0 < R) (z : V) (j : ℕ) (w : V) :
    ‖iteratedFDeriv ℝ j (fun y : V => g (R • (z - y))) w‖ ≤ R ^ j * ‖iteratedFDeriv ℝ j g (R • (z - w))‖ := by
  let L : V →L[ℝ] V := (-R : ℝ) • ContinuousLinearMap.id ℝ V
  have hL_apply : ∀ y : V, L y + R • z = R • (z - y) := fun y => by
    change (-R : ℝ) • y + R • z = R • (z - y); rw [neg_smul, smul_sub, sub_eq_add_neg, add_comm]
  have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun u : V => g (u + R • z)) := hg.comp (contDiff_id.add contDiff_const)
  rw [show (fun y : V => g (R • (z - y))) = (fun u : V => g (u + R • z)) ∘ L from funext fun y => by simp [hL_apply],
    L.iteratedFDeriv_comp_right hshift w (by simp), iteratedFDeriv_comp_add_right, hL_apply]
  have hL : ‖L‖ ≤ R := ContinuousLinearMap.opNorm_le_bound _ hR.le fun v => by simp [L, norm_smul, abs_of_pos hR]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hL j) (norm_nonneg _)

lemma norm_iteratedFDeriv_comp_eaUnit_scale (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_ch > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R S M : ℝ}, 0 < S → S ≤ R → 0 ≤ M →
      ∀ {H : E d → ℝ} {u : Ed d}, ‖u‖ ≤ R / 2 →
        ContDiffAt ℝ 2 H (eaUnit d hd U (R⁻¹ • u)) →
        (∀ j ≤ 2, ‖iteratedFDeriv ℝ j H (eaUnit d hd U (R⁻¹ • u))‖ ≤ M * (R / S) ^ j) →
        ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun v : Ed d => H (eaUnit d hd U (R⁻¹ • v))) u‖ ≤
          C_ch * M * S ^ (-(k : ℤ)) := by
  obtain ⟨C1, hC1_pos, hbd1⟩ := eaMicro_iteratedFDeriv_bound d hd 1
  obtain ⟨C2, hC2_pos, hbd2⟩ := eaMicro_iteratedFDeriv_bound d hd 2
  let C_ch : ℝ := max 1 (max C1 (C1 ^ 2 + C2))
  refine ⟨C_ch, by positivity, fun U {R S M} hS hSR hM {H u} hu hH_cd hH_bd k hk => ?_⟩
  have hR : 0 < R := lt_of_lt_of_le hS hSR
  let g : Ed d → E d := fun v => eaUnit d hd U (R⁻¹ • v)
  have hg_eq : g = fun v : Ed d => R⁻¹ • eaMicro d hd U R v := funext fun v => by simp [g, eaMicro, inv_smul_smul₀ hR.ne']
  have hmicro_cd : ContDiffAt ℝ 2 (eaMicro d hd U R) u :=
    ((eaMicro_contDiffOn d hd U hR).of_le (by simp)).contDiffAt
      (isOpen_ball.mem_nhds (by rw [mem_ball, dist_zero_right]; linarith))
  have hg_cd : ContDiffAt ℝ 2 g u := by rw [hg_eq]; exact hmicro_cd.const_smul R⁻¹
  have hu_cb : u ∈ closedBall (0 : Ed d) (R / 2) := by rw [mem_closedBall, dist_zero_right]; exact hu
  have hg_d1 : ‖fderiv ℝ g u‖ ≤ C1 * R⁻¹ := by
    rw [← norm_iteratedFDeriv_one, hg_eq, iteratedFDeriv_const_smul_apply' (a := R⁻¹) (hmicro_cd.of_le (by norm_num)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have hb := hbd1 U hR u hu_cb; simp only [Nat.cast_one, sub_self, zpow_zero, mul_one] at hb
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hR.le)
  have hg_d2 : ‖fderiv ℝ (fderiv ℝ g) u‖ ≤ C2 * R⁻¹ ^ 2 := by
    rw [norm_fderiv_fderiv_eq, hg_eq, iteratedFDeriv_const_smul_apply' (a := R⁻¹) hmicro_cd,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have hb := hbd2 U hR u hu_cb
    rw [show (1 - ((2 : ℕ) : ℤ)) = -(1 : ℤ) by norm_num, zpow_neg, zpow_one] at hb
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hR.le)).trans_eq (by ring)
  have hH_cd' : ContDiffAt ℝ 2 H (g u) := hH_cd
  have h1H : ‖fderiv ℝ H (g u)‖ ≤ M * (R / S) := by simpa [norm_iteratedFDeriv_one, pow_one] using hH_bd 1 (by omega)
  have hk_c : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_c with rfl | rfl | rfl
  · simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    have h0 := hH_bd 0 (by omega); simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h0
    nlinarith [le_max_left (1 : ℝ) (max C1 (C1 ^ 2 + C2))]
  · rw [norm_iteratedFDeriv_one]; change ‖fderiv ℝ (H ∘ g) u‖ ≤ _
    rw [((hH_cd'.differentiableAt (by norm_num)).hasFDerivAt.comp u (hg_cd.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    calc _ ≤ (M * (R / S)) * (C1 * R⁻¹) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h1H hg_d1 (norm_nonneg _) (by positivity))
      _ = C1 * M * S ^ (-(1 : ℤ)) := by rw [zpow_neg, zpow_one]; field_simp [hR.ne', hS.ne']
      _ ≤ C_ch * M * S ^ (-(1 : ℤ)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hM) (zpow_nonneg hS.le _)
  · have h2H : ‖fderiv ℝ (fderiv ℝ H) (g u)‖ ≤ M * (R / S) ^ 2 := by simpa [norm_fderiv_fderiv_eq] using hH_bd 2 (by omega)
    have h2 := norm_iteratedFDeriv_comp_two_le (H := H) (g := g) hH_cd' hg_cd h1H h2H hg_d1 hg_d2
      (by positivity) (by positivity) (by positivity) (by positivity)
    have hSR_inv : (S * R)⁻¹ ≤ S ^ (-(2 : ℤ)) := by rw [zpow_neg, zpow_two]; exact inv_anti₀ (mul_pos hS hS) (by nlinarith)
    have ht1 : M * (R / S) * (C2 * R⁻¹ ^ 2) ≤ C2 * M * S ^ (-(2 : ℤ)) := by
      rw [show M * (R / S) * (C2 * R⁻¹ ^ 2) = C2 * M * (S * R)⁻¹ by field_simp [hR.ne', hS.ne']]
      exact mul_le_mul_of_nonneg_left hSR_inv (by positivity)
    have ht2 : M * (R / S) ^ 2 * (C1 * R⁻¹) ^ 2 = C1 ^ 2 * M * S ^ (-(2 : ℤ)) := by rw [zpow_neg, zpow_two]; field_simp [hR.ne', hS.ne']
    change ‖iteratedFDeriv ℝ 2 (H ∘ g) u‖ ≤ _
    calc ‖iteratedFDeriv ℝ 2 (H ∘ g) u‖ ≤ (C1 ^ 2 + C2) * (M * S ^ (-(2 : ℤ))) := by linarith
      _ ≤ C_ch * (M * S ^ (-(2 : ℤ))) := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (mul_nonneg hM (zpow_nonneg hS.le _))
      _ = _ := by ring

private lemma integral_sphere_param_hasFDerivAt {d : ℕ} {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (μ : Measure (Sphere d)) [IsFiniteMeasure μ]
    {F : E d → Sphere d → B} {F' : E d → Sphere d → (E d →L[ℝ] B)}
    (hF_cont : Continuous (fun p : E d × Sphere d => F p.1 p.2))
    (hF'_cont : Continuous (fun p : E d × Sphere d => F' p.1 p.2))
    (hdiff : ∀ y : E d, ∀ ζ : Sphere d, HasFDerivAt (fun z => F z ζ) (F' y ζ) y) (y : E d) :
    HasFDerivAt (fun z : E d => ∫ ζ, F z ζ ∂μ) (∫ ζ, F' y ζ ∂μ) y := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall y 1).prod isCompact_univ).exists_bound_of_continuousOn hF'_cont.continuousOn
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y zero_lt_one)
    (Eventually.of_forall fun z => (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun ζ z hz => hM (z, ζ) ⟨ball_subset_closedBall hz, mem_univ ζ⟩)
    (integrable_const M) (Eventually.of_forall fun ζ z _ => hdiff z ζ)

private lemma integral_sphere_param_continuous {d : ℕ} {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (μ : Measure (Sphere d)) [IsFiniteMeasure μ]
    {F : E d → Sphere d → B} (hF_cont : Continuous (fun p : E d × Sphere d => F p.1 p.2)) :
    Continuous (fun y : E d => ∫ ζ, F y ζ ∂μ) := continuous_iff_continuousAt.mpr fun y => by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall y 1).prod isCompact_univ).exists_bound_of_continuousOn hF_cont.continuousOn
  refine continuousAt_of_dominated
    (Eventually.of_forall fun z => (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrable_const M)
    (Eventually.of_forall fun ζ => (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [ball_mem_nhds y zero_lt_one] with z hz
  exact Eventually.of_forall fun ζ => hM (z, ζ) ⟨ball_subset_closedBall hz, mem_univ ζ⟩

private lemma potOnSphVec_fderiv1 {d N : ℕ} (x : Fin N → Sphere d)
    (A : Set (Sphere d)) {K : E d → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K) :
    ContDiff ℝ 2 (potOnSphVec d N x A K) ∧
    (∀ y v : E d, fderiv ℝ (potOnSphVec d N x A K) y v =
      R_scale d N * potOnSphVec d N x A (fun w => fderiv ℝ K w v) y) := by
  let R := R_scale d N; let μ : Measure (Sphere d) := (σ d).restrict A
  have hμ_fin : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let F : E d → Sphere d → ℝ := fun y ζ => K (R • (y - ζ.1))
  let F' : E d → Sphere d → (E d →L[ℝ] ℝ) := fun y ζ => R • fderiv ℝ K (R • (y - ζ.1))
  let F'' : E d → Sphere d → (E d →L[ℝ] E d →L[ℝ] ℝ) := fun y ζ => R ^ 2 • fderiv ℝ (fderiv ℝ K) (R • (y - ζ.1))
  have hK' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ K) := hK.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hdiff1 : ∀ y ζ, HasFDerivAt (fun z => F z ζ) (F' y ζ) y := fun y ζ =>
    (((hK.differentiable (by simp) _).hasFDerivAt).comp y (((hasFDerivAt_id y).sub_const ζ.1).const_smul R)).congr_fderiv (by ext v; simp [F'])
  have hdiff2 : ∀ y ζ, HasFDerivAt (fun z => F' z ζ) (F'' y ζ) y := fun y ζ =>
    ((((hK'.differentiable (by simp) _).hasFDerivAt).comp y (((hasFDerivAt_id y).sub_const ζ.1).const_smul R)).const_smul R).congr_fderiv (by ext v₁ v₂; simp [F'', sq, mul_assoc])
  have harg : Continuous (fun p : E d × Sphere d => R • (p.1 - p.2.1)) := (continuous_fst.sub (continuous_subtype_val.comp continuous_snd)).const_smul R
  have hF_c : Continuous (fun p : E d × Sphere d => F p.1 p.2) := hK.continuous.comp harg
  have hF'_c : Continuous (fun p : E d × Sphere d => F' p.1 p.2) := ((hK.continuous_fderiv (by simp)).comp harg).const_smul R
  have hF''_c : Continuous (fun p : E d × Sphere d => F'' p.1 p.2) := ((hK'.continuous_fderiv (by simp)).comp harg).const_smul (R ^ 2)
  have hI1 := integral_sphere_param_hasFDerivAt μ hF_c hF'_c hdiff1
  have hI2 := integral_sphere_param_hasFDerivAt μ hF'_c hF''_c hdiff2
  have hI_cd : ContDiff ℝ 2 (fun z : E d => ∫ ζ, F z ζ ∂μ) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun y => (hI1 y).differentiableAt, fun h => absurd h (by decide), ?_⟩
    rw [show fderiv ℝ (fun z => ∫ ζ, F z ζ ∂μ) = fun y => ∫ ζ, F' y ζ ∂μ from funext fun y => (hI1 y).fderiv,
      show (↑(1 : ℕ∞) : WithTop ℕ∞) = 1 from rfl, contDiff_one_iff_fderiv]
    exact ⟨fun y => (hI2 y).differentiableAt,
      by rw [show fderiv ℝ (fun z => ∫ ζ, F' z ζ ∂μ) = fun y => ∫ ζ, F'' y ζ ∂μ from funext fun y => (hI2 y).fderiv]
         exact integral_sphere_param_continuous μ hF''_c⟩
  classical
  let S := Finset.univ.filter (fun j : Fin N => x j ∈ A)
  have hsum_cd : ContDiff ℝ 2 (fun z : E d => ∑ j ∈ S, F z (x j)) :=
    ContDiff.sum fun j _ => (cd2 hK).comp ((contDiff_id.sub contDiff_const).const_smul R)
  have hpot_eq : potOnSphVec d N x A K = fun z => (∑ j ∈ S, F z (x j)) - (N : ℝ) * ∫ ζ, F z ζ ∂μ :=
    funext fun z => by unfold potOnSphVec; dsimp [S, F, μ]
  have hfd_pot : ∀ y, fderiv ℝ (potOnSphVec d N x A K) y = (∑ j ∈ S, F' y (x j)) - (N : ℝ) • ∫ ζ, F' y ζ ∂μ := fun y => by
    rw [hpot_eq]; exact ((HasFDerivAt.fun_sum fun j _ => hdiff1 y (x j)).sub ((hI1 y).const_mul (N : ℝ))).fderiv
  refine ⟨by rw [hpot_eq]; exact hsum_cd.sub (contDiff_const.mul hI_cd), fun y v => ?_⟩
  rw [hfd_pot y]; simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul]
  have hint_F' : Integrable (fun ζ : Sphere d => F' y ζ) μ :=
    (hF'_c.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ContinuousLinearMap.integral_apply hint_F' v]
  simp only [F', smul_apply, smul_eq_mul, ← Finset.mul_sum, integral_const_mul]
  unfold potOnSphVec; dsimp [S, μ, R]
  have hsf : (∑ j ∈ Finset.univ.filter (fun j : Fin N => x j ∈ A), fderiv ℝ K (R_scale d N • (y - (x j).1)) v) =
      ∑ j ∈ (letI := Classical.decPred (fun j : Fin N => x j ∈ A); Finset.univ.filter (fun j => x j ∈ A)),
        fderiv ℝ K (R_scale d N • (y - (x j).1)) v := Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  rw [hsf]; ring

lemma potOnSphVec_derivs {d N : ℕ} (_hN : 1 ≤ N) (x : Fin N → Sphere d)
    (A : Set (Sphere d)) {K : E d → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K) :
    let R := R_scale d N
    ContDiff ℝ 2 (potOnSphVec d N x A K) ∧
    (∀ y v : E d, fderiv ℝ (potOnSphVec d N x A K) y v =
      R * potOnSphVec d N x A (fun w => fderiv ℝ K w v) y) ∧
    (∀ y v₁ v₂ : E d, fderiv ℝ (fderiv ℝ (potOnSphVec d N x A K)) y v₁ v₂ =
      R ^ 2 * potOnSphVec d N x A (fun w => fderiv ℝ (fderiv ℝ K) w v₁ v₂) y) := by
  intro R; obtain ⟨hP_cd, hP_fd1⟩ := potOnSphVec_fderiv1 x A hK
  refine ⟨hP_cd, hP_fd1, fun y v₁ v₂ => ?_⟩
  let ev₂ : (E d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v₂
  have hK' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ K) := hK.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hKv₂ : ContDiff ℝ (⊤ : ℕ∞) (fun w => fderiv ℝ K w v₂) := ev₂.contDiff.comp hK'
  obtain ⟨hPv₂_cd, hPv₂_fd1⟩ := potOnSphVec_fderiv1 x A hKv₂
  have hfn : (fun z => fderiv ℝ (potOnSphVec d N x A K) z v₂) =
      fun z => R * potOnSphVec d N x A (fun w => fderiv ℝ K w v₂) z := funext fun z => hP_fd1 z v₂
  have h1 : fderiv ℝ (fderiv ℝ (potOnSphVec d N x A K)) y v₁ v₂ =
      fderiv ℝ (fun z => fderiv ℝ (potOnSphVec d N x A K) z v₂) y v₁ :=
    (congrArg (fun L : E d →L[ℝ] ℝ => L v₁)
      (ev₂.hasFDerivAt.comp y ((hP_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y).hasFDerivAt).fderiv).symm
  have h2 : ∀ w, fderiv ℝ (fun z => fderiv ℝ K z v₂) w v₁ = fderiv ℝ (fderiv ℝ K) w v₁ v₂ := fun w =>
    congrArg (fun L : E d →L[ℝ] ℝ => L v₁) (ev₂.hasFDerivAt.comp w (hK'.differentiable (by simp) w).hasFDerivAt).fderiv
  rw [h1, hfn, fderiv_const_mul (hPv₂_cd.differentiable (by norm_num) y),
    smul_apply, smul_eq_mul, hPv₂_fd1 y v₁]
  simp_rw [h2]; dsimp [R]; ring


lemma radCut_rescale_le {m : ℕ} {z0 : Ed m} {r t C_ψ : ℝ}
    (_hr : 0 < r) (ht : 0 < t) (hC : 0 ≤ C_ψ) {c : ℝ} (hc_pos : 0 < c) (hc_le : c * t ≤ r)
    (hbd : ∀ k ≤ 2, ∀ w, ‖iteratedFDeriv ℝ k (radCut z0 r) w‖ ≤ C_ψ * r ^ (-(k : ℤ)))
    {k : ℕ} (hk : k ≤ 2) (w : Ed m) :
    ‖iteratedFDeriv ℝ k (radCut z0 r) w‖ ≤ (C_ψ * max 1 (c⁻¹ ^ 2)) * t ^ (-(k : ℤ)) := by
  have hinv : r ^ (-(k : ℤ)) ≤ max 1 (c⁻¹ ^ 2) * t ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have h1 := inv_anti₀ (pow_pos (mul_pos hc_pos ht) k) (pow_le_pow_left₀ (by positivity) hc_le k)
    rw [mul_pow, mul_inv, show (c ^ k)⁻¹ = c⁻¹ ^ k from (inv_pow c k).symm] at h1
    have hck : c⁻¹ ^ k ≤ max 1 (c⁻¹ ^ 2) := by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp
      · rw [pow_one]; rcases le_or_gt c⁻¹ 1 with h | h
        · exact h.trans (le_max_left _ _)
        · exact (by nlinarith : c⁻¹ ≤ c⁻¹ ^ 2).trans (le_max_right _ _)
      · exact le_max_right _ _
    exact h1.trans (mul_le_mul_of_nonneg_right hck (by positivity))
  exact (hbd k hk w).trans (by
    calc C_ψ * r ^ (-(k : ℤ)) ≤ C_ψ * (max 1 (c⁻¹ ^ 2) * t ^ (-(k : ℤ))) := mul_le_mul_of_nonneg_left hinv hC
      _ = _ := by ring)

lemma radCut_one_sub_bd {m : ℕ} {z0 : Ed m} {r t C_ψ : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hC1 : 1 ≤ C_ψ) {c : ℝ} (hc_pos : 0 < c) (hc_le : c * t ≤ r)
    (h01 : ∀ w, 0 ≤ radCut z0 r w ∧ radCut z0 r w ≤ 1) (hcd : ContDiff ℝ (⊤ : ℕ∞) (radCut z0 r))
    (hbd : ∀ k ≤ 2, ∀ w, ‖iteratedFDeriv ℝ k (radCut z0 r) w‖ ≤ C_ψ * r ^ (-(k : ℤ)))
    {k : ℕ} (hk : k ≤ 2) (w : Ed m) :
    ‖iteratedFDeriv ℝ k (fun u => 1 - radCut z0 r u) w‖ ≤ ((1 + C_ψ) * max 1 (c⁻¹ ^ 2)) * t ^ (-(k : ℤ)) := by
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (by linarith [(h01 w).2])]
    simp only [CharP.cast_eq_zero, neg_zero, zpow_zero, mul_one]
    nlinarith [(h01 w).1, le_max_left (1 : ℝ) (c⁻¹ ^ 2)]
  | succ k' =>
    have hsub : iteratedFDeriv ℝ (k' + 1) (fun u => 1 - radCut z0 r u) w = -iteratedFDeriv ℝ (k' + 1) (radCut z0 r) w := by
      rw [show (fun u => 1 - radCut z0 r u) = (fun _ => (1 : ℝ)) - radCut z0 r from rfl,
        iteratedFDeriv_sub_apply contDiffAt_const (hcd.contDiffAt.of_le (by simp)),
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, zero_sub]
    rw [hsub, norm_neg]
    exact (radCut_rescale_le hr ht (by linarith) hc_pos hc_le hbd hk w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (zpow_nonneg ht.le _))

private lemma radCut_diff_bd {m : ℕ} {z0 : Ed m} {r C_ψ : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C_ψ)
    (hcd1 : ContDiff ℝ (⊤ : ℕ∞) (radCut z0 (2 * r))) (hcd0 : ContDiff ℝ (⊤ : ℕ∞) (radCut z0 r))
    (hbd1 : ∀ k ≤ 2, ∀ w, ‖iteratedFDeriv ℝ k (radCut z0 (2 * r)) w‖ ≤ C_ψ * (2 * r) ^ (-(k : ℤ)))
    (hbd0 : ∀ k ≤ 2, ∀ w, ‖iteratedFDeriv ℝ k (radCut z0 r) w‖ ≤ C_ψ * r ^ (-(k : ℤ)))
    {k : ℕ} (hk : k ≤ 2) (w : Ed m) :
    ‖iteratedFDeriv ℝ k (fun u => radCut z0 (2 * r) u - radCut z0 r u) w‖ ≤ (32 * C_ψ) * (4 * r) ^ (-(k : ℤ)) := by
  have hsub : iteratedFDeriv ℝ k (fun u => radCut z0 (2 * r) u - radCut z0 r u) w =
      iteratedFDeriv ℝ k (radCut z0 (2 * r)) w - iteratedFDeriv ℝ k (radCut z0 r) w :=
    iteratedFDeriv_sub_apply (hcd1.contDiffAt.of_le (by simp)) (hcd0.contDiffAt.of_le (by simp))
  have ha1 := radCut_rescale_le (by positivity : 0 < 2 * r) (by positivity : 0 < 4 * r) hC (c := 1 / 2) (by norm_num) (by linarith) hbd1 hk w
  have ha2 := radCut_rescale_le hr (by positivity : 0 < 4 * r) hC (c := 1 / 4) (by norm_num) (by linarith) hbd0 hk w
  have hm1 : max (1 : ℝ) (((1 / 2 : ℝ)⁻¹) ^ 2) ≤ 16 := by norm_num
  have hm2 : max (1 : ℝ) (((1 / 4 : ℝ)⁻¹) ^ 2) = 16 := by norm_num
  rw [hsub]; exact (norm_sub_le _ _).trans (by nlinarith [mul_nonneg hC (zpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * r) (-(k : ℤ)))])

private lemma annulus_p0_abs {p : ℕ} {c C_pd xmin : ℝ} (hc : 0 < c) (hC : 0 < C_pd) (hxmin : 0 ≤ xmin)
    (hpd : ∀ t ≥ 0, t ^ p * exp (-(c / 2) * t ^ 2) ≤ C_pd) :
    (2 * max 1 xmin) ^ p * exp (-c * xmin ^ 2) ≤
      (2 : ℝ) ^ p * (1 + C_pd) * exp (-(c / 4) * xmin ^ 2) := by
  rw [mul_pow, mul_assoc ((2 : ℝ) ^ p), mul_assoc ((2 : ℝ) ^ p)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p)
  rcases le_or_gt xmin 1 with hle | hgt
  · rw [max_eq_left hle, one_pow, one_mul]
    have he : exp (-c * xmin ^ 2) ≤ exp (-(c / 4) * xmin ^ 2) := exp_le_exp.mpr (by nlinarith [sq_nonneg xmin])
    nlinarith [exp_pos (-(c / 4) * xmin ^ 2)]
  · rw [max_eq_right hgt.le]
    have hsp : exp (-c * xmin ^ 2) = exp (-(c / 2) * xmin ^ 2) * exp (-(c / 2) * xmin ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have he2 : exp (-(c / 2) * xmin ^ 2) ≤ exp (-(c / 4) * xmin ^ 2) := exp_le_exp.mpr (by nlinarith [sq_nonneg xmin])
    rw [hsp, ← mul_assoc]
    exact (mul_le_mul (hpd xmin hxmin) he2 (exp_pos _).le hC.le).trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)

private lemma annulus_m_abs {p m : ℕ} {c C_pd xmin x0 : ℝ} (hc : 0 < c) (hC : 0 < C_pd)
    (hxmin : 0 ≤ xmin) (hx0_1 : 1 ≤ x0) (hx0_min : xmin ≤ x0)
    (hpd : ∀ t ≥ 0, t ^ p * exp (-(c / 2) * t ^ 2) ≤ C_pd) :
    (4 * ((2 : ℝ) ^ m * x0)) ^ p * exp (-c * ((2 : ℝ) ^ m * x0) ^ 2) ≤
      (4 : ℝ) ^ p * C_pd * exp (-(c / 4) * xmin ^ 2) * exp (-(c / 4) * (4 : ℝ) ^ m) := by
  set x := (2 : ℝ) ^ m * x0
  rw [mul_pow, mul_assoc ((4 : ℝ) ^ p), mul_assoc ((4 : ℝ) ^ p), mul_assoc ((4 : ℝ) ^ p)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ p)
  have hx_ge_min : xmin ≤ x := hx0_min.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)))
  have hx_ge_2m : (2 : ℝ) ^ m ≤ x := le_mul_of_one_le_right (by positivity) hx0_1
  have hsp : exp (-c * x ^ 2) =
      exp (-(c / 2) * x ^ 2) * exp (-(c / 4) * x ^ 2) * exp (-(c / 4) * x ^ 2) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have he1 : exp (-(c / 4) * x ^ 2) ≤ exp (-(c / 4) * xmin ^ 2) :=
    exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ hxmin hx_ge_min 2])
  have he2 : exp (-(c / 4) * x ^ 2) ≤ exp (-(c / 4) * (4 : ℝ) ^ m) := by
    have h4m : (4 : ℝ) ^ m ≤ x ^ 2 := by
      rw [show (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact pow_le_pow_left₀ (by positivity) hx_ge_2m 2
    exact exp_le_exp.mpr (by nlinarith)
  rw [hsp, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul (mul_le_mul (hpd x (by positivity)) he1 (exp_pos _).le hC.le) he2 (exp_pos _).le (by positivity)

private lemma annulus_rem_abs {p : ℕ} {c lam C_pd2 xmin xtop xbig : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hC : 0 < C_pd2) (hxmin : 0 ≤ xmin) (hxbig : 0 ≤ xbig)
    (hmin_top : xmin ≤ xtop) (hlam_top : lam * xbig ≤ xtop)
    (hpd2 : ∀ t ≥ 0, t ^ p * exp (-(c * lam ^ 2 / 2) * t ^ 2) ≤ C_pd2) :
    xbig ^ p * exp (-c * xtop ^ 2) ≤ C_pd2 * exp (-(c / 4) * xmin ^ 2) := by
  have hsp : exp (-c * xtop ^ 2) = exp (-(c / 2) * xtop ^ 2) * exp (-(c / 2) * xtop ^ 2) := by
    rw [← exp_add]; congr 1; ring
  have he1 : exp (-(c / 2) * xtop ^ 2) ≤ exp (-(c * lam ^ 2 / 2) * xbig ^ 2) :=
    exp_le_exp.mpr (by have hsq := pow_le_pow_left₀ (mul_nonneg hlam.le hxbig) hlam_top 2; rw [mul_pow] at hsq; nlinarith)
  have he2 : exp (-(c / 2) * xtop ^ 2) ≤ exp (-(c / 4) * xmin ^ 2) :=
    exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ hxmin hmin_top 2, sq_nonneg xmin])
  rw [hsp, ← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left he1 (by positivity)).trans (hpd2 xbig hxbig)) he2 (exp_pos _).le hC.le

lemma potOnSphVec_kernel_fderiv_bound {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → Sphere d) (A : Set (Sphere d)) {K : E d → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K)
    {T M_k C_op : ℝ} (hT : 0 < T) (hMk : 0 ≤ M_k) (hCop : 0 ≤ C_op)
    {wt : E d → ℝ} (_hwt_nn : ∀ z, 0 ≤ wt z)
    (hK_bd : ∀ j ≤ 4, ∀ z : E d, ‖iteratedFDeriv ℝ j K z‖ ≤ M_k * T ^ (-((d : ℝ) - 1) - (j : ℝ)) * wt z)
    {y : E d}
    (hpot : ∀ {G : E d → ℝ} {M_G : ℝ}, ContDiff ℝ (⊤ : ℕ∞) G → 0 ≤ M_G →
      (∀ m ≤ 2, ∀ z : E d, ‖iteratedFDeriv ℝ m G z‖ ≤ M_G * T ^ (-(m : ℤ)) * wt z) →
      |potOnSphVec d N x A G y| ≤ C_op * M_G * T ^ (d - 1)) :
    ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (potOnSphVec d N x A K) y‖ ≤ C_op * M_k * (R_scale d N / T) ^ k := by
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  obtain ⟨_, hfd1, hfd2⟩ := potOnSphVec_derivs hN x A hK
  have hpow_T : ∀ (k m : ℕ), T ^ (-((d : ℝ) - 1) - ((m + k : ℕ) : ℝ)) =
      T ^ (-((d : ℝ) - 1) - (k : ℝ)) * T ^ (-(m : ℤ)) := fun k m => by
    rw [show -((d : ℝ) - 1) - ((m + k : ℕ) : ℝ) = (-((d : ℝ) - 1) - (k : ℝ)) + (-(m : ℝ)) by push_cast; ring,
      rpow_add hT, rpow_neg hT.le, rpow_natCast, zpow_neg, zpow_natCast]
  have hcan : ∀ k : ℕ, R ^ k * (T ^ (-((d : ℝ) - 1) - (k : ℝ)) * T ^ (d - 1)) = (R / T) ^ k := fun k => by
    rw [div_pow, show -((d : ℝ) - 1) - (k : ℝ) = -((d : ℝ) - 1) + (-(k : ℝ)) by ring, rpow_add hT,
      show T ^ (-(k : ℝ)) = (T ^ k)⁻¹ by rw [rpow_neg hT.le, rpow_natCast],
      show T ^ (d - 1) = T ^ ((d : ℝ) - 1) by rw [← rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
      mul_assoc, mul_left_comm (T ^ (-((d : ℝ) - 1))), ← rpow_add hT, neg_add_cancel, rpow_zero, mul_one]
    field_simp [(pow_pos hT k).ne']
  intro k hk; have hk_c : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_c with rfl | rfl | rfl
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one]
    have h0 := hpot hK (by positivity : 0 ≤ M_k * T ^ (-((d : ℝ) - 1) - (0 : ℕ))) fun m hm z =>
      (hK_bd m (by omega) z).trans_eq (by have h1 := hpow_T 0 m; simp only [add_zero, Nat.cast_zero] at h1; rw [h1]; ring)
    have hc0 := hcan 0; simp only [pow_zero, one_mul, Nat.cast_zero] at hc0
    exact h0.trans_eq (by rw [show C_op * (M_k * T ^ (-((d : ℝ) - 1) - (0 : ℕ))) * T ^ (d - 1) =
      C_op * M_k * (T ^ (-((d : ℝ) - 1) - (0 : ℝ)) * T ^ (d - 1)) by simp; ring, hc0, mul_one])
  · rw [norm_iteratedFDeriv_one, pow_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [hfd1 y v, Real.norm_eq_abs, abs_mul, abs_of_pos hR]
    have hK' : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ K z v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hK.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have h1 := hpot hK' (by positivity : 0 ≤ M_k * ‖v‖ * T ^ (-((d : ℝ) - 1) - (1 : ℕ))) fun m hm z =>
      (norm_iteratedFDeriv_dirDeriv_le hK v m z).trans
        ((mul_le_mul_of_nonneg_left (hK_bd (m + 1) (by omega) z) (norm_nonneg v)).trans_eq (by rw [hpow_T 1 m]; ring))
    have hc1 := hcan 1; simp only [pow_one, Nat.cast_one] at hc1
    calc R * |potOnSphVec d N x A _ y|
        ≤ R * (C_op * (M_k * ‖v‖ * T ^ (-((d : ℝ) - 1) - (1 : ℕ))) * T ^ (d - 1)) := mul_le_mul_of_nonneg_left h1 hR.le
      _ = C_op * M_k * (R * (T ^ (-((d : ℝ) - 1) - (1 : ℝ)) * T ^ (d - 1))) * ‖v‖ := by simp; ring
      _ = C_op * M_k * (R / T) * ‖v‖ := by rw [hc1]
  · rw [← norm_fderiv_fderiv_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₁ =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₂ => ?_
    rw [hfd2 y v₁ v₂, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hR)]
    have hK'' : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ (fderiv ℝ K) z v₁ v₂) :=
      (((hK.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).clm_apply contDiff_const
    have h2 := hpot hK'' (by positivity : 0 ≤ M_k * ‖v₁‖ * ‖v₂‖ * T ^ (-((d : ℝ) - 1) - (2 : ℕ))) fun m hm z =>
      (norm_iteratedFDeriv_dirDeriv2_le hK v₁ v₂ m z).trans
        ((mul_le_mul_of_nonneg_left (hK_bd (m + 2) (by omega) z) (by positivity)).trans_eq (by rw [hpow_T 2 m]; ring))
    have hc2 := hcan 2; simp only [Nat.cast_ofNat] at hc2
    calc R ^ 2 * |potOnSphVec d N x A _ y|
        ≤ R ^ 2 * (C_op * (M_k * ‖v₁‖ * ‖v₂‖ * T ^ (-((d : ℝ) - 1) - (2 : ℕ))) * T ^ (d - 1)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg R)
      _ = C_op * M_k * (R ^ 2 * (T ^ (-((d : ℝ) - 1) - (2 : ℝ)) * T ^ (d - 1))) * ‖v₁‖ * ‖v₂‖ := by simp; ring
      _ = C_op * M_k * (R / T) ^ 2 * ‖v₁‖ * ‖v₂‖ := by rw [hc2]


def sphSigned (d N : ℕ) (x : Fin N → Sphere d) (g : E d → ℝ) : ℝ :=
  (∑ j : Fin N, g (x j).1) - (N : ℝ) * ∫ ζ : Sphere d, g ζ.1 ∂(σ d)

lemma sphSigned_zero (d N : ℕ) (x : Fin N → Sphere d) : sphSigned d N x (fun _ => 0) = 0 := by simp [sphSigned]

lemma sphSigned_congr_sphere {d N : ℕ} {x : Fin N → Sphere d} {g₁ g₂ : E d → ℝ}
    (h : ∀ ζ : Sphere d, g₁ ζ.1 = g₂ ζ.1) : sphSigned d N x g₁ = sphSigned d N x g₂ := by
  unfold sphSigned; congr 1
  · exact Finset.sum_congr rfl fun j _ => h (x j)
  · congr 1; exact integral_congr_ae (Eventually.of_forall h)

lemma sphSigned_add {d N : ℕ} {x : Fin N → Sphere d} {g₁ g₂ : E d → ℝ}
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) :
    sphSigned d N x (fun w => g₁ w + g₂ w) = sphSigned d N x g₁ + sphSigned d N x g₂ := by
  unfold sphSigned; dsimp only
  have hi1 : Integrable (fun ζ : Sphere d => g₁ ζ.1) (σ d) :=
    (h₁.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun ζ : Sphere d => g₂ ζ.1) (σ d) :=
    (h₂.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Finset.sum_add_distrib, integral_add hi1 hi2]; ring

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun w => ∑ i ∈ s, g i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma sphSigned_finset_sum {ι : Type*} {d N : ℕ} {x : Fin N → Sphere d} (s : Finset ι)
    {g : ι → E d → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    sphSigned d N x (fun w => ∑ i ∈ s, g i w) = ∑ i ∈ s, sphSigned d N x (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sphSigned]
  | insert a s ha ih =>
    have hsum_c := continuous_sum_finset s fun i hi => hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [sphSigned_add (hg a (Finset.mem_insert_self a s)) hsum_c, ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

lemma potOnSphVec_univ_eq_sphSigned (d N : ℕ) (x : Fin N → Sphere d) (K : E d → ℝ) (y : E d) :
    potOnSphVec d N x univ K y = sphSigned d N x (fun w => K (R_scale d N • (y - w))) := by
  simp [potOnSphVec, sphSigned]

lemma potOnSphVec_compl_eq_sub {d N : ℕ} (x : Fin N → Sphere d) {A : Set (Sphere d)}
    (hAm : MeasurableSet A) {K : E d → ℝ} (hK : Continuous K) (y : E d) :
    potOnSphVec d N x Aᶜ K y = potOnSphVec d N x univ K y - potOnSphVec d N x A K y := by
  classical
  let f : Fin N → ℝ := fun j => K (R_scale d N • (y - (x j).1))
  have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N)) (fun j => x j ∈ A) f
  have hsc : (∑ j ∈ (letI := Classical.decPred (fun j : Fin N => x j ∈ Aᶜ); Finset.univ.filter (fun j => x j ∈ Aᶜ)), f j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬ x j ∈ A), f j := Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hsa : (∑ j ∈ (letI := Classical.decPred (fun j : Fin N => x j ∈ A); Finset.univ.filter (fun j => x j ∈ A)), f j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => x j ∈ A), f j := Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hsu : (∑ j ∈ (letI := Classical.decPred (fun j : Fin N => x j ∈ (univ : Set (Sphere d)));
      Finset.univ.filter (fun j => x j ∈ (univ : Set (Sphere d)))), f j) = ∑ j : Fin N, f j :=
    Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hc : Continuous (fun ζ : Sphere d => K (R_scale d N • (y - ζ.1))) := by fun_prop
  have hint : Integrable (fun ζ : Sphere d => K (R_scale d N • (y - ζ.1))) (σ d) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_sp := setIntegral_union (disjoint_compl_right : Disjoint A Aᶜ) hAm.compl hint.integrableOn hint.integrableOn
  rw [Set.union_compl_self, setIntegral_univ] at hi_sp
  unfold potOnSphVec; change _ - _ = _ - _ - (_ - _)
  rw [hsc, hsa, hsu, setIntegral_univ, hi_sp]; linarith

lemma potOnSphVec_eaMicroSph_eq_eucSigned {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (U : E d ≃ₗᵢ[ℝ] E d) (x : Fin N → Sphere d) {S : Set (Ed d)}
    (hSm : MeasurableSet S) (hS : S ⊆ ball 0 (R_scale d N / 4))
    {K : E d → ℝ} (hK : Continuous K) (y : E d) :
    potOnSphVec d N x (eaMicroSph d N hd U S) K y =
      eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) S
        (fun v => K (R_scale d N • (y - eaUnit d hd U ((R_scale d N)⁻¹ • v)))) := by
  let g : E d → ℝ := fun w => K (R_scale d N • (y - w))
  have hc : Continuous (fun ζ : Sphere d => g ζ.1) := by dsimp [g]; fun_prop
  rw [eucSigned_chartPts_eq_sphere hd hN U x hSm hS hc.aestronglyMeasurable]
  unfold potOnSphVec eaMicroSph g; congr 1

lemma sphere_macro_signed_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_mac > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ {g : E d → ℝ} {M : ℝ}, 0 ≤ M → ContDiff ℝ 2 g →
        (∀ k ≤ 2, ∀ w : E d, ‖iteratedFDeriv ℝ k g w‖ ≤ M) →
        |sphSigned d N x g| ≤ C_mac * M * (R_scale d N) ^ (d - 1) := by
  obtain ⟨C12, hC12_pos, hC12⟩ := coarse_smooth_count_bound hd
  obtain ⟨φ, C_pou, hCpou_pos, hφ_s, _, hφ_supp, hφ_bd, hφ_cov⟩ := exists_smooth_pou (d + 1) (by omega)
  let a : ℝ := 1 / 8; let a_s : ℝ := a / ((d + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := by positivity
  obtain ⟨G, _, hG_sum, _⟩ := hφ_cov a_s 1 (0 : E d) (by positivity) zero_lt_one
  let B_fac : ℝ := 4 * (64 * C_pou * ((d + 1 : ℕ) : ℝ) ^ 2)
  let C_mac : ℝ := max 1 ((G.card : ℝ) * (C12 * B_fac * (2 : ℝ) ^ (d - 1)))
  refine ⟨C_mac, by positivity, fun {N} hN {x} hx {g M} hM hg_cd hg_bd => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega); have hR1 : 1 ≤ R := R_scale_ge_one (by omega)
  let bp : (Fin (d + 1) → ℤ) → E d → ℝ := fun p w => φ (a_s⁻¹ • (w - a_s • latticePt (d + 1) p))
  have hbp_cd : ∀ p, ContDiff ℝ 2 (bp p) := fun p =>
    (cd2 hφ_s).comp ((contDiff_id.sub contDiff_const).const_smul a_s⁻¹)
  have hcongr : sphSigned d N x g = sphSigned d N x (fun w => ∑ p ∈ G, bp p w * g w) :=
    sphSigned_congr_sphere fun ζ => by
      have hζ1 : ζ.1 ∈ closedBall (0 : E d) 1 := by rw [mem_closedBall, dist_zero_right, norm_sphere_val]
      dsimp only [bp, latticePt]; rw [← Finset.sum_mul, hG_sum ζ.1 hζ1, one_mul]
  rw [hcongr, sphSigned_finset_sum G (g := fun p w => bp p w * g w) fun p _ => (hbp_cd p).continuous.mul hg_cd.continuous]
  have hterm : ∀ p ∈ G, |sphSigned d N x (fun w => bp p w * g w)| ≤ C12 * B_fac * (2 : ℝ) ^ (d - 1) * M * R ^ (d - 1) := by
    intro p _; let cp : E d := a_s • latticePt (d + 1) p
    by_cases hhit : ∃ zp : Sphere d, ‖zp.1 - cp‖ ≤ 1 / 8
    · obtain ⟨zp, hzp⟩ := hhit
      have hbp_bd : ∀ k ≤ 2, ∀ w : E d, ‖iteratedFDeriv ℝ k (bp p) w‖ ≤ (64 * C_pou * ((d + 1 : ℕ) : ℝ) ^ 2) * (1 / 4 : ℝ) ^ (-(k : ℤ)) := fun k hk w => by
        have h1 := norm_iteratedFDeriv_pou_bump_le (d := d + 1) (by omega) hCpou_pos.le hφ_s hφ_bd ha_pos p hk w
        have h2 : (1 / 8 : ℝ) ^ (-(k : ℤ)) ≤ 64 * (1 / 4 : ℝ) ^ (-(k : ℤ)) := by
          have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl | rfl <;> norm_num
        calc _ ≤ (C_pou * ((d + 1 : ℕ) : ℝ) ^ 2) * (64 * (1 / 4 : ℝ) ^ (-(k : ℤ))) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = _ := by ring
      have hg_bd' : ∀ k ≤ 2, ∀ w : E d, ‖iteratedFDeriv ℝ k g w‖ ≤ M * (1 / 4 : ℝ) ^ (-(k : ℤ)) := fun k hk w => by
        have hge1 : (1 : ℝ) ≤ (1 / 4 : ℝ) ^ (-(k : ℤ)) := by
          have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl | rfl <;> norm_num
        exact (hg_bd k hk w).trans (le_mul_of_one_le_right hM hge1)
      have hprod_bd : ∀ k ≤ 2, ∀ w : E d, ‖iteratedFDeriv ℝ k (fun y => bp p y * g y) w‖ ≤ (B_fac * M) * (1 / 4 : ℝ) ^ (-(k : ℤ)) := fun k hk w =>
        (norm_iteratedFDeriv_mul_scale_le (hbp_cd p) hg_cd (by positivity) hM (by norm_num : (0 : ℝ) < 1 / 4) hbp_bd hg_bd' hk w).trans_eq (by dsimp [B_fac])
      have hsupp : ∀ ζ : Sphere d, (1 / 4 : ℝ) < ‖ζ.1 - zp.1‖ → bp p ζ.1 * g ζ.1 = 0 := fun ζ hζ => by
        have hgt : (1 / 8 : ℝ) < ‖ζ.1 - cp‖ := by
          have htri := norm_add_le (ζ.1 - cp) (cp - zp.1); rw [sub_add_sub_cancel, norm_sub_rev cp zp.1] at htri; linarith
        exact mul_eq_zero_of_left (pou_bump_eq_zero_of_norm_gt (d := d + 1) (by omega) hφ_supp ha_pos p hgt) _
      have h12 := hC12 hN hx zp (r := 1 / 4) (B := B_fac * M) (by norm_num) le_rfl (by positivity) ((hbp_cd p).mul hg_cd) hsupp
        (fun w => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hprod_bd 0 (by omega) w)
        (fun w => by simpa [norm_iteratedFDeriv_one, zpow_neg, zpow_one] using hprod_bd 1 (by omega) w)
        (fun w => by have h2 := hprod_bd 2 (by omega) w; rwa [show (1 / 4 : ℝ) ^ (-((2 : ℕ) : ℤ)) = (1 / 4 : ℝ) ^ (-2 : ℝ) by norm_num] at h2)
      have hrad : 1 + (1 / 4 : ℝ) / hScale d N ≤ 2 * R := by rw [show (1 / 4 : ℝ) / hScale d N = (1 / 4 : ℝ) * R by dsimp [R, R_scale]; ring]; linarith
      calc |sphSigned d N x (fun w => bp p w * g w)| ≤ C12 * (B_fac * M) * (1 + (1 / 4 : ℝ) / hScale d N) ^ (d - 1) := h12
        _ ≤ C12 * (B_fac * M) * (2 * R) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := hScale_pos (d := d) (N := N) (by omega); positivity) hrad _) (by positivity)
        _ = C12 * B_fac * (2 : ℝ) ^ (d - 1) * M * R ^ (d - 1) := by rw [mul_pow]; ring
    · push Not at hhit
      have hz : sphSigned d N x (fun w => bp p w * g w) = 0 :=
        (sphSigned_congr_sphere fun ζ => mul_eq_zero_of_left (pou_bump_eq_zero_of_norm_gt (d := d + 1) (by omega) hφ_supp ha_pos p (hhit ζ)) _).trans (sphSigned_zero d N x)
      rw [hz, abs_zero]; positivity
  calc |∑ p ∈ G, sphSigned d N x (fun w => bp p w * g w)| ≤ ∑ p ∈ G, |sphSigned d N x (fun w => bp p w * g w)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (G.card : ℝ) * (C12 * B_fac * (2 : ℝ) ^ (d - 1) * M * R ^ (d - 1)) := by refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C_mac * M * R ^ (d - 1) := by
          have := mul_le_mul_of_nonneg_right (le_max_right 1 ((G.card : ℝ) * (C12 * B_fac * (2 : ℝ) ^ (d - 1)))) (show 0 ≤ M * R ^ (d - 1) by positivity); linarith

lemma sphere_signed_annulus_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_sa > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (y : Sphere d) {T r_min M : ℝ},
        1 ≤ T → T ≤ R_scale d N / 2 → 0 ≤ r_min → r_min ≤ 1 / 16 → 0 ≤ M →
        ∀ {g : E d → ℝ}, ContDiff ℝ 2 g →
          (∀ w : E d, ‖w - y.1‖ < r_min → g w = 0) →
          (∀ m ≤ 2, ∀ w : E d, ‖iteratedFDeriv ℝ m g w‖ ≤
            M * (R_scale d N / T) ^ m * exp (-(R_scale d N * ‖w - y.1‖) ^ 2 / (16 * T ^ 2))) →
          |sphSigned d N x g| ≤ C_sa * M * T ^ (d - 1) * exp (-(R_scale d N * r_min) ^ 2 / (64 * T ^ 2)) := by
  obtain ⟨C12, hC12_pos, hC12⟩ := coarse_smooth_count_bound hd
  obtain ⟨C_mac, hCmac_pos, hCmac⟩ := sphere_macro_signed_bound d hd
  obtain ⟨C_ψ, hCψ_ge1, hrad⟩ := radCut_bound_exists (d + 1)
  obtain ⟨C_pd1, hCpd1_pos, hCpd1⟩ := pow_mul_exp_neg_sq_le (d + 1) (c := (1 / 16 : ℝ) / 2) (by norm_num)
  obtain ⟨C_pd2, hCpd2_pos, hCpd2⟩ := pow_mul_exp_neg_sq_le (d + 1) (c := (1 / 16 : ℝ) * (1 / 16) ^ 2 / 2) (by norm_num)
  have h1s64 : 0 < 1 - exp (-(1 / 64 : ℝ)) := by linarith [exp_lt_one_iff.mpr (show -(1 / 64 : ℝ) < 0 by norm_num)]
  let C_deg : ℝ := C_mac * (16 : ℝ) ^ (d + 1)
  let K_sa := C12 * (128 * C_ψ) * (2 : ℝ) ^ (d - 1)
  let C_p0 := K_sa * (2 : ℝ) ^ (d + 1) * (1 + C_pd1)
  let C_ann := K_sa * (4 : ℝ) ^ (d + 1) * C_pd1 / (1 - exp (-(1 / 64 : ℝ)))
  let C_rem : ℝ := C_mac * (4 * (256 * (1 + C_ψ))) * C_pd2
  let C_sa : ℝ := max C_deg (C_p0 + C_ann + C_rem)
  refine ⟨C_sa, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {N} hN {x} hx y {T r_min M} hT1 hTR hrmin_nn hrmin_le hM {g} hg_cd hg_zero hg_bd => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega); have hT_pos : 0 < T := by linarith
  set E_min := exp (-(R * r_min) ^ 2 / (64 * T ^ 2))
  have hEmin_pos : 0 < E_min := exp_pos _
  set B_out := M * T ^ (d - 1) * E_min
  have hBout_nn : 0 ≤ B_out := mul_nonneg (mul_nonneg hM (by positivity)) hEmin_pos.le
  by_cases hdeg : (1 / 16 : ℝ) < T / R
  · have hRT_le : R / T ≤ 16 := (div_le_iff₀ hT_pos).mpr (by have := (lt_div_iff₀ hR).mp hdeg; linarith)
    have hg_all : ∀ m ≤ 2, ∀ w : E d, ‖iteratedFDeriv ℝ m g w‖ ≤ M * (16 : ℝ) ^ 2 * E_min := fun m hm w => by
      by_cases hw : ‖w - y.1‖ < r_min
      · rw [norm_itFDeriv_eq_zero_of_lt hw hg_zero m]; positivity
      · push Not at hw
        have hp : (R / T) ^ m ≤ (16 : ℝ) ^ 2 := (pow_le_pow_left₀ (by positivity) hRT_le m).trans (pow_le_pow_right₀ (by norm_num) hm)
        have he1 : exp (-(R * ‖w - y.1‖) ^ 2 / (16 * T ^ 2)) ≤ exp (-(R * r_min) ^ 2 / (16 * T ^ 2)) :=
          exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [pow_le_pow_left₀ (mul_nonneg hR.le hrmin_nn) (mul_le_mul_of_nonneg_left hw hR.le) 2]) (by positivity))
        have he2 := exp_neg_div_le (sq_nonneg (R * r_min)) (by positivity : 0 < 16 * T ^ 2) (by nlinarith [sq_nonneg T] : 16 * T ^ 2 ≤ 64 * T ^ 2)
        exact (hg_bd m hm w).trans (mul_le_mul (mul_le_mul_of_nonneg_left hp hM) (he1.trans he2) (exp_pos _).le (by positivity))
    have hR_le : R ^ (d - 1) ≤ (16 : ℝ) ^ (d - 1) * T ^ (d - 1) := by rw [← mul_pow]; exact pow_le_pow_left₀ hR.le ((div_le_iff₀ hT_pos).mp hRT_le) _
    calc |sphSigned d N x g| ≤ C_mac * (M * (16 : ℝ) ^ 2 * E_min) * R ^ (d - 1) := hCmac hN hx (by positivity) hg_cd hg_all
      _ ≤ C_mac * (M * (16 : ℝ) ^ 2 * E_min) * ((16 : ℝ) ^ (d - 1) * T ^ (d - 1)) := mul_le_mul_of_nonneg_left hR_le (by positivity)
      _ = C_deg * B_out := by dsimp [C_deg, B_out]; rw [show (16 : ℝ) ^ (d + 1) = (16 : ℝ) ^ 2 * (16 : ℝ) ^ (d - 1) by rw [← pow_add]; congr 1; omega]; ring
      _ ≤ _ := by dsimp [B_out]; nlinarith [le_max_left C_deg (C_p0 + C_ann + C_rem)]
  · push Not at hdeg
    have hRT_ge2 : 2 ≤ R / T := by rw [le_div_iff₀ hT_pos]; linarith
    let r0 : ℝ := max (T / R) r_min
    have hr0_pos : 0 < r0 := lt_of_lt_of_le (div_pos hT_pos hR) (le_max_left _ _)
    have hr0_le : r0 ≤ 1 / 16 := max_le hdeg hrmin_le
    let K_ann : ℕ := Nat.clog 2 ⌈(1 / 16 : ℝ) / r0⌉₊; let r_top : ℝ := (2 : ℝ) ^ K_ann * r0
    obtain ⟨hrtop_ge, hrtop_le⟩ := dyadic_clog_bounds hr0_pos (by norm_num : (0 : ℝ) < 1 / 16) (by linarith)
    change (1 / 16 : ℝ) ≤ r_top at hrtop_ge; change r_top ≤ 2 * (1 / 16 : ℝ) at hrtop_le
    let ψ : ℕ → E d → ℝ := fun m => radCut y.1 ((2 : ℝ) ^ m * r0)
    have hψ_all : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (ψ m) ∧ (∀ w, 0 ≤ ψ m w ∧ ψ m w ≤ 1) ∧
        (∀ w, ‖w - y.1‖ ≤ (2 : ℝ) ^ m * r0 → ψ m w = 1) ∧ (∀ w, 2 * ((2 : ℝ) ^ m * r0) ≤ ‖w - y.1‖ → ψ m w = 0) ∧
        (∀ k ≤ 2, ∀ w, ‖iteratedFDeriv ℝ k (ψ m) w‖ ≤ C_ψ * ((2 : ℝ) ^ m * r0) ^ (-(k : ℤ))) :=
      fun m => hrad y.1 (mul_pos (pow_pos two_pos m) hr0_pos)
    have hball : ∀ {η : E d → ℝ} {r_b r_lo : ℝ},
        ContDiff ℝ 2 η → T / R ≤ r_b → r_b ≤ 1 / 4 → 0 ≤ r_lo →
        (∀ w, ‖w - y.1‖ < r_lo → η w * g w = 0) → (∀ w, r_b < ‖w - y.1‖ → η w = 0) →
        (∀ k ≤ 2, ∀ w, ‖iteratedFDeriv ℝ k η w‖ ≤ (32 * C_ψ) * r_b ^ (-(k : ℤ))) →
        |sphSigned d N x (fun w => η w * g w)| ≤ K_sa * M * T ^ (d - 1) *
          ((R * r_b / T) ^ (d + 1) * exp (-(R * r_lo) ^ 2 / (16 * T ^ 2))) := by
      intro η r_b r_lo hη_cd hrb_ge hrb_le hrlo_nn hzero_in hzero_out hη_bd
      have hrb_pos : 0 < r_b := lt_of_lt_of_le (div_pos hT_pos hR) hrb_ge
      have hRrb_ge1 : 1 ≤ R * r_b / T := by rw [one_le_div hT_pos, mul_comm]; exact (div_le_iff₀ hR).mp hrb_ge
      let B_loc : ℝ := M * (R * r_b / T) ^ 2 * exp (-(R * r_lo) ^ 2 / (16 * T ^ 2))
      have hprod : ∀ k ≤ 2, ∀ w, ‖iteratedFDeriv ℝ k (fun z => η z * g z) w‖ ≤ (4 * (32 * C_ψ) * B_loc) * r_b ^ (-(k : ℤ)) := fun k hk w => by
        by_cases hw : ‖w - y.1‖ < r_lo
        · rw [norm_itFDeriv_eq_zero_of_lt hw hzero_in k]; positivity
        · push Not at hw
          have hg_loc : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j g w‖ ≤ B_loc * r_b ^ (-(j : ℤ)) := fun j hj => by
            have hc1 : (R / T) ^ j ≤ (R * r_b / T) ^ 2 * r_b ^ (-(j : ℤ)) := by
              rw [show (R / T) ^ j = (R * r_b / T) ^ j * r_b ^ (-(j : ℤ)) by
                rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_pow]; congr 1; field_simp [hR.ne', hT_pos.ne', hrb_pos.ne']]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hRrb_ge1 hj) (zpow_nonneg hrb_pos.le _)
            have hexp : exp (-(R * ‖w - y.1‖) ^ 2 / (16 * T ^ 2)) ≤ exp (-(R * r_lo) ^ 2 / (16 * T ^ 2)) :=
              exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [pow_le_pow_left₀ (mul_nonneg hR.le hrlo_nn) (mul_le_mul_of_nonneg_left hw hR.le) 2]) (by positivity))
            refine (hg_bd j hj w).trans ?_; dsimp [B_loc]
            calc _ ≤ M * ((R * r_b / T) ^ 2 * r_b ^ (-(j : ℤ))) * exp (-(R * r_lo) ^ 2 / (16 * T ^ 2)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hc1 hM) hexp (exp_pos _).le (by positivity)
              _ = _ := by ring
          exact norm_iteratedFDeriv_mul_pt_le hη_cd.contDiffAt hg_cd.contDiffAt (by positivity) (by positivity) hrb_pos (fun j hj => hη_bd j hj w) hg_loc hk
      have h12 := hC12 hN hx y hrb_pos hrb_le (by positivity : 0 ≤ 4 * (32 * C_ψ) * B_loc) (hη_cd.mul hg_cd)
        (fun ζ hζ => by rw [hzero_out ζ.1 hζ, zero_mul])
        (fun w => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hprod 0 (by omega) w)
        (fun w => by simpa [norm_iteratedFDeriv_one, zpow_neg, zpow_one] using hprod 1 (by omega) w)
        (fun w => by have h2 := hprod 2 (by omega) w; rwa [show r_b ^ (-((2 : ℕ) : ℤ)) = r_b ^ (-2 : ℝ) by norm_num] at h2)
      have hrad_bd : 1 + r_b / hScale d N ≤ 2 * (R * r_b) := by
        have h1 : 1 ≤ R * r_b := by have := (one_le_div hT_pos).mp hRrb_ge1; nlinarith
        rw [show r_b / hScale d N = R * r_b by dsimp [R, R_scale]; ring]; linarith
      have hpow_comb : (R * r_b / T) ^ 2 * (2 * (R * r_b)) ^ (d - 1) = (2 : ℝ) ^ (d - 1) * T ^ (d - 1) * (R * r_b / T) ^ (d + 1) := by
        have h1 : (2 * (R * r_b)) ^ (d - 1) = (2 : ℝ) ^ (d - 1) * T ^ (d - 1) * (R * r_b / T) ^ (d - 1) := by
          rw [← mul_pow, ← mul_pow]; congr 1; field_simp [hT_pos.ne']
        rw [h1, show (d + 1 : ℕ) = 2 + (d - 1) by omega, pow_add]; ring
      dsimp only [K_sa]
      calc |sphSigned d N x (fun w => η w * g w)| ≤ C12 * (4 * (32 * C_ψ) * B_loc) * (1 + r_b / hScale d N) ^ (d - 1) := h12
        _ ≤ C12 * (4 * (32 * C_ψ) * B_loc) * (2 * (R * r_b)) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := hScale_pos (d := d) (N := N) (by omega); positivity) hrad_bd _) (by positivity)
        _ = C12 * (128 * C_ψ) * M * ((R * r_b / T) ^ 2 * (2 * (R * r_b)) ^ (d - 1)) * exp (-(R * r_lo) ^ 2 / (16 * T ^ 2)) := by dsimp [B_loc]; ring
        _ = _ := by rw [hpow_comb]; ring
    have hdecomp : sphSigned d N x g = sphSigned d N x (fun w => ψ 0 w * g w) +
        (∑ m ∈ Finset.range K_ann, sphSigned d N x (fun w => (ψ (m + 1) w - ψ m w) * g w)) +
        sphSigned d N x (fun w => (1 - ψ K_ann w) * g w) := by
      have htele : ∀ w : E d, g w = ψ 0 w * g w + (∑ m ∈ Finset.range K_ann, (ψ (m + 1) w - ψ m w) * g w) + (1 - ψ K_ann w) * g w := fun w => by
        rw [← Finset.sum_mul, Finset.sum_range_sub (fun m => ψ m w) K_ann]; ring
      refine (congrArg (sphSigned d N x) (funext htele)).trans ?_
      have hc0 : Continuous (fun w => ψ 0 w * g w) := (hψ_all 0).1.continuous.mul hg_cd.continuous
      have hcs : Continuous (fun w => ∑ m ∈ Finset.range K_ann, (ψ (m + 1) w - ψ m w) * g w) :=
        continuous_sum_finset (Finset.range K_ann) fun m _ => ((hψ_all (m + 1)).1.continuous.sub (hψ_all m).1.continuous).mul hg_cd.continuous
      have hc0s : Continuous (fun w => ψ 0 w * g w + ∑ m ∈ Finset.range K_ann, (ψ (m + 1) w - ψ m w) * g w) := hc0.add hcs
      have hcr : Continuous (fun w => (1 - ψ K_ann w) * g w) := (continuous_const.sub (hψ_all K_ann).1.continuous).mul hg_cd.continuous
      rw [sphSigned_add hc0s hcr, sphSigned_add hc0 hcs,
        sphSigned_finset_sum (Finset.range K_ann) (g := fun m w => (ψ (m + 1) w - ψ m w) * g w)
          fun m _ => ((hψ_all (m + 1)).1.continuous.sub (hψ_all m).1.continuous).mul hg_cd.continuous]
    have hxr0 : R * r0 / T = max 1 (R * r_min / T) := by
      dsimp [r0]; rcases le_total (T / R) r_min with h | h
      · have h1 : 1 ≤ R * r_min / T := (one_le_div hT_pos).mpr ((div_le_iff₀ hR).mp h |>.trans_eq (mul_comm _ _))
        rw [max_eq_right h, max_eq_right h1]
      · have h1 : R * r_min / T ≤ 1 := (div_le_one hT_pos).mpr ((mul_comm R r_min) ▸ (le_div_iff₀ hR).mp h)
        rw [max_eq_left h, max_eq_left h1]; field_simp [hR.ne', hT_pos.ne']
    have hp0_bd : |sphSigned d N x (fun w => ψ 0 w * g w)| ≤ C_p0 * B_out := by
      obtain ⟨h0cd, -, -, h00, h0bd⟩ := hrad y.1 hr0_pos
      have hψ0 : ψ 0 = radCut y.1 r0 := by show radCut y.1 ((2 : ℝ) ^ 0 * r0) = _; rw [pow_zero, one_mul]
      rw [hψ0]
      have hm : max (1 : ℝ) (((1 / 2 : ℝ)⁻¹) ^ 2) ≤ 32 := by norm_num
      have hb0 := hball (η := radCut y.1 r0) (r_b := 2 * r0) (r_lo := r_min) (cd2 h0cd)
        (by linarith [le_max_left (T / R) r_min]) (by linarith) hrmin_nn
        (fun w hw => by rw [hg_zero w hw, mul_zero]) (fun w hw => h00 w hw.le)
        (fun k hk w => (radCut_rescale_le hr0_pos (by positivity : 0 < 2 * r0) (by linarith) (c := 1 / 2) (by norm_num) (by linarith) h0bd hk w).trans
          (mul_le_mul_of_nonneg_right (by have := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ C_ψ); linarith) (zpow_nonneg (by positivity) _)))
      have habs := annulus_p0_abs (p := d + 1) (c := 1 / 16) (by norm_num) hCpd1_pos (by positivity : 0 ≤ R * r_min / T) hCpd1
      rw [← hxr0, show -(1 / 16 : ℝ) * (R * r_min / T) ^ 2 = -(R * r_min) ^ 2 / (16 * T ^ 2) by ring,
        show -((1 / 16 : ℝ) / 4) * (R * r_min / T) ^ 2 = -(R * r_min) ^ 2 / (64 * T ^ 2) by ring,
        show 2 * (R * r0 / T) = R * (2 * r0) / T by ring] at habs
      exact hb0.trans ((mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by dsimp [C_p0, K_sa, B_out, E_min]; ring))
    have hann_bd : ∀ m ∈ Finset.range K_ann, |sphSigned d N x (fun w => (ψ (m + 1) w - ψ m w) * g w)| ≤
        (K_sa * (4 : ℝ) ^ (d + 1) * C_pd1 * B_out) * exp (-(1 / 64 : ℝ) * (4 : ℝ) ^ m) := fun m hm => by
      have hm_lt : m < K_ann := Finset.mem_range.mp hm; let r_lo : ℝ := (2 : ℝ) ^ m * r0
      have hrlo_pos : 0 < r_lo := mul_pos (pow_pos two_pos m) hr0_pos
      have hrlo_pos' : 0 < (2 : ℝ) ^ m * r0 := hrlo_pos
      have hrb_le : 4 * r_lo ≤ 1 / 4 := by
        have h1 : (2 : ℝ) ^ (m + 1) * r0 ≤ r_top := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hr0_pos.le
        have h2 : 4 * r_lo = 2 * ((2 : ℝ) ^ (m + 1) * r0) := by dsimp [r_lo]; rw [pow_succ']; ring
        linarith
      have hbm := hball (η := fun w => ψ (m + 1) w - ψ m w) (r_b := 4 * r_lo) (r_lo := r_lo)
        ((cd2 (hψ_all (m + 1)).1).sub (cd2 (hψ_all m).1))
        (by have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); dsimp [r_lo]; nlinarith [le_max_left (T / R) r_min])
        hrb_le hrlo_pos.le
        (fun w hw => by rw [(hψ_all (m + 1)).2.2.1 w (by dsimp [r_lo] at hw; rw [pow_succ']; linarith), (hψ_all m).2.2.1 w hw.le, sub_self, zero_mul])
        (fun w hw => by rw [(hψ_all (m + 1)).2.2.2.1 w (by dsimp [r_lo] at hw; rw [pow_succ']; linarith), (hψ_all m).2.2.2.1 w (by dsimp [r_lo] at hw; linarith), sub_self])
        (fun k hk w => by
          have h2eq : (2 : ℝ) ^ (m + 1) * r0 = 2 * r_lo := by dsimp [r_lo]; rw [pow_succ']; ring
          simpa [ψ, h2eq] using radCut_diff_bd (z0 := y.1) (C_ψ := C_ψ) hrlo_pos (by linarith) (h2eq ▸ (hψ_all (m + 1)).1) (hψ_all m).1
            (fun j hj u => h2eq ▸ (hψ_all (m + 1)).2.2.2.2 j hj u) (hψ_all m).2.2.2.2 hk w)
      have habs := annulus_m_abs (p := d + 1) (m := m) (c := 1 / 16) (x0 := R * r0 / T) (by norm_num) hCpd1_pos (by positivity : 0 ≤ R * r_min / T)
        ((le_max_left _ _).trans_eq hxr0.symm) ((le_max_right _ _).trans_eq hxr0.symm) hCpd1
      rw [show 4 * ((2 : ℝ) ^ m * (R * r0 / T)) = R * (4 * r_lo) / T by dsimp [r_lo]; ring,
        show -(1 / 16 : ℝ) * ((2 : ℝ) ^ m * (R * r0 / T)) ^ 2 = -(R * r_lo) ^ 2 / (16 * T ^ 2) by dsimp only [r_lo]; ring,
        show -((1 / 16 : ℝ) / 4) * (R * r_min / T) ^ 2 = -(R * r_min) ^ 2 / (64 * T ^ 2) by ring,
        show -((1 / 16 : ℝ) / 4) = -(1 / 64 : ℝ) by norm_num] at habs
      exact hbm.trans ((mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by dsimp [B_out, E_min]; ring))
    have hrem_bd : |sphSigned d N x (fun w => (1 - ψ K_ann w) * g w)| ≤ C_rem * B_out := by
      let ηr : E d → ℝ := fun w => 1 - ψ K_ann w
      have hηr_cd : ContDiff ℝ 2 ηr := contDiff_const.sub (cd2 (hψ_all K_ann).1)
      have hηr_bd : ∀ k ≤ 2, ∀ w, ‖iteratedFDeriv ℝ k ηr w‖ ≤ (256 * (1 + C_ψ)) * (1 : ℝ) ^ (-(k : ℤ)) := fun k hk w => by
        have h1 := radCut_one_sub_bd (mul_pos (pow_pos two_pos K_ann) hr0_pos) zero_lt_one hCψ_ge1 (c := 1 / 16) (by norm_num) (by linarith)
          (hψ_all K_ann).2.1 (hψ_all K_ann).1 (hψ_all K_ann).2.2.2.2 hk w
        rw [show max (1 : ℝ) (((1 / 16 : ℝ)⁻¹) ^ 2) = 256 by norm_num] at h1; exact h1.trans_eq (by ring)
      let M_rem : ℝ := 4 * (256 * (1 + C_ψ)) * (M * (R / T) ^ 2 * exp (-(R * r_top) ^ 2 / (16 * T ^ 2)))
      have hprod_rem : ∀ k ≤ 2, ∀ w : E d, ‖iteratedFDeriv ℝ k (fun z => ηr z * g z) w‖ ≤ M_rem := fun k hk w => by
        by_cases hw : ‖w - y.1‖ < r_top
        · rw [norm_itFDeriv_eq_zero_of_lt hw (fun z hz => by dsimp [ηr]; rw [(hψ_all K_ann).2.2.1 z hz.le, sub_self, zero_mul]) k]; positivity
        · push Not at hw
          have hg_r : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j g w‖ ≤ (M * (R / T) ^ 2 * exp (-(R * r_top) ^ 2 / (16 * T ^ 2))) * (1 : ℝ) ^ (-(j : ℤ)) := fun j hj => by
            simp only [one_zpow, mul_one]
            have hexp : exp (-(R * ‖w - y.1‖) ^ 2 / (16 * T ^ 2)) ≤ exp (-(R * r_top) ^ 2 / (16 * T ^ 2)) :=
              exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hw hR.le) 2]) (by positivity))
            exact (hg_bd j hj w).trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hj) hM) hexp (exp_pos _).le (by positivity))
          simpa [M_rem] using norm_iteratedFDeriv_mul_pt_le hηr_cd.contDiffAt hg_cd.contDiffAt (by positivity) (by positivity) zero_lt_one (fun j hj => hηr_bd j hj w) hg_r hk
      have hRT_pow : (R / T) ^ 2 * R ^ (d - 1) = T ^ (d - 1) * (R / T) ^ (d + 1) := by
        have h1 : R ^ (d - 1) = T ^ (d - 1) * (R / T) ^ (d - 1) := by rw [← mul_pow]; congr 1; field_simp [hT_pos.ne']
        rw [h1, show (d + 1 : ℕ) = 2 + (d - 1) by omega, pow_add]; ring
      have habs := annulus_rem_abs (p := d + 1) (c := 1 / 16) (lam := 1 / 16) (by norm_num) (by norm_num) hCpd2_pos
        (by positivity : 0 ≤ R * r_min / T) (by positivity : 0 ≤ R / T)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hrmin_le.trans hrtop_ge) hR.le) hT_pos.le)
        (by rw [show (1 / 16 : ℝ) * (R / T) = R * (1 / 16 : ℝ) / T by ring]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrtop_ge hR.le) hT_pos.le)
        hCpd2
      rw [show -(1 / 16 : ℝ) * (R * r_top / T) ^ 2 = -(R * r_top) ^ 2 / (16 * T ^ 2) by ring,
        show -((1 / 16 : ℝ) / 4) * (R * r_min / T) ^ 2 = -(R * r_min) ^ 2 / (64 * T ^ 2) by ring] at habs
      calc |sphSigned d N x (fun w => ηr w * g w)| ≤ C_mac * M_rem * R ^ (d - 1) := hCmac hN hx (by positivity) (hηr_cd.mul hg_cd) hprod_rem
        _ = C_mac * (4 * (256 * (1 + C_ψ))) * M * T ^ (d - 1) * ((R / T) ^ (d + 1) * exp (-(R * r_top) ^ 2 / (16 * T ^ 2))) := by
            dsimp only [M_rem]; linear_combination (C_mac * (4 * (256 * (1 + C_ψ))) * M * exp (-(R * r_top) ^ 2 / (16 * T ^ 2))) * hRT_pow
        _ ≤ C_rem * B_out := (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by dsimp [C_rem, B_out, E_min]; ring)
    have hsum_ann : |∑ m ∈ Finset.range K_ann, sphSigned d N x (fun w => (ψ (m + 1) w - ψ m w) * g w)| ≤ C_ann * B_out := by
      calc _ ≤ ∑ m ∈ Finset.range K_ann, |sphSigned d N x (fun w => (ψ (m + 1) w - ψ m w) * g w)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (K_sa * (4 : ℝ) ^ (d + 1) * C_pd1 * B_out) *
              ∑ m ∈ Finset.range K_ann, exp (-(1 / 64 : ℝ) * (4 : ℝ) ^ m) := (Finset.sum_le_sum hann_bd).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ C_ann * B_out := (mul_le_mul_of_nonneg_left (sum_exp_neg_pow4_le (by norm_num) K_ann) (by positivity)).trans_eq (by dsimp [C_ann, K_sa]; ring)
    rw [hdecomp]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    calc _ ≤ (C_p0 + C_ann + C_rem) * B_out := by linarith
      _ ≤ C_sa * B_out := mul_le_mul_of_nonneg_right (le_max_right _ _) hBout_nn
      _ = _ := by dsimp [B_out]; ring

private lemma box_annulus_piece_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_bp > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (z0 u0 c0 : Ed d) {W T t s_lo M A_η : ℝ},
        1 ≤ W → (d : ℝ) * W ≤ R_scale d N / 128 → 1 ≤ T → T ≤ t → t ≤ R_scale d N / 64 →
        ‖c0‖ + 4 * t ≤ R_scale d N / 16 → 0 ≤ s_lo → 0 ≤ M → 0 ≤ A_η →
        ∀ {g η : Ed d → ℝ}, ContDiffOn ℝ 2 g (ball 0 (R_scale d N / 4)) → ContDiff ℝ 2 η →
          (∀ v, ‖v - c0‖ ≤ t → v ∈ ball (0 : Ed d) (R_scale d N / 4)) →
          (∀ v, ‖v - u0‖ < s_lo → η v * g v = 0) → (∀ v, t < ‖v - c0‖ → η v = 0) →
          (∀ k ≤ 2, ∀ v, ‖iteratedFDeriv ℝ k η v‖ ≤ A_η * t ^ (-(k : ℤ))) →
          (∀ m ≤ 2, ∀ v ∈ ball 0 (R_scale d N / 4), ‖iteratedFDeriv ℝ m g v‖ ≤ M * T ^ (-(m : ℤ)) * exp (-‖v - u0‖ ^ 2 / (64 * T ^ 2))) →
          |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (extBox d z0 W) (fun v => η v * g v)| ≤
            C_bp * A_η * M * T ^ (d - 1) * log (2 * T) * ((t / T) ^ (d + 2) * exp (-s_lo ^ 2 / (64 * T ^ 2))) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  obtain ⟨C12_f, hC12f_pos, hC12f⟩ := chartPts_coarseCountHyp d hd
  obtain ⟨C13, hC13_pos, hC13⟩ := truncated_count_bound d hd (2 * d) (half_pos (c_sep_pos hd)) (ρ_sph_pos d) hC12f_pos
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
  refine ⟨C13 * 4 * (1 + 1 / log 2), by positivity, fun {N} hN {x} hx U z0 u0 c0 {W T t s_lo M A_η} hW1 hdW hT1 htT ht64 hc0_dom hsl_nn hM hA_nn {g η} hg_cd hη_cd hball4 hzero_in hzero_out hη_bd hg_bd => ?_⟩
  let R := R_scale d N; have hT_pos : 0 < T := by linarith
  have ht_pos : 0 < t := by linarith
  have hR_ge : 1 ≤ R / 64 := by nlinarith
  have htT_ge1 : 1 ≤ t / T := (one_le_div hT_pos).mpr htT
  have hlogT_ge : log 2 ≤ log (2 * T) := log_le_log (by norm_num) (by linarith)
  have hlog_conv : log (2 * t) ≤ (1 + 1 / log 2) * (t / T) * log (2 * T) := by
    have hsp : log (2 * t) = log (2 * T) + log (t / T) := by rw [← log_mul (by positivity) (by positivity)]; congr 1; field_simp [hT_pos.ne']
    have hle1 : log (t / T) ≤ t / T := by linarith [log_le_sub_one_of_pos (show 0 < t / T by positivity)]
    have h1 : log (2 * T) ≤ (t / T) * log (2 * T) := le_mul_of_one_le_left (by linarith) htT_ge1
    have h2 : t / T ≤ (1 / log 2) * (t / T) * log (2 * T) := by
      rw [show (1 / log 2) * (t / T) * log (2 * T) = (t / T) * (log (2 * T) / log 2) by ring]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div hlog2_pos).mpr hlogT_ge)
    rw [hsp]; linarith
  let B_loc : ℝ := M * (t / T) ^ 2 * exp (-s_lo ^ 2 / (64 * T ^ 2))
  have hcd_prod : ContDiff ℝ 2 (fun v => η v * g v) := contDiff_iff_contDiffAt.mpr fun v => by
    by_cases hv : ‖v - c0‖ < 3 * t / 2
    · have hv4 : v ∈ ball (0 : Ed d) (R / 4) := by
        rw [mem_ball, dist_zero_right]; have htri := norm_add_le (v - c0) c0; rw [sub_add_cancel] at htri; linarith
      exact hη_cd.contDiffAt.mul (hg_cd.contDiffAt (isOpen_ball.mem_nhds hv4))
    · push Not at hv
      exact contDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds (show t < ‖v - c0‖ by linarith)] with w hw
        rw [hzero_out w hw, zero_mul])
  have hbd_prod : ∀ k ≤ 2, ∀ v : Ed d, ‖iteratedFDeriv ℝ k (fun w => η w * g w) v‖ ≤ (4 * A_η * B_loc) * t ^ (-(k : ℤ)) := fun k hk v => by
    by_cases hv1 : t < ‖v - c0‖
    · have hev : (fun w => η w * g w) =ᶠ[𝓝 v] 0 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hv1] with w hw; simp [hzero_out w hw]
      rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev k, norm_zero]; positivity
    · push Not at hv1
      by_cases hv2 : ‖v - u0‖ < s_lo
      · rw [norm_itFDeriv_eq_zero_of_lt hv2 hzero_in k]; positivity
      · push Not at hv2
        have hv4 := hball4 v hv1
        have hg_loc : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j g v‖ ≤ B_loc * t ^ (-(j : ℤ)) := fun j hj => by
          have hc1 : T ^ (-(j : ℤ)) ≤ (t / T) ^ 2 * t ^ (-(j : ℤ)) := by
            rw [show T ^ (-(j : ℤ)) = (t / T) ^ j * t ^ (-(j : ℤ)) by
              rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, div_pow]; field_simp [hT_pos.ne', ht_pos.ne']]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ htT_ge1 hj) (zpow_nonneg ht_pos.le _)
          have hexp : exp (-‖v - u0‖ ^ 2 / (64 * T ^ 2)) ≤ exp (-s_lo ^ 2 / (64 * T ^ 2)) :=
            exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [pow_le_pow_left₀ hsl_nn hv2 2]) (by positivity))
          refine (hg_bd j hj v hv4).trans ?_; dsimp [B_loc]
          calc _ ≤ M * ((t / T) ^ 2 * t ^ (-(j : ℤ))) * exp (-s_lo ^ 2 / (64 * T ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hc1 hM) hexp (exp_pos _).le (by positivity)
            _ = _ := by ring
        exact norm_iteratedFDeriv_mul_pt_le hη_cd.contDiffAt (hg_cd.contDiffAt (isOpen_ball.mem_nhds hv4))
          hA_nn (by positivity) ht_pos (fun j hj => hη_bd j hj v) hg_loc hk
  obtain ⟨u_p, c_p, cl_p, hu_p, hD_poly⟩ := extBox_eq_polyRegion d z0 W
  have h13 := hC13 _ _ (chartPts_separation hd hN U hx) (R / 16) (R / 64) hR_ge (hC12f hN U hx) u_p hu_p c_p cl_p c0 t (4 * A_η * B_loc)
    (by linarith) ht64 hc0_dom (by positivity) (fun v => η v * g v) hcd_prod (fun v hv => by rw [hzero_out v hv, zero_mul]) hbd_prod
  rw [← hD_poly] at h13
  have ht_pow : (t / T) ^ 2 * t ^ (d - 1) * (t / T) = T ^ (d - 1) * (t / T) ^ (d + 2) := by
    have h1 : t ^ (d - 1) = T ^ (d - 1) * (t / T) ^ (d - 1) := by rw [← mul_pow]; congr 1; field_simp [hT_pos.ne']
    rw [h1, show (d + 2 : ℕ) = 2 + (d - 1) + 1 by omega, pow_add, pow_add, pow_one]; ring
  calc |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (extBox d z0 W) (fun v => η v * g v)|
      ≤ C13 * (4 * A_η * B_loc) * t ^ (d - 1) * log (2 * t) := h13
    _ ≤ C13 * (4 * A_η * B_loc) * t ^ (d - 1) * ((1 + 1 / log 2) * (t / T) * log (2 * T)) := mul_le_mul_of_nonneg_left hlog_conv (by positivity)
    _ = C13 * 4 * (1 + 1 / log 2) * A_η * M * log (2 * T) * ((t / T) ^ 2 * t ^ (d - 1) * (t / T)) * exp (-s_lo ^ 2 / (64 * T ^ 2)) := by dsimp [B_loc]; ring
    _ = _ := by rw [ht_pow]; ring

lemma box_signed_annulus_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_ba > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (z0 u0 : Ed d) {W T r_min M : ℝ},
        1 ≤ W → (d : ℝ) * W ≤ R_scale d N / 128 →
        ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16 →
        ‖u0 - z0‖ ≤ 2 * (d : ℝ) * W →
        1 ≤ T → T ≤ W → 0 ≤ r_min → r_min ≤ (d : ℝ) * W / 4 → 0 ≤ M →
        ∀ {g : Ed d → ℝ}, ContDiffOn ℝ 2 g (ball 0 (R_scale d N / 4)) →
          (∀ v : Ed d, ‖v - u0‖ < r_min → g v = 0) →
          (∀ m ≤ 2, ∀ v ∈ ball 0 (R_scale d N / 4), ‖iteratedFDeriv ℝ m g v‖ ≤
            M * T ^ (-(m : ℤ)) * exp (-‖v - u0‖ ^ 2 / (64 * T ^ 2))) →
          |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (extBox d z0 W) g| ≤
            C_ba * M * T ^ (d - 1) * log (2 * T) * exp (-r_min ^ 2 / (256 * T ^ 2)) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  obtain ⟨C_bp, hCbp_pos, hCbp⟩ := box_annulus_piece_bound d hd
  obtain ⟨C_ψ, hCψ_ge1, hrad⟩ := radCut_bound_exists d
  obtain ⟨C_pd1, hCpd1_pos, hCpd1⟩ := pow_mul_exp_neg_sq_le (d + 2) (c := (1 / 64 : ℝ) / 2) (by norm_num)
  obtain ⟨C_pd2, hCpd2_pos, hCpd2⟩ := pow_mul_exp_neg_sq_le (d + 2) (c := (1 / 64 : ℝ) * (1 / 8) ^ 2 / 2) (by norm_num)
  have h1s256 : 0 < 1 - exp (-(1 / 256 : ℝ)) := by linarith [exp_lt_one_iff.mpr (show -(1 / 256 : ℝ) < 0 by norm_num)]
  let C_p0 : ℝ := C_bp * (32 * C_ψ) * (2 : ℝ) ^ (d + 2) * (1 + C_pd1)
  let C_ann : ℝ := C_bp * (32 * C_ψ) * (4 : ℝ) ^ (d + 2) * C_pd1 / (1 - exp (-(1 / 256 : ℝ)))
  let C_rem : ℝ := C_bp * (4 * (64 * (1 + C_ψ)) * (4 * C_ψ)) * C_pd2
  let C_ba : ℝ := C_p0 + C_ann + C_rem
  refine ⟨C_ba, by positivity, fun {N} hN {x} hx U z0 u0 {W T r_min M} hW1 hdW hz0 hu0z hT1 hTW hrmin_nn hrmin_le hM {g} hg_cd hg_zero hg_bd => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega); have hT_pos : 0 < T := by linarith
  set D := extBox d z0 W
  let ES := eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D
  set E_min := exp (-r_min ^ 2 / (256 * T ^ 2))
  have hEmin_pos : 0 < E_min := exp_pos _
  set B_out := M * T ^ (d - 1) * log (2 * T) * E_min
  have hlogT_nn : 0 ≤ log (2 * T) := log_nonneg (by linarith)
  have hBout_nn : 0 ≤ B_out := mul_nonneg (mul_nonneg (mul_nonneg hM (by positivity)) hlogT_nn) hEmin_pos.le
  have hD_sub_cb : D ⊆ closedBall z0 ((d : ℝ) * W) := extBox_subset_closedBall d (by omega) z0 (by linarith)
  have hcb_ball4 : ∀ v : Ed d, ‖v - z0‖ ≤ 4 * (d : ℝ) * W → v ∈ ball (0 : Ed d) (R / 4) := fun v hv => by
    rw [mem_ball, dist_zero_right]; have htri := norm_add_le (v - z0) z0; rw [sub_add_cancel] at htri; linarith
  let s0 : ℝ := max T r_min
  have hs0_geT : T ≤ s0 := le_max_left _ _; have hs0_le : s0 ≤ (d : ℝ) * W / 2 := max_le (by nlinarith) (by linarith)
  let K_ann : ℕ := Nat.clog 2 ⌈((d : ℝ) * W / 4) / s0⌉₊; let s_top : ℝ := (2 : ℝ) ^ K_ann * s0
  obtain ⟨hstop_ge, hstop_le⟩ := dyadic_clog_bounds (by linarith : 0 < s0) (by positivity : 0 < (d : ℝ) * W / 4) (by linarith)
  change (d : ℝ) * W / 4 ≤ s_top at hstop_ge; change s_top ≤ 2 * ((d : ℝ) * W / 4) at hstop_le
  let ψ : ℕ → Ed d → ℝ := fun m => radCut u0 ((2 : ℝ) ^ m * s0)
  have hψ_all : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (ψ m) ∧ (∀ v, 0 ≤ ψ m v ∧ ψ m v ≤ 1) ∧
      (∀ v, ‖v - u0‖ ≤ (2 : ℝ) ^ m * s0 → ψ m v = 1) ∧ (∀ v, 2 * ((2 : ℝ) ^ m * s0) ≤ ‖v - u0‖ → ψ m v = 0) ∧
      (∀ k ≤ 2, ∀ v, ‖iteratedFDeriv ℝ k (ψ m) v‖ ≤ C_ψ * ((2 : ℝ) ^ m * s0) ^ (-(k : ℤ))) :=
    fun m => hrad u0 (mul_pos (pow_pos two_pos m) (by linarith))
  obtain ⟨hχD_s, _, hχD_1, hχD_0, hχD_bd⟩ := hrad z0 (show 0 < (d : ℝ) * W by positivity)
  let χD : Ed d → ℝ := radCut z0 ((d : ℝ) * W)
  have hpiece : ∀ {η : Ed d → ℝ} {c0 : Ed d} {t s_lo A_η : ℝ},
      ContDiff ℝ 2 η → T ≤ t → t ≤ R / 64 → ‖c0‖ + 4 * t ≤ R / 16 → 0 ≤ s_lo → 0 ≤ A_η →
      (∀ v, ‖v - c0‖ ≤ t → v ∈ ball (0 : Ed d) (R / 4)) → (∀ v, ‖v - u0‖ < s_lo → η v * g v = 0) →
      (∀ v, t < ‖v - c0‖ → η v = 0) → (∀ k ≤ 2, ∀ v, ‖iteratedFDeriv ℝ k η v‖ ≤ A_η * t ^ (-(k : ℤ))) →
      |ES (fun v => η v * g v)| ≤ C_bp * A_η * M * T ^ (d - 1) * log (2 * T) * ((t / T) ^ (d + 2) * exp (-s_lo ^ 2 / (64 * T ^ 2))) :=
    fun {η c0 t s_lo A_η} hη htT ht64 hc0 hsl hA hb4 hzi hzo hbd =>
      hCbp hN hx U z0 u0 c0 hW1 hdW hT1 htT ht64 hc0 hsl hM hA hg_cd hη hb4 hzi hzo hbd hg_bd
  have hu0_norm : ‖u0‖ ≤ ‖z0‖ + 2 * (d : ℝ) * W := by have htri := norm_add_le (u0 - z0) z0; rw [sub_add_cancel] at htri; linarith
  have hint_prod : ∀ η : Ed d → ℝ, Continuous η → IntegrableOn (fun v => η v * g v) D volume := fun η hη =>
    ((hη.continuousOn.mul (hg_cd.continuousOn.mono fun v hv => hcb_ball4 v (by rw [mem_closedBall, dist_eq_norm] at hv; nlinarith))).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set hD_sub_cb
  have hdecomp : ES g =
      ES (fun v => ψ 0 v * g v) +
      (∑ m ∈ Finset.range K_ann, ES (fun v => (ψ (m + 1) v - ψ m v) * g v)) +
      ES (fun v => ((1 - ψ K_ann v) * χD v) * g v) := by
    have hcongr : ∀ v ∈ D, g v = ψ 0 v * g v + (∑ m ∈ Finset.range K_ann, (ψ (m + 1) v - ψ m v) * g v) + ((1 - ψ K_ann v) * χD v) * g v := fun v hv => by
      rw [show χD v = 1 from hχD_1 v (by simpa [mem_closedBall, dist_eq_norm] using hD_sub_cb hv), mul_one, ← Finset.sum_mul, Finset.sum_range_sub (fun m => ψ m v) K_ann]; ring
    dsimp only [ES]; rw [eucSigned_congr (extBox_measurableSet d z0 W) hcongr]
    have hc0 := hint_prod (ψ 0) (hψ_all 0).1.continuous
    have hcs_each : ∀ m ∈ Finset.range K_ann, IntegrableOn (fun v => (ψ (m + 1) v - ψ m v) * g v) D volume :=
      fun m _ => hint_prod _ ((hψ_all (m + 1)).1.continuous.sub (hψ_all m).1.continuous)
    have hcs : IntegrableOn (fun v => ∑ m ∈ Finset.range K_ann, (ψ (m + 1) v - ψ m v) * g v) D volume := integrable_finsetSum _ hcs_each
    have hc0s : IntegrableOn (fun v => ψ 0 v * g v + ∑ m ∈ Finset.range K_ann, (ψ (m + 1) v - ψ m v) * g v) D volume := hc0.add hcs
    have hcr := hint_prod (fun v => (1 - ψ K_ann v) * χD v) ((continuous_const.sub (hψ_all K_ann).1.continuous).mul hχD_s.continuous)
    rw [eucSigned_add hc0s hcr, eucSigned_add hc0 hcs, eucSigned_finset_sum (Finset.range K_ann) (fun m v => (ψ (m + 1) v - ψ m v) * g v) hcs_each]
  have hxs0 : s0 / T = max 1 (r_min / T) := by
    dsimp [s0]; rcases le_total T r_min with h | h
    · rw [max_eq_right h, max_eq_right ((one_le_div hT_pos).mpr h)]
    · rw [max_eq_left h, max_eq_left ((div_le_one hT_pos).mpr h), div_self hT_pos.ne']
  have hp0_bd : |ES (fun v => ψ 0 v * g v)| ≤ C_p0 * B_out := by
    obtain ⟨h0cd, -, -, h00, h0bd⟩ := hrad u0 (by linarith : 0 < s0)
    have hψ0 : ψ 0 = radCut u0 s0 := by show radCut u0 ((2 : ℝ) ^ 0 * s0) = _; rw [pow_zero, one_mul]
    rw [hψ0]
    have hm : max (1 : ℝ) (((1 / 2 : ℝ)⁻¹) ^ 2) ≤ 32 := by norm_num
    have hb0 := hpiece (η := radCut u0 s0) (c0 := u0) (t := 2 * s0) (s_lo := r_min) (A_η := 32 * C_ψ)
      (cd2 h0cd) (by linarith) (by linarith) (by linarith) hrmin_nn (by positivity)
      (fun v hv => hcb_ball4 v (by have htri := norm_add_le (v - u0) (u0 - z0); rw [sub_add_sub_cancel] at htri; linarith))
      (fun v hv => by rw [hg_zero v hv, mul_zero]) (fun v hv => h00 v hv.le)
      (fun k hk v => (radCut_rescale_le (by linarith : 0 < s0) (by linarith : 0 < 2 * s0) (by linarith) (c := 1 / 2) (by norm_num) (by linarith) h0bd hk v).trans
        (mul_le_mul_of_nonneg_right (by have := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ C_ψ); linarith) (zpow_nonneg (by positivity) _)))
    have habs := annulus_p0_abs (p := d + 2) (c := 1 / 64) (by norm_num) hCpd1_pos (by positivity : 0 ≤ r_min / T) hCpd1
    rw [← hxs0, show -(1 / 64 : ℝ) * (r_min / T) ^ 2 = -r_min ^ 2 / (64 * T ^ 2) by ring,
      show -((1 / 64 : ℝ) / 4) * (r_min / T) ^ 2 = -r_min ^ 2 / (256 * T ^ 2) by ring,
      show 2 * (s0 / T) = 2 * s0 / T by ring] at habs
    exact hb0.trans ((mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by dsimp [C_p0, B_out, E_min]; ring))
  have hann_bd : ∀ m ∈ Finset.range K_ann, |ES (fun v => (ψ (m + 1) v - ψ m v) * g v)| ≤
      (C_bp * (32 * C_ψ) * (4 : ℝ) ^ (d + 2) * C_pd1 * B_out) * exp (-(1 / 256 : ℝ) * (4 : ℝ) ^ m) := fun m hm => by
    have hm_lt : m < K_ann := Finset.mem_range.mp hm; let s_lo : ℝ := (2 : ℝ) ^ m * s0
    have hslo_pos : 0 < (2 : ℝ) ^ m * s0 := mul_pos (pow_pos two_pos m) (by linarith)
    have h4slo_le : 4 * s_lo ≤ (d : ℝ) * W := by
      have h1 : (2 : ℝ) ^ (m + 1) * s0 ≤ s_top := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith)
      have h2 : 4 * s_lo = 2 * ((2 : ℝ) ^ (m + 1) * s0) := by dsimp [s_lo]; rw [pow_succ']; ring
      linarith
    have hbm := hpiece (η := fun v => ψ (m + 1) v - ψ m v) (c0 := u0) (t := 4 * s_lo) (s_lo := s_lo) (A_η := 32 * C_ψ)
      ((cd2 (hψ_all (m + 1)).1).sub (cd2 (hψ_all m).1))
      (by have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); dsimp [s_lo]; nlinarith)
      (by linarith) (by linarith) (by positivity) (by positivity)
      (fun v hv => hcb_ball4 v (by have htri := norm_add_le (v - u0) (u0 - z0); rw [sub_add_sub_cancel] at htri; linarith))
      (fun v hv => by rw [(hψ_all (m + 1)).2.2.1 v (by dsimp [s_lo] at hv; rw [pow_succ']; linarith), (hψ_all m).2.2.1 v hv.le, sub_self, zero_mul])
      (fun v hv => by rw [(hψ_all (m + 1)).2.2.2.1 v (by dsimp [s_lo] at hv; rw [pow_succ']; linarith), (hψ_all m).2.2.2.1 v (by dsimp [s_lo] at hv; linarith), sub_self])
      (fun k hk v => by
        have h2eq : (2 : ℝ) ^ (m + 1) * s0 = 2 * s_lo := by dsimp [s_lo]; rw [pow_succ']; ring
        simpa [ψ, h2eq] using radCut_diff_bd (z0 := u0) (C_ψ := C_ψ) (by positivity : 0 < s_lo) (by linarith) (h2eq ▸ (hψ_all (m + 1)).1) (hψ_all m).1
          (fun j hj u => h2eq ▸ (hψ_all (m + 1)).2.2.2.2 j hj u) (hψ_all m).2.2.2.2 hk v)
    have habs := annulus_m_abs (p := d + 2) (m := m) (c := 1 / 64) (x0 := s0 / T) (by norm_num) hCpd1_pos (by positivity : 0 ≤ r_min / T)
      ((le_max_left _ _).trans_eq hxs0.symm) ((le_max_right _ _).trans_eq hxs0.symm) hCpd1
    rw [show 4 * ((2 : ℝ) ^ m * (s0 / T)) = 4 * s_lo / T by dsimp [s_lo]; ring,
      show -(1 / 64 : ℝ) * ((2 : ℝ) ^ m * (s0 / T)) ^ 2 = -s_lo ^ 2 / (64 * T ^ 2) by dsimp only [s_lo]; ring,
      show -((1 / 64 : ℝ) / 4) * (r_min / T) ^ 2 = -r_min ^ 2 / (256 * T ^ 2) by ring,
      show -((1 / 64 : ℝ) / 4) = -(1 / 256 : ℝ) by norm_num] at habs
    exact hbm.trans ((mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by dsimp [B_out, E_min]; ring))
  have hrem_bd : |ES (fun v => ((1 - ψ K_ann v) * χD v) * g v)| ≤ C_rem * B_out := by
    let t_rem : ℝ := 2 * (d : ℝ) * W; have htrem_pos : 0 < t_rem := by positivity
    have h1sub_bd : ∀ k ≤ 2, ∀ v, ‖iteratedFDeriv ℝ k (fun w => 1 - ψ K_ann w) v‖ ≤ (64 * (1 + C_ψ)) * t_rem ^ (-(k : ℤ)) := fun k hk v => by
      have h1 := radCut_one_sub_bd (by positivity : 0 < s_top) htrem_pos hCψ_ge1 (c := 1 / 8) (by norm_num) (by dsimp [t_rem]; linarith)
        (hψ_all K_ann).2.1 (hψ_all K_ann).1 (hψ_all K_ann).2.2.2.2 hk v
      rw [show max (1 : ℝ) (((1 / 8 : ℝ)⁻¹) ^ 2) = 64 by norm_num] at h1; exact h1.trans_eq (by ring)
    have hχ_bd : ∀ k ≤ 2, ∀ v, ‖iteratedFDeriv ℝ k χD v‖ ≤ (4 * C_ψ) * t_rem ^ (-(k : ℤ)) := fun k hk v => by
      have h1 := radCut_rescale_le (by positivity : 0 < (d : ℝ) * W) htrem_pos (by linarith) (c := 1 / 2) (by norm_num) (by dsimp [t_rem]; linarith) hχD_bd hk v
      rw [show max (1 : ℝ) (((1 / 2 : ℝ)⁻¹) ^ 2) = 4 by norm_num] at h1; exact h1.trans_eq (by ring)
    have hη_prod : ∀ k ≤ 2, ∀ v, ‖iteratedFDeriv ℝ k (fun w => (1 - ψ K_ann w) * χD w) v‖ ≤ (4 * (64 * (1 + C_ψ)) * (4 * C_ψ)) * t_rem ^ (-(k : ℤ)) :=
      fun k hk v => norm_iteratedFDeriv_mul_scale_le (contDiff_const.sub (cd2 (hψ_all K_ann).1))
        (cd2 hχD_s) (by positivity) (by positivity) htrem_pos h1sub_bd hχ_bd hk v
    have hbr := hpiece (η := fun w => (1 - ψ K_ann w) * χD w) (c0 := z0) (t := t_rem) (s_lo := s_top)
      (A_η := 4 * (64 * (1 + C_ψ)) * (4 * C_ψ)) ((contDiff_const.sub (cd2 (hψ_all K_ann).1)).mul (cd2 hχD_s))
      (by dsimp [t_rem]; nlinarith [hTW, hd2, hW1]) (by dsimp [t_rem]; linarith) (by dsimp [t_rem]; linarith) (by positivity) (by positivity)
      (fun v hv => hcb_ball4 v (by dsimp [t_rem] at hv; linarith))
      (fun v hv => by rw [(hψ_all K_ann).2.2.1 v hv.le, sub_self, zero_mul, zero_mul])
      (fun v hv => by dsimp only [χD]; rw [hχD_0 v (by dsimp [t_rem] at hv; linarith), mul_zero]) hη_prod
    have habs := annulus_rem_abs (p := d + 2) (c := 1 / 64) (lam := 1 / 8) (by norm_num) (by norm_num) hCpd2_pos
      (by positivity : 0 ≤ r_min / T) (by positivity : 0 ≤ t_rem / T)
      (div_le_div_of_nonneg_right (hrmin_le.trans hstop_ge) hT_pos.le)
      (by rw [show (1 / 8 : ℝ) * (t_rem / T) = (t_rem / 8) / T by ring]; exact div_le_div_of_nonneg_right (by dsimp [t_rem]; linarith) hT_pos.le)
      hCpd2
    rw [show -(1 / 64 : ℝ) * (s_top / T) ^ 2 = -s_top ^ 2 / (64 * T ^ 2) by ring,
      show -((1 / 64 : ℝ) / 4) * (r_min / T) ^ 2 = -r_min ^ 2 / (256 * T ^ 2) by ring] at habs
    exact hbr.trans ((mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by dsimp [C_rem, B_out, E_min]; ring))
  have hsum_ann : |∑ m ∈ Finset.range K_ann, ES (fun v => (ψ (m + 1) v - ψ m v) * g v)| ≤ C_ann * B_out := by
    calc _ ≤ ∑ m ∈ Finset.range K_ann, |ES (fun v => (ψ (m + 1) v - ψ m v) * g v)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (C_bp * (32 * C_ψ) * (4 : ℝ) ^ (d + 2) * C_pd1 * B_out) *
            ∑ m ∈ Finset.range K_ann, exp (-(1 / 256 : ℝ) * (4 : ℝ) ^ m) := (Finset.sum_le_sum hann_bd).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ C_ann * B_out := (mul_le_mul_of_nonneg_left (sum_exp_neg_pow4_le (by norm_num) K_ann) (by positivity)).trans_eq (by dsimp [C_ann]; ring)
  change |ES g| ≤ _
  rw [hdecomp]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  dsimp [C_ba, B_out]; linarith

private lemma shellK_ext_box_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_eb > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (z0 u0 : Ed d) {W T r_sph K_mg : ℝ},
        1 ≤ W → (d : ℝ) * W ≤ R_scale d N / 128 → ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16 →
        ‖u0 - z0‖ ≤ 2 * (d : ℝ) * W → 1 ≤ T → T ≤ W → 0 ≤ r_sph → R_scale d N * r_sph ≤ (d : ℝ) * W / 2 →
        0 ≤ K_mg → ∀ {g1 : E d → ℝ}, ContDiff ℝ 2 g1 →
        (∀ w, ‖w - (eaUnitSphere d hd U ((R_scale d N)⁻¹ • u0)).1‖ < r_sph → g1 w = 0) →
        (∀ m ≤ 2, ∀ w : E d, ‖iteratedFDeriv ℝ m g1 w‖ ≤ K_mg * (R_scale d N / T) ^ m *
          exp (-(R_scale d N * ‖w - (eaUnitSphere d hd U ((R_scale d N)⁻¹ • u0)).1‖) ^ 2 / (8 * T ^ 2))) →
        |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (extBox d z0 W)
            (fun v => g1 (eaUnit d hd U ((R_scale d N)⁻¹ • v)))| ≤
          C_eb * K_mg * T ^ (d - 1) * log (2 * T) * exp (-(R_scale d N * r_sph) ^ 2 / (1024 * T ^ 2)) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  obtain ⟨C_ba, hCba_pos, hCba⟩ := box_signed_annulus_bound d hd
  obtain ⟨C_ch, hCch_pos, hCch⟩ := norm_iteratedFDeriv_comp_eaUnit_scale d hd
  refine ⟨C_ba * C_ch, by positivity, fun {N} hN {x} hx U z0 u0 {W T r_sph K_mg} hW1 hdW hz0 hu0z hT1 hTW hrs_nn hrs_le hKmg_nn {g1} hg1_cd hg1_zero hg1_bd => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega); have hT_pos : 0 < T := by linarith [hT1]
  have hu0_16 : ‖u0‖ < R / 16 := by have htri := norm_add_le (u0 - z0) z0; rw [sub_add_cancel] at htri; nlinarith [hd2, hW1, hz0, hu0z, htri]
  have hu0_le2 : ‖u0‖ ≤ R / 2 := by linarith [hu0_16, hR]
  have hu0'_le : ‖R⁻¹ • u0‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (mul_le_mul_of_nonneg_left hu0_le2 (inv_nonneg.mpr hR.le)).trans_eq (by field_simp [hR.ne'])
  let y0 : Sphere d := eaUnitSphere d hd U (R⁻¹ • u0)
  have hy0 : y0.1 = eaUnit d hd U (R⁻¹ • u0) := eaUnitSphere_val_of_le d hd U hu0'_le
  have hea_cd : ContDiffOn ℝ 2 (fun u : Ed d => eaUnit d hd U (R⁻¹ • u)) (ball 0 (R / 4)) := by
    have heq : (fun u : Ed d => eaUnit d hd U (R⁻¹ • u)) = fun u => R⁻¹ • eaMicro d hd U R u := funext fun u => by simp [eaMicro, inv_smul_smul₀ hR.ne']
    rw [heq]; exact ((eaMicro_contDiffOn d hd U hR).of_le (WithTop.coe_le_coe.mpr le_top)).const_smul R⁻¹ |>.mono (ball_subset_ball (by linarith [hR]))
  let g_box : Ed d → ℝ := fun v => g1 (eaUnit d hd U (R⁻¹ • v))
  have hmd : ∀ v : Ed d, ‖eaMicro d hd U R v - eaMicro d hd U R u0‖ = R * ‖eaUnit d hd U (R⁻¹ • v) - y0.1‖ := fun v => by
    unfold eaMicro; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hy0]
  have hgbox_zero : ∀ v : Ed d, ‖v - u0‖ < R * r_sph / 2 → g_box v = 0 := fun v hv => by
    have hv_le : ‖v‖ ≤ R / 2 := by
      have htri := norm_add_le (v - u0) u0; rw [sub_add_cancel] at htri; linarith [hv, hu0_16, hrs_le, hdW, hR, htri]
    have hdist : R * ‖eaUnit d hd U (R⁻¹ • v) - y0.1‖ ≤ 2 * ‖v - u0‖ := (hmd v).symm ▸ (eaMicro_bilipschitz d hd U hR hv_le hu0_le2).2
    exact hg1_zero _ (by nlinarith [hdist, hv, hR])
  have hgbox_bd : ∀ m ≤ 2, ∀ v ∈ ball (0 : Ed d) (R / 4),
      ‖iteratedFDeriv ℝ m g_box v‖ ≤ (C_ch * K_mg) * T ^ (-(m : ℤ)) * exp (-‖v - u0‖ ^ 2 / (64 * T ^ 2)) := fun m hm v hv => by
    have hv_le : ‖v‖ ≤ R / 2 := by rw [mem_ball, dist_zero_right] at hv; linarith [hv, hR]
    have hTR : T ≤ R := by nlinarith [hd2, hW1, hdW, hTW]
    have hch_v := hCch U (S := T) (M := K_mg * exp (-(R * ‖eaUnit d hd U (R⁻¹ • v) - y0.1‖) ^ 2 / (8 * T ^ 2)))
      (H := g1) hT_pos hTR (mul_nonneg hKmg_nn (exp_pos _).le) hv_le hg1_cd.contDiffAt (fun j hj => (hg1_bd j hj _).trans_eq (by ring)) m hm
    have hdist : (1 / 2 : ℝ) * ‖v - u0‖ ≤ R * ‖eaUnit d hd U (R⁻¹ • v) - y0.1‖ := (hmd v).symm ▸ (eaMicro_bilipschitz d hd U hR hv_le hu0_le2).1
    have hexp : exp (-(R * ‖eaUnit d hd U (R⁻¹ • v) - y0.1‖) ^ 2 / (8 * T ^ 2)) ≤ exp (-‖v - u0‖ ^ 2 / (64 * T ^ 2)) :=
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (show -(R * ‖eaUnit d hd U (R⁻¹ • v) - y0.1‖) ^ 2 ≤ -((1 / 2 : ℝ) * ‖v - u0‖) ^ 2 by
          nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / 2 * ‖v - u0‖) hdist 2]) (by positivity))).trans
        (by rw [show -((1 / 2 : ℝ) * ‖v - u0‖) ^ 2 / (8 * T ^ 2) = -‖v - u0‖ ^ 2 / (32 * T ^ 2) by ring]; exact exp_neg_div_le (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg T]))
    exact hch_v.trans (by
      calc _ ≤ C_ch * (K_mg * exp (-‖v - u0‖ ^ 2 / (64 * T ^ 2))) * T ^ (-(m : ℤ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hKmg_nn) hCch_pos.le) (zpow_nonneg hT_pos.le _)
        _ = _ := by ring)
  have hgbox_cd : ContDiffOn ℝ 2 g_box (ball 0 (R / 4)) := hg1_cd.comp_contDiffOn hea_cd
  have h := hCba hN hx U z0 u0 hW1 hdW hz0 hu0z hT1 hTW (by positivity : 0 ≤ R * r_sph / 2)
    (by dsimp only [R]; linarith [hrs_le]) (mul_nonneg hCch_pos.le hKmg_nn) hgbox_cd hgbox_zero hgbox_bd
  rw [show -(R * r_sph / 2) ^ 2 / (256 * T ^ 2) = -(R * r_sph) ^ 2 / (1024 * T ^ 2) by ring] at h
  exact h.trans_eq (by ring)

lemma shellK_ext_pot_G_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_pg > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (z0 u0 : Ed d) {W T r_sph A_cut M_G : ℝ},
        1 ≤ W → (d : ℝ) * W ≤ R_scale d N / 128 → ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16 →
        ‖u0 - z0‖ ≤ 2 * (d : ℝ) * W → 1 ≤ T → T ≤ W → 0 ≤ r_sph → R_scale d N * r_sph ≤ (d : ℝ) * W / 2 →
        0 ≤ A_cut → 0 ≤ M_G → ∀ {cut G : E d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) G → ContDiff ℝ 2 cut →
        (∀ ζ ∈ (eaMicroSph d N hd U (extBox d z0 W))ᶜ, cut ζ.1 = 1) →
        (∀ w, ‖w - (eaUnitSphere d hd U ((R_scale d N)⁻¹ • u0)).1‖ < r_sph → cut w = 0) →
        (∀ j ≤ 2, ∀ w, ‖iteratedFDeriv ℝ j cut w‖ ≤ A_cut * (R_scale d N / T) ^ j) →
        (∀ m ≤ 2, ∀ z : E d, ‖iteratedFDeriv ℝ m G z‖ ≤ M_G * T ^ (-(m : ℤ)) * exp (-(‖z‖ ^ 2) / (8 * T ^ 2))) →
        |potOnSphVec d N x (eaMicroSph d N hd U (extBox d z0 W))ᶜ G (eaUnitSphere d hd U ((R_scale d N)⁻¹ • u0)).1| ≤
          (C_pg * A_cut * log (2 * T) * exp (-(R_scale d N * r_sph) ^ 2 / (1024 * T ^ 2))) * M_G * T ^ (d - 1) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  obtain ⟨C_sa, hCsa_pos, hCsa⟩ := sphere_signed_annulus_bound d hd
  obtain ⟨C_eb, hCeb_pos, hCeb⟩ := shellK_ext_box_bound d hd
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(C_sa / log 2 + C_eb) * 4, by positivity, fun {N} hN {x} hx U z0 u0 {W T r_sph A_cut M_G} hW1 hdW hz0 hu0z hT1 hTW hrs_nn hrs_le hAcut hMG {cut G} hG_cd hcut_cd hcut_1 hcut_0 hcut_bd hG_bd => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega); have hT_pos : 0 < T := by linarith [hT1]
  have hTR : T ≤ R / 2 := by nlinarith [hd2, hW1, hdW, hTW]
  let D := extBox d z0 W; have hD_meas : MeasurableSet D := extBox_measurableSet d z0 W
  have hD_sub4 : D ⊆ ball 0 (R / 4) := fun u hu => by
    rw [mem_ball, dist_zero_right]
    have hcb : ‖u - z0‖ ≤ (d : ℝ) * W := by simpa [mem_closedBall, dist_eq_norm] using extBox_subset_closedBall d (by omega) z0 (by linarith [hW1]) hu
    have htri := norm_add_le (u - z0) z0; rw [sub_add_cancel] at htri; nlinarith [hd2, hW1, hz0, hcb, htri]
  let D_sph := eaMicroSph d N hd U D
  have hDsph_m : MeasurableSet D_sph := measurableSet_eaMicroSph d N hd (by omega) U hD_meas (hD_sub4.trans (ball_subset_ball (by linarith [hR])))
  let y0 : Sphere d := eaUnitSphere d hd U (R⁻¹ • u0)
  set E_sph := exp (-(R * r_sph) ^ 2 / (1024 * T ^ 2))
  have hEsph_pos : 0 < E_sph := exp_pos _
  let g1 : E d → ℝ := fun w => cut w * G (R • (y0.1 - w))
  have hg1_cd : ContDiff ℝ 2 g1 := hcut_cd.mul ((cd2 hG_cd).comp ((contDiff_const.sub contDiff_id).const_smul R))
  let K1 : E d → ℝ := fun z => cut (y0.1 - R⁻¹ • z) * G z
  have hK1_eq : ∀ w, K1 (R_scale d N • (y0.1 - w)) = g1 w := fun w => by dsimp [K1, g1, R]; rw [inv_smul_smul₀ hR.ne', sub_sub_cancel]
  have hK1_c : Continuous K1 := (hcut_cd.continuous.comp (continuous_const.sub (continuous_id.const_smul R⁻¹))).mul hG_cd.continuous
  have hpot_eq : potOnSphVec d N x D_sphᶜ G y0.1 = sphSigned d N x g1 -
      eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (fun v => g1 (eaUnit d hd U (R⁻¹ • v))) := by
    have hcongr_Ac : potOnSphVec d N x D_sphᶜ G y0.1 = potOnSphVec d N x D_sphᶜ K1 y0.1 := by
      unfold potOnSphVec; congr 1
      · let := Classical.decPred (fun j : Fin N => x j ∈ D_sphᶜ)
        exact Finset.sum_congr rfl fun j hj => by rw [hK1_eq]; dsimp [g1]; rw [hcut_1 (x j) (Finset.mem_filter.mp hj).2, one_mul]
      · congr 1; exact setIntegral_congr_fun hDsph_m.compl fun ζ hζ => by rw [hK1_eq]; dsimp [g1]; rw [hcut_1 ζ hζ, one_mul]
    rw [hcongr_Ac, potOnSphVec_compl_eq_sub x hDsph_m hK1_c y0.1, potOnSphVec_univ_eq_sphSigned,
      potOnSphVec_eaMicroSph_eq_eucSigned hd (by omega) U x hD_meas hD_sub4 hK1_c y0.1]
    simp_rw [hK1_eq]; rfl
  let K_mg : ℝ := 4 * A_cut * M_G
  have hKmg_nn : 0 ≤ K_mg := by dsimp [K_mg]; positivity
  have hg1_bd : ∀ m ≤ 2, ∀ w : E d, ‖iteratedFDeriv ℝ m g1 w‖ ≤ K_mg * (R / T) ^ m * exp (-(R * ‖w - y0.1‖) ^ 2 / (8 * T ^ 2)) := fun m hm w => by
    have hG_w : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun z => G (R • (y0.1 - z))) w‖ ≤
        (M_G * exp (-(R * ‖w - y0.1‖) ^ 2 / (8 * T ^ 2))) * (T / R) ^ (-(j : ℤ)) := fun j hj => by
      refine (norm_iteratedFDeriv_comp_neg_scale_le hG_cd hR y0.1 j w).trans ?_
      have hb := hG_bd j hj (R • (y0.1 - w)); rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, norm_sub_rev] at hb
      have hpow : R ^ j * T ^ (-(j : ℤ)) = (T / R) ^ (-(j : ℤ)) := by rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, div_pow, inv_div]; ring
      calc _ ≤ R ^ j * (M_G * T ^ (-(j : ℤ)) * exp (-(R * ‖w - y0.1‖) ^ 2 / (8 * T ^ 2))) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = M_G * exp (-(R * ‖w - y0.1‖) ^ 2 / (8 * T ^ 2)) * (R ^ j * T ^ (-(j : ℤ))) := by ring
        _ = _ := by rw [hpow]
    have hcut_w : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j cut w‖ ≤ A_cut * (T / R) ^ (-(j : ℤ)) := fun j hj => by
      have h := hcut_bd j hj w; rwa [show (R / T) ^ j = (T / R) ^ (-(j : ℤ)) by rw [zpow_neg, zpow_natCast, div_pow, div_pow, inv_div]] at h
    have hm' := norm_iteratedFDeriv_mul_pt_le hcut_cd.contDiffAt ((cd2 hG_cd).comp ((contDiff_const.sub contDiff_id).const_smul R)).contDiffAt
      hAcut (by positivity) (div_pos hT_pos hR) hcut_w hG_w hm
    rw [show (T / R) ^ (-(m : ℤ)) = (R / T) ^ m by rw [zpow_neg, zpow_natCast, div_pow, div_pow, inv_div]] at hm'
    exact hm'.trans_eq (by dsimp [K_mg]; ring)
  have hsph := hCsa hN hx y0 hT1 hTR hrs_nn (by nlinarith [hdW, hrs_le, hR]) hKmg_nn hg1_cd
    (fun w hw => by dsimp [g1]; rw [hcut_0 w hw, zero_mul])
    (fun m hm w => (hg1_bd m hm w).trans (mul_le_mul_of_nonneg_left
      (exp_neg_div_le (sq_nonneg (R * ‖w - y0.1‖)) (by positivity : 0 < 8 * T ^ 2) (by nlinarith [sq_nonneg T] : 8 * T ^ 2 ≤ 16 * T ^ 2)) (by positivity)))
  have hbox := hCeb hN hx U z0 u0 hW1 hdW hz0 hu0z hT1 hTW hrs_nn hrs_le hKmg_nn hg1_cd
    (fun w hw => by dsimp [g1]; rw [hcut_0 w hw, zero_mul]) hg1_bd
  have hexp_sph := exp_neg_div_le (sq_nonneg (R * r_sph)) (by positivity : 0 < 64 * T ^ 2) (by nlinarith [sq_nonneg T] : 64 * T ^ 2 ≤ 1024 * T ^ 2)
  have hsph' : |sphSigned d N x g1| ≤ (C_sa / log 2) * K_mg * T ^ (d - 1) * log (2 * T) * E_sph := by
    calc _ ≤ C_sa * K_mg * T ^ (d - 1) * E_sph := hsph.trans (mul_le_mul_of_nonneg_left hexp_sph (by positivity))
      _ ≤ (C_sa * K_mg * T ^ (d - 1) * E_sph) * (log (2 * T) / log 2) :=
          le_mul_of_one_le_right (by positivity) ((one_le_div hlog2_pos).mpr (log_le_log (by norm_num) (by linarith [hT1])))
      _ = _ := by ring
  rw [hpot_eq]; refine (abs_sub _ _).trans ?_; change _ ≤ _ * E_sph * M_G * T ^ (d - 1); dsimp only [K_mg, E_sph] at hsph' hbox ⊢; linarith [hsph', hbox]

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotential
