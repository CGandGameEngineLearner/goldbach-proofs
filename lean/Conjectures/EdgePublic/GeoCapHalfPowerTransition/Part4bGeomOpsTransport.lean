import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bGeomOpsAux

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea (surfMeasure)
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
  (sphereDiv ambDiv sphereGrad inner_sphereGrad_of_tangent eucDiv_integral_zero
   sphere_div_theorem tangentFrame tangentFrame_ortho)
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
  (α_ea β_ea δ_ea c_ea c_ea' delta_ea_spec delta_ea_pos delta_ea_le c_ea_pos c_ea'_pos
   alpha_ea_contDiffOn beta_ea_contDiffOn alpha_ea_zero beta_ea_zero alpha_ea_pos beta_ea_pos
   alpha_beta_ea_sq_sum eaPhi cosSq_sq eaChart eaChartInv eaModel z0 U0 z0_norm U0_orth_z0
   frameIso frameIso_apply_z0 frameIso_apply_U0 adjoint_U_apply_z adjoint_U_apply_U
   orth_decomp_amb eaChart_zero eaChart_norm eaChart_chord_dist eaChart_bilipschitz
   eaModel_contDiffOn eaModel_hasFDerivAt fderiv_eaChart_eq eaChart_eq_scale_frame
   eaChart_contDiff_bounds eaChartInv_eaChart eaChart_eaChartInv eaChartInv_contDiff_bounds
   eaChart_toSphere_integral_of_support eucDiv)
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
  (stressChi stressChi_contDiff stressChi_one_of_Icc stressChi_zero_of_two_le
   stressChi_nonneg stressChi_le_one radial_cutoff_contDiff radial_cutoff_iteratedFDeriv_bound
   iteratedFDeriv_const_zero_of_pos norm_iteratedFDeriv_smul_rescaled
   norm_iteratedFDeriv_comp_rescaled)
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools
  (contDiffOn_integral_finiteMeasure volume_real_ball_ed volume_real_unit_ball_ed_pos)

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bGeomOps

/-! ## Section 2a (continued): Scaling, Frame Independence, Smoothness of eaDeformVec -/

lemma eaDeformVec_scale {d : ℕ} (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d) {R : ℝ} (hR : 0 < R)
    (M : Amb d →L[ℝ] Amb d) (x : Amb d) :
    eaDeformVec d z U R M x = R • eaDeformVec d z U 1 M (R⁻¹ • x) := by
  dsimp only [eaDeformVec]; rw [eaChartInv_scale z U hR x]
  set u1 : Ed d := eaChartInv d z U 1 (R⁻¹ • x)
  rw [map_smul, map_smul, map_smul, map_smul]; congr 1
  let L_inv : Ed d →L[ℝ] Ed d := R⁻¹ • ContinuousLinearMap.id ℝ (Ed d)
  let L_mul : Ed d →L[ℝ] Ed d := R • ContinuousLinearMap.id ℝ (Ed d)
  have hfun : eaChart d z U R = R • (eaChart d z U 1 ∘ L_inv) := funext fun w => eaChart_scale z U hR w
  have hL_apply : L_inv (R • u1) = u1 := by simp [L_inv, smul_smul, mul_inv_cancel₀ hR.ne']
  have hfd_eq : fderiv ℝ (eaChart d z U R) (R • u1) = fderiv ℝ (eaChart d z U 1) u1 := by
    rw [hfun]
    by_cases hdiff : DifferentiableAt ℝ (eaChart d z U 1) u1
    · have h1 : HasFDerivAt (eaChart d z U 1) (fderiv ℝ (eaChart d z U 1) (L_inv (R • u1))) (L_inv (R • u1)) := by
        rw [hL_apply]; exact hdiff.hasFDerivAt
      rw [((h1.comp (R • u1) L_inv.hasFDerivAt).const_smul R).fderiv, hL_apply]
      refine ContinuousLinearMap.ext fun v => ?_; simp [L_inv, smul_smul, mul_inv_cancel₀ hR.ne']
    · have hndiff : ¬ DifferentiableAt ℝ (R • (eaChart d z U 1 ∘ L_inv)) (R • u1) := fun hd' => hdiff <| by
        have hcomp : eaChart d z U 1 = fun v => R⁻¹ • (R • (eaChart d z U 1 ∘ L_inv)) (L_mul v) :=
          funext fun v => by simp [L_inv, L_mul, smul_smul, inv_mul_cancel₀ hR.ne']
        rw [hcomp]; exact (hd'.comp u1 L_mul.differentiableAt).const_smul R⁻¹
      rw [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hndiff]
  rw [hfd_eq]

lemma eaDeformVec_frame_indep {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U₁ U₂ : Ed d →ₗᵢ[ℝ] Amb d} (hU₁ : ∀ u, ⟪U₁ u, z⟫_ℝ = 0) (hU₂ : ∀ u, ⟪U₂ u, z⟫_ℝ = 0)
    {R : ℝ} (hR : 0 < R) (M : Amb d →L[ℝ] Amb d) {x : Amb d} (hx : ‖x - R • z‖ < c_ea' d * R) :
    eaDeformVec d z U₁ R M x = eaDeformVec d z U₂ R M x := by
  let Q : Ed d →ₗᵢ[ℝ] Ed d :=
    { toLinearMap := (ContinuousLinearMap.adjoint U₂.toContinuousLinearMap).toLinearMap.comp U₁.toLinearMap
      norm_map' := fun u => by
        have hdec := orth_decomp_amb z hz U₂ hU₂ (U₁ u); rw [hU₁ u, zero_smul, zero_add] at hdec
        calc ‖ContinuousLinearMap.adjoint U₂.toContinuousLinearMap (U₁ u)‖
            = ‖U₂ (ContinuousLinearMap.adjoint U₂.toContinuousLinearMap (U₁ u))‖ := (U₂.norm_map _).symm
          _ = ‖U₁ u‖ := by rw [← hdec]
          _ = ‖u‖ := U₁.norm_map u }
  have hU₂Q : ∀ u : Ed d, U₂ (Q u) = U₁ u := fun u => by
    have hdec := orth_decomp_amb z hz U₂ hU₂ (U₁ u); rw [hU₁ u, zero_smul, zero_add] at hdec; exact hdec.symm
  have hQ_adj : ∀ y : Amb d, Q (ContinuousLinearMap.adjoint U₁.toContinuousLinearMap y) =
      ContinuousLinearMap.adjoint U₂.toContinuousLinearMap y := fun y => by
    conv_rhs => rw [orth_decomp_amb z hz U₁ hU₁ y]
    rw [map_add, map_smul, adjoint_U_apply_z z U₂ hU₂, smul_zero, zero_add]; rfl
  have hchart_eq : eaChart d z U₁ R = eaChart d z U₂ R ∘ Q :=
    funext fun u => by dsimp only [eaChart, Function.comp_apply]; rw [Q.norm_map u, hU₂Q u]
  have hinv_eq : eaChartInv d z U₂ R x = Q (eaChartInv d z U₁ R x) := by dsimp only [eaChartInv]; rw [← hQ_adj x, Q.norm_map, map_smul]
  set u₁ := eaChartInv d z U₁ R x; set u₂ := eaChartInv d z U₂ R x
  have hu₂_lt : ‖u₂‖ < c_ea d * R := eaChartInv_norm_lt_of_close hd hU₂ hR hx
  obtain ⟨_, _, hbd⟩ := eaChart_contDiff_bounds d hd 0
  have hdiff₂ : DifferentiableAt ℝ (eaChart d z U₂ R) (Q u₁) := by
    rw [← hinv_eq]
    exact ((hbd hz hU₂ hR (u := u₂) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hu₂_lt.le)).1).differentiableAt (by simp)
  have hfd : fderiv ℝ (eaChart d z U₁ R) u₁ = (fderiv ℝ (eaChart d z U₂ R) u₂).comp Q.toContinuousLinearMap := by
    rw [hchart_eq, (hdiff₂.hasFDerivAt.comp u₁ Q.toContinuousLinearMap.hasFDerivAt).fderiv, ← hinv_eq]
  dsimp only [eaDeformVec]
  change fderiv ℝ (eaChart d z U₁ R) u₁ (ContinuousLinearMap.adjoint U₁.toContinuousLinearMap (M (U₁ u₁))) =
    fderiv ℝ (eaChart d z U₂ R) u₂ (ContinuousLinearMap.adjoint U₂.toContinuousLinearMap (M (U₂ u₂)))
  rw [hfd, ContinuousLinearMap.comp_apply]
  change fderiv ℝ (eaChart d z U₂ R) u₂ (Q (ContinuousLinearMap.adjoint U₁.toContinuousLinearMap (M (U₁ u₁)))) = _
  rw [hQ_adj, ← hU₂Q u₁, ← hinv_eq]

private lemma eaModel_fderiv_orth {d : ℕ} (hd : 2 ≤ d) {u : Ed d} (hu : ‖u‖ < Real.sqrt (δ_ea d)) (w : Ed d) :
    ⟪fderiv ℝ (eaModel d) u w, eaModel d u⟫_ℝ = 0 := by
  have hu_mem : u ∈ Metric.ball (0 : Ed d) (Real.sqrt (δ_ea d)) := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hdiff : DifferentiableAt ℝ (eaModel d) u := (eaModel_hasFDerivAt d hd hu).differentiableAt
  have hnsq : HasFDerivAt (fun y : Amb d => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ (eaModel d u)) (eaModel d u) := by
    have h := (hasStrictFDerivAt_norm_sq (eaModel d u)).hasFDerivAt
    rwa [show (2 : ℕ) • innerSL ℝ (eaModel d u) = (2 : ℝ) • innerSL ℝ (eaModel d u) from
      ContinuousLinearMap.ext fun v => by simp [two_smul]] at h
  have hconst : ((fun y : Amb d => ‖y‖ ^ 2) ∘ eaModel d) =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu_mem) fun v hv => by
      simp only [Function.comp_apply]
      have hv' : ‖v‖ < Real.sqrt (δ_ea d) * 1 := by simpa [Metric.mem_ball, dist_zero_right] using hv
      dsimp only [eaModel]; rw [eaChart_norm d hd (z0_norm d) (U0_orth_z0 d) one_pos hv', one_pow]
  have hzero := (hnsq.comp u hdiff.hasFDerivAt).unique ((hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq hconst)
  have hval := congr_arg (fun L => L w) hzero
  change 2 * ⟪eaModel d u, fderiv ℝ (eaModel d) u w⟫_ℝ = 0 at hval
  rw [real_inner_comm] at hval; linarith

lemma eaDeformVec_tangent {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    (M : Amb d →L[ℝ] Amb d) {x : Amb d} (hx_norm : ‖x‖ = R) (hx_close : ‖x - R • z‖ < c_ea' d * R) :
    ⟪eaDeformVec d z U R M x, x⟫_ℝ = 0 := by
  have hinv := eaChart_eaChartInv d hd hz hUz hR hx_norm hx_close
  set u := eaChartInv d z U R x
  have hu_lt : ‖u‖ < Real.sqrt (δ_ea d) * R := lt_trans hinv.2 (by unfold c_ea; nlinarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)])
  have hw_lt : ‖R⁻¹ • u‖ < Real.sqrt (δ_ea d) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_iff₀ hR]; exact hu_lt
  dsimp only [eaDeformVec]; rw [fderiv_eaChart_eq d hd hz hUz hR hu_lt, ContinuousLinearMap.comp_apply]
  have hx_eq : x = R • frameIso d z hz U hUz (eaModel d (R⁻¹ • u)) := by
    rw [← hinv.1, eaChart_eq_scale_frame d z hz U hUz hR u]
  rw [hx_eq, real_inner_smul_right]
  change R * ⟪frameIso d z hz U hUz (fderiv ℝ (eaModel d) (R⁻¹ • u) _),
    frameIso d z hz U hUz (eaModel d (R⁻¹ • u))⟫_ℝ = 0
  rw [(frameIso d z hz U hUz).inner_map_map, eaModel_fderiv_orth hd hw_lt, mul_zero]

lemma eaDeformVec_linear_M {d : ℕ} (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d) (R : ℝ) (x : Amb d) :
    (∀ M₁ M₂ : Amb d →L[ℝ] Amb d, eaDeformVec d z U R (M₁ + M₂) x = eaDeformVec d z U R M₁ x + eaDeformVec d z U R M₂ x) ∧
    (∀ (c : ℝ) (M : Amb d →L[ℝ] Amb d), eaDeformVec d z U R (c • M) x = c • eaDeformVec d z U R M x) :=
  ⟨fun _ _ => by simp [eaDeformVec, map_add], fun _ _ => by simp [eaDeformVec, map_smul]⟩

noncomputable def modelInv (d : ℕ) (w : Ed d) : Ed d := eaChartInv d (z0 d) (U0 d) 1 (U0 d w)

lemma modelInv_eq_eaChartInv {d : ℕ} (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d) (x : Amb d) :
    eaChartInv d z U 1 x = modelInv d (ContinuousLinearMap.adjoint U.toContinuousLinearMap x) := by
  dsimp only [modelInv, eaChartInv]; rw [adjoint_U_apply_U]

lemma modelInv_zero (d : ℕ) : modelInv d 0 = 0 := by simp [modelInv, eaChartInv]

lemma modelInv_contDiffOn {d : ℕ} (hd : 2 ≤ d) :
    ContDiffOn ℝ ∞ (modelInv d) (Metric.ball (0 : Ed d) (c_ea' d)) := by
  obtain ⟨_, _, hinv_bd⟩ := eaChartInv_contDiff_bounds d hd 0
  intro w hw
  have hw_lt : ‖w‖ < c_ea' d := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hshift : modelInv d = fun v => eaChartInv d (z0 d) (U0 d) 1 (U0 d v + z0 d) := funext fun v => by
    dsimp only [modelInv, eaChartInv]; rw [map_add, adjoint_U_apply_z _ _ (U0_orth_z0 d), add_zero]
  rw [hshift]
  exact ((hinv_bd (z0_norm d) (U0_orth_z0 d) one_pos (x := U0 d w + z0 d) (by simp [(U0 d).norm_map, hw_lt.le])).1.comp w
    ((U0 d).toContinuousLinearMap.contDiff.add contDiff_const).contDiffAt).contDiffWithinAt

lemma modelInv_maps_ball {d : ℕ} (hd : 2 ≤ d) :
    Set.MapsTo (modelInv d) (Metric.ball (0 : Ed d) (c_ea' d)) (Metric.ball (0 : Ed d) (c_ea d)) := fun w hw => by
  simpa [modelInv, Metric.mem_ball, dist_zero_right] using
    eaChartInv_norm_lt_of_adj_lt hd (z0 d) (U0 d) one_pos (x := U0 d w)
      (by rw [adjoint_U_apply_U]; simpa [Metric.mem_ball, dist_zero_right] using hw)

noncomputable def modelFDeriv (d : ℕ) (w : Ed d) : Ed d →L[ℝ] Amb d := fderiv ℝ (eaModel d) (modelInv d w)

lemma modelFDeriv_contDiffOn {d : ℕ} (hd : 2 ≤ d) :
    ContDiffOn ℝ ∞ (modelFDeriv d) (Metric.ball (0 : Ed d) (c_ea' d)) := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (eaModel d)) (Metric.ball (0 : Ed d) (Real.sqrt (δ_ea d))) :=
    ((eaModel_contDiffOn d hd).fderivWithin Metric.isOpen_ball.uniqueDiffOn (by simp)).congr
      fun u hu => (fderivWithin_of_isOpen Metric.isOpen_ball hu).symm
  have hc_lt : c_ea d < Real.sqrt (δ_ea d) := by unfold c_ea; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)]
  exact hfd.comp (modelInv_contDiffOn hd) ((modelInv_maps_ball hd).mono_right (Metric.ball_subset_ball hc_lt.le))

lemma eaDeformVec_eq_model {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    (M : Amb d →L[ℝ] Amb d) {x : Amb d} (hx : ‖x - R • z‖ < c_ea' d * R) :
    let w := R⁻¹ • ContinuousLinearMap.adjoint U.toContinuousLinearMap x
    let L_M := (ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)
    eaDeformVec d z U R M x = R • frameIso d z hz U hUz (modelFDeriv d w (L_M (modelInv d w))) := by
  rw [eaDeformVec_scale z U hR M x]; congr 1
  have hx1 : ‖R⁻¹ • x - (1 : ℝ) • z‖ < c_ea' d * 1 := by
    rw [one_smul, mul_one, show R⁻¹ • x - z = R⁻¹ • (x - R • z) by rw [smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_iff₀ hR]; exact hx
  have hu1_lt : ‖eaChartInv d z U 1 (R⁻¹ • x)‖ < Real.sqrt (δ_ea d) * 1 := by
    have h1 := eaChartInv_norm_lt_of_close hd hUz one_pos hx1; unfold c_ea at h1; nlinarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)]
  dsimp only [eaDeformVec, modelFDeriv]; rw [fderiv_eaChart_eq d hd hz hUz one_pos hu1_lt]
  simp only [ContinuousLinearMap.comp_apply, inv_one, one_smul, modelInv_eq_eaChartInv, map_smul]; rfl

lemma eaDeformVec_contDiffOn {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R) (M : Amb d →L[ℝ] Amb d) :
    ContDiffOn ℝ ∞ (eaDeformVec d z U R M) (Metric.ball (R • z) (c_ea' d * R)) := by
  let J := frameIso d z hz U hUz
  let A : Amb d →L[ℝ] Ed d := R⁻¹ • ContinuousLinearMap.adjoint U.toContinuousLinearMap
  let L_M := (ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)
  have hmaps : Set.MapsTo A (Metric.ball (R • z) (c_ea' d * R)) (Metric.ball (0 : Ed d) (c_ea' d)) := fun x hx => by
    have hx' : ‖x - R • z‖ < c_ea' d * R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hAx : A x = R⁻¹ • ContinuousLinearMap.adjoint U.toContinuousLinearMap (x - R • z) := by
      change R⁻¹ • ContinuousLinearMap.adjoint U.toContinuousLinearMap x = _
      rw [map_sub, map_smul, adjoint_U_apply_z z U hUz, smul_zero, sub_zero]
    rw [Metric.mem_ball, dist_zero_right, hAx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_iff₀ hR]
    have hadj : ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact U.norm_toContinuousLinearMap_le
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hadj (norm_nonneg _))).trans_lt (by simpa using hx')
  have hcd := (J.toContinuousLinearMap.contDiff.comp_contDiffOn
    (((modelFDeriv_contDiffOn hd).comp A.contDiff.contDiffOn hmaps).clm_apply
      (L_M.contDiff.comp_contDiffOn ((modelInv_contDiffOn hd).comp A.contDiff.contDiffOn hmaps)))).const_smul R
  exact hcd.congr fun x hx => eaDeformVec_eq_model hd hz hUz hR M (by simpa [Metric.mem_ball, dist_eq_norm] using hx)

theorem eaDeformVec_contDiff_bounds {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {R : ℝ} (_ : 0 < R) (M : Amb d →L[ℝ] Amb d) {x : Amb d} (_ : ‖x - R • z‖ ≤ (c_ea' d / 2) * R),
        ContDiffAt ℝ ∞ (eaDeformVec d z U R M) x ∧
        ‖eaDeformVec d z U R M x‖ ≤ C * ‖M‖ * ‖x - R • z‖ ∧
        (∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j (eaDeformVec d z U R M) x‖ ≤ C * ‖M‖ * R ^ (1 - (j : ℝ))) := by
  have hc'_pos : 0 < c_ea' d := c_ea'_pos d hd
  have hsub : Metric.closedBall (0 : Ed d) (c_ea' d / 2) ⊆ Metric.ball (0 : Ed d) (c_ea' d) := Metric.closedBall_subset_ball (by linarith)
  have hex_bdd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Ed d → F},
      ContDiffOn ℝ ∞ g (Metric.ball (0 : Ed d) (c_ea' d)) → ∀ j : ℕ, ∃ Mj : ℝ, 0 ≤ Mj ∧
        ∀ w ∈ Metric.closedBall (0 : Ed d) (c_ea' d / 2), ‖iteratedFDeriv ℝ j g w‖ ≤ Mj := fun {F _ _ g} hg j => by
    have hcont : ContinuousOn (fun w => ‖iteratedFDeriv ℝ j g w‖) (Metric.closedBall (0 : Ed d) (c_ea' d / 2)) :=
      ((hg.continuousOn_iteratedFDerivWithin (m := j) (by simp) Metric.isOpen_ball.uniqueDiffOn).mono hsub).norm.congr
        fun w hw => by dsimp only; rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball (hsub hw)]
    obtain ⟨w0, _, hw0⟩ := (isCompact_closedBall (0 : Ed d) (c_ea' d / 2)).exists_isMaxOn ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hcont
    exact ⟨‖iteratedFDeriv ℝ j g w0‖, norm_nonneg _, fun w hw => hw0 hw⟩
  choose M1 hM1_nn hM1 using hex_bdd (modelFDeriv_contDiffOn hd)
  choose M2 hM2_nn hM2 using hex_bdd (modelInv_contDiffOn hd)
  set B1 : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), M1 i
  set B2 : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), M2 i
  set C : ℝ := (2 ^ k : ℝ) * B1 * B2 + M1 0 * M2 1
  have hB1_pos : 0 < B1 := by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (k + 1)) => hM1_nn i)]
  have hB2_pos : 0 < B2 := by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (k + 1)) => hM2_nn i)]
  have hM10 : 0 ≤ M1 0 := hM1_nn 0
  have hM21 : 0 ≤ M2 1 := hM2_nn 1
  refine ⟨C, by positivity, fun {z} hz {U} hUz {R} hR M {x} hx => ?_⟩
  have hx_lt : ‖x - R • z‖ < c_ea' d * R := by nlinarith
  have hcdAt := (eaDeformVec_contDiffOn hd hz hUz hR M).contDiffAt
    (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hx_lt))
  let J := frameIso d z hz U hUz
  let A : Amb d →L[ℝ] Ed d := R⁻¹ • ContinuousLinearMap.adjoint U.toContinuousLinearMap
  let L_M := (ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)
  have hadj_n : ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact U.norm_toContinuousLinearMap_le
  have hLM_n : ‖L_M‖ ≤ ‖M‖ :=
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hadj_n (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one)).trans
      (by have := U.norm_toContinuousLinearMap_le; nlinarith [norm_nonneg M])
  have hAx_norm : ‖A x‖ ≤ R⁻¹ * ‖x - R • z‖ := by
    have hAx : A x = R⁻¹ • ContinuousLinearMap.adjoint U.toContinuousLinearMap (x - R • z) := by
      change R⁻¹ • ContinuousLinearMap.adjoint U.toContinuousLinearMap x = _
      rw [map_sub, map_smul, adjoint_U_apply_z z U hUz, smul_zero, sub_zero]
    rw [hAx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact mul_le_mul_of_nonneg_left (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hadj_n (norm_nonneg _))).trans_eq (one_mul _)) (inv_nonneg.mpr hR.le)
  have hAx_mem : A x ∈ Metric.closedBall (0 : Ed d) (c_ea' d / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖A x‖ ≤ R⁻¹ * ‖x - R • z‖ := hAx_norm
      _ ≤ R⁻¹ * ((c_ea' d / 2) * R) := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hR.le)
      _ = c_ea' d / 2 := by field_simp [hR.ne']
  have hA_norm : ‖A‖ ≤ R⁻¹ := by dsimp only [A]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]; nlinarith [inv_pos.mpr hR]
  refine ⟨hcdAt, ?_, ?_⟩
  · rw [eaDeformVec_eq_model hd hz hUz hR M hx_lt, norm_smul, Real.norm_eq_abs, abs_of_pos hR, J.norm_map]
    change R * ‖modelFDeriv d (A x) (L_M (modelInv d (A x)))‖ ≤ C * ‖M‖ * ‖x - R • z‖
    have hmvt : ‖modelInv d (A x)‖ ≤ M2 1 * (R⁻¹ * ‖x - R • z‖) := by
      have h1 : ‖modelInv d (A x)‖ ≤ M2 1 * ‖A x‖ := by
        simpa [modelInv_zero] using Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := modelInv d) (C := M2 1)
          (s := Metric.closedBall (0 : Ed d) (c_ea' d / 2))
          (fun w hw => ((modelInv_contDiffOn hd).contDiffAt (Metric.isOpen_ball.mem_nhds (hsub hw))).differentiableAt (by simp))
          (fun w hw => by rw [← norm_iteratedFDeriv_one]; exact hM2 1 w hw)
          (convex_closedBall _ _) (Metric.mem_closedBall_self (by positivity)) hAx_mem
      exact h1.trans (mul_le_mul_of_nonneg_left hAx_norm hM21)
    have hf0 : ‖modelFDeriv d (A x)‖ ≤ M1 0 := by simpa [norm_iteratedFDeriv_zero] using hM1 0 (A x) hAx_mem
    have hM12_le : M1 0 * M2 1 ≤ C := by dsimp only [C]; linarith [show 0 ≤ (2 ^ k : ℝ) * B1 * B2 by positivity]
    calc R * ‖modelFDeriv d (A x) (L_M (modelInv d (A x)))‖
        ≤ R * (‖modelFDeriv d (A x)‖ * (‖L_M‖ * ‖modelInv d (A x)‖)) :=
          mul_le_mul_of_nonneg_left (((modelFDeriv d (A x)).le_opNorm _).trans (mul_le_mul_of_nonneg_left (L_M.le_opNorm _) (norm_nonneg _))) hR.le
      _ ≤ R * (M1 0 * (‖M‖ * (M2 1 * (R⁻¹ * ‖x - R • z‖)))) := by gcongr
      _ = (M1 0 * M2 1) * ‖M‖ * ‖x - R • z‖ := by field_simp [hR.ne']
      _ ≤ C * ‖M‖ * ‖x - R • z‖ := by gcongr
  · intro j _ hjk
    let hvec : Ed d → Amb d := fun w => modelFDeriv d w (L_M (modelInv d w))
    have hvec_cd : ContDiffOn ℝ ∞ hvec (Metric.ball (0 : Ed d) (c_ea' d)) :=
      (modelFDeriv_contDiffOn hd).clm_apply (L_M.contDiff.comp_contDiffOn (modelInv_contDiffOn hd))
    have hev : eaDeformVec d z U R M =ᶠ[𝓝 x] fun y => R • J ((hvec ∘ A) y) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hx_lt))
        fun y hy => eaDeformVec_eq_model hd hz hUz hR M (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    have hAx_ball : A x ∈ Metric.ball (0 : Ed d) (c_ea' d) := hsub hAx_mem
    have hcomp_cd : ContDiffAt ℝ j (fun y => J ((hvec ∘ A) y)) x :=
      ((J.toContinuousLinearMap.contDiff.contDiffAt.comp x
        ((hvec_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hAx_ball)).comp x A.contDiff.contDiffAt)).of_le (by simp))
    rw [iteratedFDeriv_const_smul_apply' (i := j) (a := R) (x := x) hcomp_cd, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    change R * ‖iteratedFDeriv ℝ j (⇑J ∘ (hvec ∘ A)) x‖ ≤ _
    rw [J.norm_iteratedFDeriv_comp_left]
    have hcomp_le := norm_iteratedFDeriv_comp_clm_le_of_open Metric.isOpen_ball hvec_cd A hA_norm hAx_ball (k := j) (by simp)
    have hvec_bd : ‖iteratedFDeriv ℝ j hvec (A x)‖ ≤ ((2 ^ k : ℝ) * B1 * B2) * ‖M‖ := by
      have hL_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun w => L_M (modelInv d w)) (A x)‖ ≤ (‖M‖ * B2) * (1 : ℝ) ^ (-(i : ℝ)) := fun i hi => by
        change ‖iteratedFDeriv ℝ i (⇑L_M ∘ modelInv d) (A x)‖ ≤ _
        rw [L_M.iteratedFDeriv_comp_left ((modelInv_contDiffOn hd).contDiffAt (Metric.isOpen_ball.mem_nhds hAx_ball)) (i := i) (by simp)]
        have hM2_le : M2 i ≤ B2 := by
          have := Finset.single_le_sum (fun l _ => hM2_nn l) (Finset.mem_range.mpr (by omega) : i ∈ Finset.range (k + 1)); dsimp only [B2]; linarith
        simpa using (L_M.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul hLM_n ((hM2 i (A x) hAx_mem).trans hM2_le) (norm_nonneg _) (norm_nonneg M))
      have hF_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (modelFDeriv d) (A x)‖ ≤ B1 * (1 : ℝ) ^ (-(i : ℝ)) := fun i hi => by
        have hM1_le : M1 i ≤ B1 := by
          have := Finset.single_le_sum (fun l _ => hM1_nn l) (Finset.mem_range.mpr (by omega) : i ∈ Finset.range (k + 1)); dsimp only [B1]; linarith
        simpa using (hM1 i (A x) hAx_mem).trans hM1_le
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        norm_iteratedFDerivWithin_clm_apply_rescaled Metric.isOpen_ball hAx_ball one_pos hB1_pos.le (by positivity)
          ((modelFDeriv_contDiffOn hd).of_le (by exact_mod_cast le_top))
          ((L_M.contDiff.comp_contDiffOn (modelInv_contDiffOn hd)).of_le (by exact_mod_cast le_top)) hF_bd hL_bd hjk
    have hpow : R * (R⁻¹) ^ j = R ^ (1 - (j : ℝ)) := by rw [Real.rpow_sub hR, Real.rpow_one, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
    have hCle : (2 ^ k : ℝ) * B1 * B2 ≤ C := by dsimp only [C]; linarith [mul_nonneg hM10 hM21]
    calc R * ‖iteratedFDeriv ℝ j (hvec ∘ A) x‖ ≤ R * (‖iteratedFDeriv ℝ j hvec (A x)‖ * (R⁻¹) ^ j) := mul_le_mul_of_nonneg_left hcomp_le hR.le
      _ ≤ R * ((C * ‖M‖) * (R⁻¹) ^ j) := by
          have h1 : ‖iteratedFDeriv ℝ j hvec (A x)‖ ≤ C * ‖M‖ := hvec_bd.trans (mul_le_mul_of_nonneg_right hCle (norm_nonneg M))
          gcongr
      _ = C * ‖M‖ * R ^ (1 - (j : ℝ)) := by rw [← hpow]; ring

/-! ## Section 2b: Transport Operators opL and opA -/

noncomputable def unitTangentFrame (d : ℕ) (z : Amb d) : Ed d →ₗᵢ[ℝ] Amb d := by
  classical exact if hz : z ∈ S d then tangentFrame ⟨z, hz⟩ else U0 d

lemma unitTangentFrame_ortho {d : ℕ} {z : Amb d} (hz : ‖z‖ = 1) (u : Ed d) :
    ⟪unitTangentFrame d z u, z⟫_ℝ = 0 := by
  classical
  have hzS : z ∈ S d := by simpa [S, Metric.mem_sphere, dist_zero_right] using hz
  simp only [unitTangentFrame, hzS, dite_true]
  exact tangentFrame_ortho ⟨z, hzS⟩ u

noncomputable def opL (d : ℕ) (x z : Amb d) (M : Amb d →L[ℝ] Amb d) : Amb d →L[ℝ] Amb d :=
  symTanDiff 1 (eaDeformVec d z (unitTangentFrame d z) 1 M) x

noncomputable def opA (d : ℕ) (x z : Amb d) (M : Amb d →L[ℝ] Amb d) : Amb d →L[ℝ] Amb d :=
  opL d x z (M - (tensorTrace M / (d : ℝ)) • tanId 1 z) + (tensorTrace M / (d : ℝ)) • tanId 1 x

lemma opL_eq_symTanDiff_anyFrame {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    (M : Amb d →L[ℝ] Amb d) {x : Amb d} (hx : ‖x - z‖ < c_ea' d) :
    opL d x z M = symTanDiff 1 (eaDeformVec d z U 1 M) x := by
  have hev : eaDeformVec d z (unitTangentFrame d z) 1 M =ᶠ[𝓝 x] eaDeformVec d z U 1 M :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hx))
      fun y hy => eaDeformVec_frame_indep hd hz (unitTangentFrame_ortho hz) hUz one_pos M
        (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  simp [opL, symTanDiff, hev.fderiv_eq]

lemma opL_eq_symTanDiff_scale {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    (M : Amb d →L[ℝ] Amb d) {x : Amb d} (hx : ‖x - R • z‖ < c_ea' d * R) :
    symTanDiff R (eaDeformVec d z U R M) x = opL d (R⁻¹ • x) z M := by
  have hx1 : ‖R⁻¹ • x - z‖ < c_ea' d := by
    rw [show R⁻¹ • x - z = R⁻¹ • (x - R • z) by rw [smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_iff₀ hR]; exact hx
  rw [opL_eq_symTanDiff_anyFrame hd hz hUz M hx1]
  have hdiff : DifferentiableAt ℝ (eaDeformVec d z U 1 M) (R⁻¹ • x) :=
    ((eaDeformVec_contDiffOn hd hz hUz one_pos M).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hx1))).differentiableAt (by simp)
  let Ls : Amb d →L[ℝ] Amb d := R⁻¹ • ContinuousLinearMap.id ℝ (Amb d)
  have hsc : eaDeformVec d z U R M = R • fun y => eaDeformVec d z U 1 M (Ls y) :=
    funext fun y => eaDeformVec_scale z U hR M y
  have hfd : fderiv ℝ (eaDeformVec d z U R M) x = fderiv ℝ (eaDeformVec d z U 1 M) (R⁻¹ • x) := by
    have h1 : HasFDerivAt (fun y => eaDeformVec d z U 1 M (Ls y))
        ((fderiv ℝ (eaDeformVec d z U 1 M) (R⁻¹ • x)).comp Ls) x :=
      hdiff.hasFDerivAt.comp x Ls.hasFDerivAt
    rw [hsc, (h1.const_smul R).fderiv]
    refine ContinuousLinearMap.ext fun v => ?_; simp [Ls, smul_smul, mul_inv_cancel₀ hR.ne']
  simp [symTanDiff, tanId_scale hR.ne', hfd]

lemma opL_isSymmTan {d : ℕ} {x z : Amb d} (hx : ‖x‖ = 1) (M : Amb d →L[ℝ] Amb d) :
    IsSymmTan 1 x (opL d x z M) := symTanDiff_isSymmTan hx one_pos _

lemma opA_isSymmTan {d : ℕ} {x z : Amb d} (hx : ‖x‖ = 1) (M : Amb d →L[ℝ] Amb d) :
    IsSymmTan 1 x (opA d x z M) :=
  isSymmTan_add (opL_isSymmTan hx _) (isSymmTan_smul _ (tanId_isSymmTan hx one_pos))

lemma opL_zero {d : ℕ} (x z : Amb d) : opL d x z 0 = 0 := by
  ext u; simp [opL, symTanDiff, show eaDeformVec d z (unitTangentFrame d z) 1 0 = fun _ => 0 by
    ext y; simp [eaDeformVec], fderiv_const_apply]

lemma opA_zero {d : ℕ} (x z : Amb d) : opA d x z 0 = 0 := by
  have hz0 : (0 : ℝ) • tanId 1 z = 0 := ContinuousLinearMap.ext fun _ => by simp
  have hx0 : (0 : ℝ) • tanId 1 x = 0 := ContinuousLinearMap.ext fun _ => by simp
  rw [opA, tensorTrace_zero, zero_div, hz0, hx0, sub_zero, opL_zero, add_zero]

lemma opL_linear_M {d : ℕ} (hd : 2 ≤ d) {x z : Amb d} (hz : ‖z‖ = 1) (hx : ‖x - z‖ < c_ea' d) :
    (∀ M₁ M₂ : Amb d →L[ℝ] Amb d, opL d x z (M₁ + M₂) = opL d x z M₁ + opL d x z M₂) ∧
    (∀ (c : ℝ) (M : Amb d →L[ℝ] Amb d), opL d x z (c • M) = c • opL d x z M) := by
  have hdiff : ∀ M : Amb d →L[ℝ] Amb d, DifferentiableAt ℝ (eaDeformVec d z (unitTangentFrame d z) 1 M) x := fun M =>
    ((eaDeformVec_contDiffOn hd hz (unitTangentFrame_ortho hz) one_pos M).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hx))).differentiableAt (by simp)
  constructor
  · intro M₁ M₂
    have hfd : fderiv ℝ (eaDeformVec d z (unitTangentFrame d z) 1 (M₁ + M₂)) x =
        fderiv ℝ (eaDeformVec d z (unitTangentFrame d z) 1 M₁) x +
        fderiv ℝ (eaDeformVec d z (unitTangentFrame d z) 1 M₂) x := by
      rw [show eaDeformVec d z (unitTangentFrame d z) 1 (M₁ + M₂) =
        eaDeformVec d z (unitTangentFrame d z) 1 M₁ + eaDeformVec d z (unitTangentFrame d z) 1 M₂ from
        funext fun y => (eaDeformVec_linear_M z _ 1 y).1 M₁ M₂, fderiv_add (hdiff M₁) (hdiff M₂)]
    ext u; simp only [opL, symTanDiff, hfd, map_add, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_add]; abel
  · intro c M
    have hfd : fderiv ℝ (eaDeformVec d z (unitTangentFrame d z) 1 (c • M)) x =
        c • fderiv ℝ (eaDeformVec d z (unitTangentFrame d z) 1 M) x := by
      rw [show eaDeformVec d z (unitTangentFrame d z) 1 (c • M) =
        c • eaDeformVec d z (unitTangentFrame d z) 1 M from
        funext fun y => (eaDeformVec_linear_M z _ 1 y).2 c M, fderiv_const_smul (hdiff M)]
    ext u
    simp only [opL, symTanDiff, hfd, map_smul, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_add]
    rw [smul_comm (1 / 2 : ℝ) c, smul_comm (1 / 2 : ℝ) c]

lemma opA_linear_M {d : ℕ} (hd : 2 ≤ d) {x z : Amb d} (hz : ‖z‖ = 1) (hx : ‖x - z‖ < c_ea' d) :
    (∀ M₁ M₂ : Amb d →L[ℝ] Amb d, opA d x z (M₁ + M₂) = opA d x z M₁ + opA d x z M₂) ∧
    (∀ (c : ℝ) (M : Amb d →L[ℝ] Amb d), opA d x z (c • M) = c • opA d x z M) := by
  have hL := opL_linear_M hd hz hx
  constructor
  · intro M₁ M₂; dsimp only [opA]
    rw [tensorTrace_add, add_div]
    have h1 : (tensorTrace M₁ / (d : ℝ) + tensorTrace M₂ / (d : ℝ)) • tanId 1 z =
        (tensorTrace M₁ / (d : ℝ)) • tanId 1 z + (tensorTrace M₂ / (d : ℝ)) • tanId 1 z :=
      ContinuousLinearMap.ext fun _ => by simp [add_smul]
    have h2 : (tensorTrace M₁ / (d : ℝ) + tensorTrace M₂ / (d : ℝ)) • tanId 1 x =
        (tensorTrace M₁ / (d : ℝ)) • tanId 1 x + (tensorTrace M₂ / (d : ℝ)) • tanId 1 x :=
      ContinuousLinearMap.ext fun _ => by simp [add_smul]
    rw [h1, h2,
      show M₁ + M₂ - ((tensorTrace M₁ / (d : ℝ)) • tanId 1 z + (tensorTrace M₂ / (d : ℝ)) • tanId 1 z) =
        (M₁ - (tensorTrace M₁ / (d : ℝ)) • tanId 1 z) + (M₂ - (tensorTrace M₂ / (d : ℝ)) • tanId 1 z) by abel, hL.1]
    abel
  · intro c M; dsimp only [opA]
    rw [tensorTrace_smul, mul_div_assoc, mul_smul, mul_smul,
      show c • M - c • ((tensorTrace M / (d : ℝ)) • tanId 1 z) =
        c • (M - (tensorTrace M / (d : ℝ)) • tanId 1 z) by rw [smul_sub],
      hL.2, smul_add]

lemma opL_tanId_eq_id {d : ℕ} (_hd : 2 ≤ d) {x z : Amb d} (hz : ‖z‖ = 1) (_hx : ‖x - z‖ < c_ea' d) :
    opL d x z (tanId 1 z) = opL d x z (ContinuousLinearMap.id ℝ (Amb d)) := by
  have heq : eaDeformVec d z (unitTangentFrame d z) 1 (tanId 1 z) =
      eaDeformVec d z (unitTangentFrame d z) 1 (ContinuousLinearMap.id ℝ (Amb d)) := funext fun y => by
    dsimp only [eaDeformVec]
    have htan : tanId 1 z (unitTangentFrame d z (eaChartInv d z (unitTangentFrame d z) 1 y)) =
        unitTangentFrame d z (eaChartInv d z (unitTangentFrame d z) 1 y) := by
      rw [tanId_apply, real_inner_comm, unitTangentFrame_ortho hz]; simp
    simp [htan]
  simp [opL, heq]

lemma opL_equivariant {d : ℕ} (hd : 2 ≤ d) {x z : Amb d} (hz : ‖z‖ = 1) (hx : ‖x - z‖ < c_ea' d)
    (J : Amb d ≃ₗᵢ[ℝ] Amb d) (M : Amb d →L[ℝ] Amb d) :
    opL d (J x) (J z) (J.toContinuousLinearMap.comp (M.comp J.symm.toContinuousLinearMap)) =
      J.toContinuousLinearMap.comp ((opL d x z M).comp J.symm.toContinuousLinearMap) := by
  let U := unitTangentFrame d z
  have hUz : ∀ u, ⟪U u, z⟫_ℝ = 0 := unitTangentFrame_ortho hz
  let JU : Ed d →ₗᵢ[ℝ] Amb d := J.toLinearIsometry.comp U
  have hJU : ∀ u, ⟪JU u, J z⟫_ℝ = 0 := fun u => by simpa [JU, J.inner_map_map] using hUz u
  have hJz : ‖J z‖ = 1 := by rw [J.norm_map, hz]
  have hJx : ‖J x - J z‖ < c_ea' d := by rw [← map_sub, J.norm_map]; exact hx
  rw [opL_eq_symTanDiff_anyFrame hd hJz hJU _ hJx]
  have hchart : eaChart d (J z) JU 1 = J ∘ eaChart d z U 1 := funext fun u => by
    dsimp only [eaChart, Function.comp_apply, JU]; simp [map_add, map_smul]
  have hadjJU : ContinuousLinearMap.adjoint JU.toContinuousLinearMap =
      (ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp J.symm.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun y => ext_inner_right ℝ fun u => by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_left]
      change ⟪y, J (U u)⟫_ℝ = ⟪J.symm y, U u⟫_ℝ
      rw [← J.symm.inner_map_map, J.symm_apply_apply]
  have hinv : ∀ y, eaChartInv d (J z) JU 1 (J y) = eaChartInv d z U 1 y := fun y => by
    dsimp only [eaChartInv]; rw [hadjJU, ContinuousLinearMap.comp_apply]; simp
  have hJc : ∀ y : Amb d, J.toContinuousLinearMap y = J y := fun _ => rfl
  have hJsc : ∀ y : Amb d, J.symm.toContinuousLinearMap y = J.symm y := fun _ => rfl
  have hdeform : eaDeformVec d (J z) JU 1 (J.toContinuousLinearMap.comp (M.comp J.symm.toContinuousLinearMap)) =
      fun y => J (eaDeformVec d z U 1 M (J.symm y)) := funext fun y => by
    have hinv' : eaChartInv d (J z) JU 1 y = eaChartInv d z U 1 (J.symm y) := by
      have := hinv (J.symm y); rwa [J.apply_symm_apply] at this
    dsimp only [eaDeformVec]
    rw [hinv', hadjJU, ContinuousLinearMap.comp_apply]
    simp only [JU, LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      ContinuousLinearMap.comp_apply, hJc, hJsc, J.symm_apply_apply]
    set u := eaChartInv d z U 1 (J.symm y)
    have hfd_c : fderiv ℝ (eaChart d (J z) JU 1) u = J.toContinuousLinearMap.comp (fderiv ℝ (eaChart d z U 1) u) := by
      rw [hchart]
      by_cases hdi : DifferentiableAt ℝ (eaChart d z U 1) u
      · exact (J.toContinuousLinearMap.hasFDerivAt.comp u hdi.hasFDerivAt).fderiv
      · have hnd : ¬ DifferentiableAt ℝ (⇑J ∘ eaChart d z U 1) u := fun h => hdi <| by
          rw [show eaChart d z U 1 = ⇑J.symm ∘ (⇑J ∘ eaChart d z U 1) by ext w; simp]
          exact J.symm.toContinuousLinearMap.differentiableAt.comp u h
        rw [fderiv_zero_of_not_differentiableAt hdi, fderiv_zero_of_not_differentiableAt hnd, ContinuousLinearMap.comp_zero]
    rw [hfd_c, ContinuousLinearMap.comp_apply, hJc]
  have hdiff_v : DifferentiableAt ℝ (eaDeformVec d z U 1 M) x :=
    ((eaDeformVec_contDiffOn hd hz hUz one_pos M).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hx))).differentiableAt (by simp)
  have hfd_v : fderiv ℝ (eaDeformVec d (J z) JU 1 (J.toContinuousLinearMap.comp (M.comp J.symm.toContinuousLinearMap))) (J x) =
      J.toContinuousLinearMap.comp ((fderiv ℝ (eaDeformVec d z U 1 M) x).comp J.symm.toContinuousLinearMap) := by
    rw [hdeform]
    have h1 : HasFDerivAt (fun y => eaDeformVec d z U 1 M (J.symm y))
        ((fderiv ℝ (eaDeformVec d z U 1 M) x).comp J.symm.toContinuousLinearMap) (J x) := by
      have h2 : HasFDerivAt (eaDeformVec d z U 1 M) (fderiv ℝ (eaDeformVec d z U 1 M) x) (J.symm (J x)) := by
        rw [J.symm_apply_apply]; exact hdiff_v.hasFDerivAt
      exact h2.comp (J x) J.symm.toContinuousLinearMap.hasFDerivAt
    exact (J.toContinuousLinearMap.hasFDerivAt.comp (J x) h1).fderiv
  have htanJ : tanId 1 (J x) = J.toContinuousLinearMap.comp ((tanId 1 x).comp J.symm.toContinuousLinearMap) :=
    ContinuousLinearMap.ext fun y => by
      simp only [tanId_apply, ContinuousLinearMap.comp_apply, hJc, hJsc, map_sub, map_smul, J.apply_symm_apply]
      rw [show ⟪J x, y⟫_ℝ = ⟪x, J.symm y⟫_ℝ by rw [← J.symm.inner_map_map, J.symm_apply_apply]]
  have hadjJ : ContinuousLinearMap.adjoint (J.toContinuousLinearMap.comp
      ((fderiv ℝ (eaDeformVec d z U 1 M) x).comp J.symm.toContinuousLinearMap)) =
      J.toContinuousLinearMap.comp
        ((ContinuousLinearMap.adjoint (fderiv ℝ (eaDeformVec d z U 1 M) x)).comp J.symm.toContinuousLinearMap) :=
    ContinuousLinearMap.ext fun y => ext_inner_right ℝ fun w => by
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp only [ContinuousLinearMap.comp_apply, hJc, hJsc]
      rw [← J.symm.inner_map_map y, J.symm_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
        ← J.inner_map_map (ContinuousLinearMap.adjoint _ _) (J.symm w), J.apply_symm_apply]
  ext u
  simp only [symTanDiff, opL, hfd_v, hadjJ, htanJ, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    hJc, hJsc, J.symm_apply_apply, map_smul, map_add]; rfl

lemma opA_equivariant {d : ℕ} (hd : 2 ≤ d) {x z : Amb d} (hz : ‖z‖ = 1) (hx : ‖x - z‖ < c_ea' d)
    (J : Amb d ≃ₗᵢ[ℝ] Amb d) (M : Amb d →L[ℝ] Amb d) :
    opA d (J x) (J z) (J.toContinuousLinearMap.comp (M.comp J.symm.toContinuousLinearMap)) =
      J.toContinuousLinearMap.comp ((opA d x z M).comp J.symm.toContinuousLinearMap) := by
  have hJc : ∀ y : Amb d, J.toContinuousLinearMap y = J y := fun _ => rfl
  have hJsc : ∀ y : Amb d, J.symm.toContinuousLinearMap y = J.symm y := fun _ => rfl
  have htr : tensorTrace (J.toContinuousLinearMap.comp (M.comp J.symm.toContinuousLinearMap)) = tensorTrace M := by
    let e := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
    have htr' : ∀ A : Amb d →L[ℝ] Amb d, tensorTrace A = LinearMap.trace ℝ (Amb d) A.toLinearMap := fun A => by
      rw [LinearMap.trace_eq_matrix_trace ℝ e, Matrix.trace, tensorTrace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, show e i = EuclideanSpace.single i (1 : ℝ) by ext k; simp [e],
        EuclideanSpace.inner_single_right]; simp [e]
    rw [htr', htr', show (J.toContinuousLinearMap.comp (M.comp J.symm.toContinuousLinearMap)).toLinearMap =
        (J.toLinearMap.comp M.toLinearMap) * J.symm.toLinearMap from rfl,
      LinearMap.trace_mul_comm, show J.symm.toLinearMap * (J.toLinearMap.comp M.toLinearMap) = M.toLinearMap by ext v; simp]
  have htanJ : ∀ p : Amb d, tanId 1 (J p) = J.toContinuousLinearMap.comp ((tanId 1 p).comp J.symm.toContinuousLinearMap) :=
    fun p => ContinuousLinearMap.ext fun y => by
      simp only [tanId_apply, ContinuousLinearMap.comp_apply, hJc, hJsc, map_sub, map_smul, J.apply_symm_apply]
      rw [show ⟪J p, y⟫_ℝ = ⟪p, J.symm y⟫_ℝ by rw [← J.symm.inner_map_map, J.symm_apply_apply]]
  dsimp only [opA]; rw [htr, htanJ z, htanJ x]
  have hsub : J.toContinuousLinearMap.comp (M.comp J.symm.toContinuousLinearMap) -
      (tensorTrace M / (d : ℝ)) • J.toContinuousLinearMap.comp ((tanId 1 z).comp J.symm.toContinuousLinearMap) =
      J.toContinuousLinearMap.comp ((M - (tensorTrace M / (d : ℝ)) • tanId 1 z).comp J.symm.toContinuousLinearMap) := by
    ext v; simp
  rw [hsub, opL_equivariant hd hz hx J]
  ext v; simp

private lemma eucDiv_ed_integral_zero {d : ℕ} (hd : 1 ≤ d) {W : Ed d → Ed d}
    (hW : ContDiff ℝ 1 W) (hsupp : HasCompactSupport W) :
    ∫ u : Ed d, eucDiv d W u = 0 := by
  let e : Fin d ≃ Fin ((d - 1) + 1) := finCongr (by omega)
  let I : Ed d ≃ₗᵢ[ℝ] Amb (d - 1) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let W' : Amb (d - 1) → Amb (d - 1) := fun y => I (W (I.symm y))
  have hW'_cd : ContDiff ℝ 1 W' := I.toContinuousLinearMap.contDiff.comp (hW.comp I.symm.toContinuousLinearMap.contDiff)
  have hW'_supp : HasCompactSupport W' :=
    (hsupp.comp_homeomorph I.symm.toHomeomorph).comp_left (g := I) (map_zero I)
  have hdiv : ∀ u : Ed d, eucDiv d W u = ambDiv W' (I u) := fun u => by
    unfold eucDiv ambDiv
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have hcoord : (fun y : Amb (d - 1) => W' y (e i)) = (fun x : Ed d => W x i) ∘ I.symm := funext fun y => by
      simp [W', I, LinearIsometryEquiv.piLpCongrLeft]
    have hdiff : DifferentiableAt ℝ (fun x : Ed d => W x i) (I.symm (I u)) := by
      rw [I.symm_apply_apply]
      exact (((EuclideanSpace.proj i : Ed d →L[ℝ] ℝ).contDiff.comp hW).differentiable one_ne_zero u)
    have hIsc : ∀ y : Amb (d - 1), I.symm.toContinuousLinearMap y = I.symm y := fun _ => rfl
    rw [hcoord, (hdiff.hasFDerivAt.comp (I u) I.symm.toContinuousLinearMap.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, I.symm_apply_apply, hIsc]
    congr 1
    have hIs : I (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single (e i) (1 : ℝ) := by
      ext k; simp [I, LinearIsometryEquiv.piLpCongrLeft, EuclideanSpace.single, Pi.single_apply, e.symm_apply_eq]
    rw [← hIs, I.symm_apply_apply]
  have hmp := I.measurePreserving
  calc ∫ u : Ed d, eucDiv d W u = ∫ u : Ed d, ambDiv W' (I u) := integral_congr_ae (Eventually.of_forall hdiv)
    _ = ∫ y : Amb (d - 1), ambDiv W' y := hmp.integral_comp I.toHomeomorph.measurableEmbedding (ambDiv W')
    _ = 0 := eucDiv_integral_zero hW'_cd hW'_supp

private lemma continuousOn_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {s : Set α} (t : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) : ContinuousOn (fun x => ∑ i ∈ t, f i x) s := by
  classical induction t using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    rw [show (fun x => ∑ i ∈ insert a t, f i x) = f a + fun x => ∑ i ∈ t, f i x from
      funext fun x => Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (t : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ t, Continuous (f i)) : Continuous (fun x => ∑ i ∈ t, f i x) := by
  classical induction t using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    rw [show (fun x => ∑ i ∈ insert a t, f i x) = f a + fun x => ∑ i ∈ t, f i x from
      funext fun x => Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma opL_trace_zero_integral_eq_zero {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {M : Amb d →L[ℝ] Amb d} (hM : IsSymmTan 1 z M) (htr : tensorTrace M = 0)
    (f : Amb d → ℝ) (hf : ContDiff ℝ 1 f) (rf : ℝ) (hrf_lt : rf < c_ea' d / 2)
    (hf_supp : ∀ y, rf ≤ ‖y - z‖ → f y = 0) :
    ∫ y : S d, f y.1 * sphereDiv 1 (eaDeformVec d z (unitTangentFrame d z) 1 M) y.1 ∂(surfMeasure d) = 0 := by
  classical
  let U := unitTangentFrame d z
  have hUz : ∀ u, ⟪U u, z⟫_ℝ = 0 := unitTangentFrame_ortho hz
  let v := eaDeformVec d z U 1 M
  have hv_cd : ContDiffOn ℝ ∞ v (Metric.ball z (c_ea' d)) := by
    simpa using eaDeformVec_contDiffOn hd hz hUz one_pos M
  let bumpOut : ContDiffBump z := ⟨c_ea' d / 2, 3 * c_ea' d / 4, by linarith [c_ea'_pos d hd], by linarith [c_ea'_pos d hd]⟩
  let v_glob : Amb d → Amb d := fun y => if y ∈ Metric.ball z (c_ea' d) then bumpOut y • v y else 0
  have hv_glob_cd : ContDiff ℝ 1 v_glob := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : ‖y - z‖ < 7 * c_ea' d / 8
    · have hyb : y ∈ Metric.ball z (c_ea' d) := by rw [Metric.mem_ball, dist_eq_norm]; linarith [c_ea'_pos d hd]
      have hev : v_glob =ᶠ[𝓝 y] fun w => bumpOut w • v w :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hyb) fun w hw => by simp only [v_glob, hw, ite_true]
      exact (((bumpOut.contDiff (n := 1)).contDiffAt.smul ((hv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hyb)).of_le (by simp))).congr_of_eventuallyEq hev)
    · push Not at hy
      have hev : v_glob =ᶠ[𝓝 y] fun _ => (0 : Amb d) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
          (show 3 * c_ea' d / 4 < ‖y - z‖ by linarith [c_ea'_pos d hd])) fun w hw => by
          dsimp only [v_glob]; split_ifs with hwb
          · rw [bumpOut.zero_of_le_dist (by rw [dist_eq_norm]; exact le_of_lt hw), zero_smul]
          · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hv_glob_tan : ∀ y : S d, ⟪v_glob ((1 : ℝ) • (y : Amb d)), (y : Amb d)⟫_ℝ = 0 := fun y => by
    rw [one_smul]; dsimp only [v_glob]; split_ifs with hyb
    · rw [real_inner_smul_left, eaDeformVec_tangent hd hz hUz one_pos M (mem_sphere_zero_iff_norm.mp y.2)
        (by simpa [Metric.mem_ball, dist_eq_norm] using hyb), mul_zero]
    · simp
  have hv_glob_eq : ∀ y ∈ Metric.ball z (c_ea' d / 2), v_glob =ᶠ[𝓝 y] v := fun y hy =>
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun w hw => by
      have hwb : w ∈ Metric.ball z (c_ea' d) := Metric.ball_subset_ball (by linarith [c_ea'_pos d hd]) hw
      simp only [v_glob, hwb, ite_true, bumpOut.one_of_mem_closedBall (Metric.ball_subset_closedBall hw), one_smul]
  let L_M : Ed d →L[ℝ] Ed d := (ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)
  have htr_LM : ∑ i : Fin d, (L_M (EuclideanSpace.single i 1)) i = 0 := by
    have h1 := tensorTrace_eq_sum_frame hz hUz M
    rw [htr, hM.2, inner_zero_left, zero_add] at h1
    rw [← h1.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ⟪M (U (EuclideanSpace.single i 1)), U (EuclideanSpace.single i 1)⟫_ℝ =
        ⟪L_M (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
      dsimp only [L_M]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [h2, EuclideanSpace.inner_single_right]; simp
  have hf_supp_grad : ∀ y, rf < ‖y - z‖ → f y = 0 ∧ sphereGrad 1 f y = 0 := fun y hy => by
    have hev : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hy)
        fun w hw => hf_supp w (le_of_lt hw)
    exact ⟨hf_supp y (le_of_lt hy), by simp [sphereGrad, Part1bStereoAndDiv.ambGrad, hev.fderiv_eq, fderiv_const_apply]⟩
  have hdiv_thm := sphere_div_theorem one_pos hf hv_glob_cd hv_glob_tan
  simp only [one_smul] at hdiv_thm
  have hcont_t1 : Continuous (fun y : S d => ⟪sphereGrad 1 f y.1, v_glob y.1⟫_ℝ) := by
    have hcd_ag : Continuous (Part1bStereoAndDiv.ambGrad f) :=
      (InnerProductSpace.toDual ℝ (Amb d)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
    have hsg_cont : Continuous (sphereGrad 1 f) := by
      unfold sphereGrad
      exact hcd_ag.sub (((continuous_const (y := (1 : ℝ) ^ (-2 : ℤ))).mul (hcd_ag.inner continuous_id)).smul continuous_id)
    exact (hsg_cont.comp continuous_subtype_val).inner (hv_glob_cd.continuous.comp continuous_subtype_val)
  have hcont_t2 : Continuous (fun y : S d => f y.1 * sphereDiv 1 v_glob y.1) := by
    have hamb_g : Continuous (ambDiv v_glob) := continuous_sum' _ fun i _ =>
      ((((EuclideanSpace.proj i : Amb d →L[ℝ] ℝ).contDiff.comp hv_glob_cd).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hdiv_g : Continuous (sphereDiv 1 v_glob) := by
      unfold sphereDiv
      exact hamb_g.sub ((continuous_const (y := (1 : ℝ) ^ (-2 : ℤ))).mul (((hv_glob_cd.continuous_fderiv one_ne_zero).clm_apply continuous_id).inner continuous_id))
    exact (hf.continuous.comp continuous_subtype_val).mul (hdiv_g.comp continuous_subtype_val)
  rw [integral_add (hcont_t1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcont_t2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hdiv_thm
  have heq_t1 : ∫ y : S d, ⟪sphereGrad 1 f y.1, v_glob y.1⟫_ℝ ∂(surfMeasure d) =
      ∫ y : S d, ⟪sphereGrad 1 f y.1, v y.1⟫_ℝ ∂(surfMeasure d) :=
    integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only
      by_cases hy : ‖y.1 - z‖ < c_ea' d / 2
      · rw [(hv_glob_eq y.1 (by simpa [Metric.mem_ball, dist_eq_norm] using hy)).eq_of_nhds]
      · push Not at hy; simp [(hf_supp_grad y.1 (lt_of_lt_of_le hrf_lt hy)).2])
  have heq_t2 : ∫ y : S d, f y.1 * sphereDiv 1 v_glob y.1 ∂(surfMeasure d) =
      ∫ y : S d, f y.1 * sphereDiv 1 v y.1 ∂(surfMeasure d) :=
    integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only
      by_cases hy : ‖y.1 - z‖ < c_ea' d / 2
      · have hev := hv_glob_eq y.1 (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
        have hamb_eq : ambDiv v_glob y.1 = ambDiv v y.1 := Finset.sum_congr rfl fun i _ => by
          have hevi : (fun w => v_glob w i) =ᶠ[𝓝 y.1] fun w => v w i := hev.mono fun w hw => by simp [hw]
          rw [hevi.fderiv_eq]
        simp [sphereDiv, hamb_eq, hev.fderiv_eq]
      · push Not at hy; simp [(hf_supp_grad y.1 (lt_of_lt_of_le hrf_lt hy)).1])
  rw [heq_t1, heq_t2] at hdiv_thm
  have hgrad_zero : ∫ y : S d, ⟪sphereGrad 1 f y.1, v y.1⟫_ℝ ∂(surfMeasure d) = 0 := by
    let hfun : Amb d → ℝ := fun y => if ‖y‖ = 1 ∧ ‖y - z‖ < c_ea' d / 2 then ⟪sphereGrad 1 f y, v y⟫_ℝ else 0
    have hh_eq : ∀ y : S d, ⟪sphereGrad 1 f y.1, v y.1⟫_ℝ = hfun ((1 : ℝ) • y.1) := fun y => by
      have hy1 : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
      rw [one_smul]; dsimp only [hfun]; split_ifs with hcond
      · rfl
      · have hge : c_ea' d / 2 ≤ ‖y.1 - z‖ := not_lt.mp fun hlt => hcond ⟨hy1, hlt⟩
        simp [(hf_supp_grad y.1 (lt_of_lt_of_le hrf_lt hge)).2]
    have hh_supp : ∀ y : Amb d, y ∉ eaChart d z U 1 '' Metric.ball (0 : Ed d) (c_ea d * 1) → hfun y = 0 := fun y hy => by
      dsimp only [hfun]; split_ifs with hcond
      · exfalso; apply hy
        have hinv := eaChart_eaChartInv d hd hz hUz one_pos hcond.1 (by rw [one_smul, mul_one]; linarith [c_ea'_pos d hd, hcond.2])
        exact ⟨eaChartInv d z U 1 y, by simpa [Metric.mem_ball, dist_zero_right] using hinv.2, hinv.1⟩
      · rfl
    have hpull := eaChart_toSphere_integral_of_support d hd hz hUz one_pos hh_supp
    simp only [one_pow, one_mul, mul_one] at hpull
    simp_rw [hh_eq]; dsimp only [S, surfMeasure]; rw [hpull]
    let W : Ed d → Ed d := fun u => (if u ∈ Metric.ball (0 : Ed d) (c_ea d) then f (eaChart d z U 1 u) else 0) • L_M u
    have hchart_cd : ContDiffOn ℝ ∞ (eaChart d z U 1) (Metric.ball (0 : Ed d) (c_ea d)) := by
      have hsub : eaChart d z U 1 = fun u => frameIso d z hz U hUz (eaModel d u) :=
        funext fun u => by simpa using eaChart_eq_scale_frame d z hz U hUz one_pos u
      rw [hsub]
      exact (frameIso d z hz U hUz).toContinuousLinearMap.contDiff.comp_contDiffOn
        ((eaModel_contDiffOn d hd).mono (Metric.ball_subset_ball (by unfold c_ea; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)])))
    have hW_out : ∀ u : Ed d, 2 * rf < ‖u‖ → W u = 0 := fun u hu => by
      dsimp only [W]; split_ifs with hub
      · have hbil := (eaChart_bilipschitz d hd hz hUz one_pos
          (Metric.ball_subset_closedBall (by simpa using hub)) (Metric.mem_closedBall_self (by linarith [c_ea_pos d hd]))).1
        rw [sub_zero, eaChart_zero d hd, one_smul] at hbil
        rw [hf_supp _ (by linarith), zero_smul]
      · rw [zero_smul]
    have hW_cd : ContDiff ℝ 1 W := by
      rw [contDiff_iff_contDiffAt]; intro u
      by_cases hu : ‖u‖ < c_ea d
      · have hub : u ∈ Metric.ball (0 : Ed d) (c_ea d) := by simpa [Metric.mem_ball, dist_zero_right] using hu
        have hev : W =ᶠ[𝓝 u] fun w => f (eaChart d z U 1 w) • L_M w :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hub) fun w hw => by simp only [W, hw, ite_true]
        exact ((hf.contDiffAt.comp u ((hchart_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hub)).of_le (by simp))).smul
          L_M.contDiff.contDiffAt).congr_of_eventuallyEq hev
      · push Not at hu
        have h2rf : 2 * rf < ‖u‖ := by unfold c_ea' at hrf_lt; linarith [c_ea_pos d hd]
        have hev : W =ᶠ[𝓝 u] fun _ => (0 : Ed d) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds h2rf) fun w hw => hW_out w hw
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hW_supp : HasCompactSupport W :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Ed d) (max (2 * rf) 0 + 1)) fun u hu => by
        rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
        exact hu (hW_out u (by linarith [le_max_left (2 * rf) 0]))
    have hdiv_W : ∀ u ∈ Metric.ball (0 : Ed d) (c_ea d), hfun (eaChart d z U 1 u) = eucDiv d W u := fun u hu => by
      have hu_lt : ‖u‖ < Real.sqrt (δ_ea d) := by
        have : ‖u‖ < c_ea d := by simpa [Metric.mem_ball, dist_zero_right] using hu
        unfold c_ea at this; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)]
      have hp_norm : ‖eaChart d z U 1 u‖ = 1 := eaChart_norm d hd hz hUz one_pos (by simpa using hu_lt)
      have hW_ev : W =ᶠ[𝓝 u] fun w => f (eaChart d z U 1 w) • L_M w :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun w hw => by simp only [W, hw, ite_true]
      have hdiv_eq : eucDiv d W u = fderiv ℝ (f ∘ eaChart d z U 1) u (L_M u) := by
        have hfp_diff : DifferentiableAt ℝ (f ∘ eaChart d z U 1) u :=
          (hf.differentiable one_ne_zero _).comp u ((hchart_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt (by simp))
        have hcoord : ∀ i : Fin d, fderiv ℝ (fun w => W w i) u (EuclideanSpace.single i 1) =
            fderiv ℝ (f ∘ eaChart d z U 1) u (EuclideanSpace.single i 1) * (L_M u) i +
            f (eaChart d z U 1 u) * (L_M (EuclideanSpace.single i 1)) i := fun i => by
          have hevi : (fun w => W w i) =ᶠ[𝓝 u]
              (f ∘ eaChart d z U 1) * ⇑((EuclideanSpace.proj i : Ed d →L[ℝ] ℝ).comp L_M) :=
            hW_ev.mono fun w hw => by simp [hw]
          rw [hevi.fderiv_eq, (hfp_diff.hasFDerivAt.mul (((EuclideanSpace.proj i : Ed d →L[ℝ] ℝ).comp L_M).hasFDerivAt)).fderiv]
          simp; ring
        unfold eucDiv; simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum, htr_LM, mul_zero, add_zero]
        have hLM_exp : L_M u = ∑ i : Fin d, ((L_M u) i) • EuclideanSpace.single i (1 : ℝ) := by
          ext j; simp [EuclideanSpace.single, Pi.single_apply]
        conv_rhs => rw [hLM_exp, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      rw [hdiv_eq]
      have hv_eq : v (eaChart d z U 1 u) = fderiv ℝ (eaChart d z U 1) u (L_M u) := by
        dsimp only [v, eaDeformVec, L_M]
        rw [eaChartInv_eaChart d hd z hUz one_pos (by simpa [Metric.mem_closedBall, dist_zero_right] using (Metric.mem_ball.mp hu).le)]
        rfl
      have hcomp_fd : fderiv ℝ (f ∘ eaChart d z U 1) u (L_M u) = fderiv ℝ f (eaChart d z U 1 u) (v (eaChart d z U 1 u)) := by
        rw [hv_eq, ((hf.differentiable one_ne_zero _).hasFDerivAt.comp u
          ((hchart_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt).fderiv,
          ContinuousLinearMap.comp_apply]
      rw [hcomp_fd]
      dsimp only [hfun]; split_ifs with hcond
      · rw [inner_sphereGrad_of_tangent f (eaDeformVec_tangent hd hz hUz one_pos M hp_norm (by rw [one_smul, mul_one]; linarith [c_ea'_pos d hd, hcond.2]))]
      · have hge : c_ea' d / 2 ≤ ‖eaChart d z U 1 u - z‖ := not_lt.mp fun hlt => hcond ⟨hp_norm, hlt⟩
        have hg0 := (hf_supp_grad _ (lt_of_lt_of_le hrf_lt hge)).2
        have hfd0 : fderiv ℝ f (eaChart d z U 1 u) (v (eaChart d z U 1 u)) = 0 := by
          have hvt : ⟪v (eaChart d z U 1 u), eaChart d z U 1 u⟫_ℝ = 0 := by
            rw [hv_eq, fderiv_eaChart_eq d hd hz hUz one_pos (by simpa using hu_lt), ContinuousLinearMap.comp_apply,
              show eaChart d z U 1 u = frameIso d z hz U hUz (eaModel d u) by simpa using eaChart_eq_scale_frame d z hz U hUz one_pos u]
            change ⟪frameIso d z hz U hUz (fderiv ℝ (eaModel d) (1⁻¹ • u) (L_M u)), frameIso d z hz U hUz (eaModel d u)⟫_ℝ = 0
            rw [inv_one, one_smul, (frameIso d z hz U hUz).inner_map_map, eaModel_fderiv_orth hd hu_lt]
          rw [← inner_sphereGrad_of_tangent f hvt, hg0, inner_zero_left]
        exact hfd0.symm
    rw [setIntegral_congr_fun measurableSet_ball hdiv_W]
    have hdiv_out : ∀ u ∉ Metric.ball (0 : Ed d) (c_ea d), eucDiv d W u = 0 := fun u hu => by
      have hgt : 2 * rf < ‖u‖ := by
        simp only [Metric.mem_ball, dist_zero_right, not_lt] at hu; unfold c_ea' at hrf_lt; linarith [c_ea_pos d hd]
      have hev : W =ᶠ[𝓝 u] fun _ => (0 : Ed d) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun w hw => hW_out w hw
      unfold eucDiv; refine Finset.sum_eq_zero fun i _ => ?_
      have hevi : (fun w => W w i) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := hev.mono fun w hw => by simp [hw]
      simp [hevi.fderiv_eq, fderiv_const_apply]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_out]
    exact eucDiv_ed_integral_zero (by omega) hW_cd hW_supp
  linarith

theorem opL_trace_zero {d : ℕ} (hd : 2 ≤ d) {x z : Amb d} (hz : ‖z‖ = 1) (hx : ‖x‖ = 1)
    (hxz : ‖x - z‖ < c_ea' d / 2) {M : Amb d →L[ℝ] Amb d}
    (hM : IsSymmTan 1 z M) (htr : tensorTrace M = 0) :
    tensorTrace (opL d x z M) = 0 := by
  classical
  let U := unitTangentFrame d z
  have hUz : ∀ u, ⟪U u, z⟫_ℝ = 0 := unitTangentFrame_ortho hz
  let v := eaDeformVec d z U 1 M
  have hv_cd : ContDiffOn ℝ ∞ v (Metric.ball z (c_ea' d)) := by
    simpa using eaDeformVec_contDiffOn hd hz hUz one_pos M
  have hx_ball : x ∈ Metric.ball z (c_ea' d) := by rw [Metric.mem_ball, dist_eq_norm]; linarith [c_ea'_pos d hd]
  have hv_diff : ∀ y ∈ Metric.ball z (c_ea' d), DifferentiableAt ℝ v y := fun y hy =>
    (hv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  change tensorTrace (symTanDiff 1 v x) = 0
  rw [tensorTrace_symTanDiff_eq_sphereDiv hx one_pos (hv_diff x hx_ball)]
  have hdiv_cont : ContinuousOn (sphereDiv 1 v) (Metric.ball z (c_ea' d)) := by
    have hfd_cont : ContinuousOn (fderiv ℝ v) (Metric.ball z (c_ea' d)) :=
      ((hv_cd.fderivWithin Metric.isOpen_ball.uniqueDiffOn (m := 0) (by simp)).continuousOn).congr
        fun y hy => (fderivWithin_of_isOpen Metric.isOpen_ball hy).symm
    have heq : ∀ y ∈ Metric.ball z (c_ea' d), sphereDiv 1 v y =
        (∑ i : Fin (d + 1), ⟪fderiv ℝ v y (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ) -
        ⟪fderiv ℝ v y y, y⟫_ℝ := fun y hy => by
      have hamb : ambDiv v y = ∑ i : Fin (d + 1), ⟪fderiv ℝ v y (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ :=
        Finset.sum_congr rfl fun i _ => by
          have hp := ((EuclideanSpace.proj i : Amb d →L[ℝ] ℝ).hasFDerivAt).comp y (hv_diff y hy).hasFDerivAt
          change fderiv ℝ (⇑(EuclideanSpace.proj i : Amb d →L[ℝ] ℝ) ∘ v) y (EuclideanSpace.single i 1) = _
          rw [hp.fderiv, ContinuousLinearMap.comp_apply, EuclideanSpace.inner_single_right]; simp
      simp [sphereDiv, hamb]
    have hsum_c : ContinuousOn (fun y : Amb d => ∑ i : Fin (d + 1),
        ⟪fderiv ℝ v y (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ) (Metric.ball z (c_ea' d)) :=
      continuousOn_sum' Finset.univ fun i _ =>
        (hfd_cont.clm_apply (continuousOn_const (c := (EuclideanSpace.single i (1 : ℝ) : Amb d)))).inner
          (continuousOn_const (c := (EuclideanSpace.single i (1 : ℝ) : Amb d)))
    exact (hsum_c.sub ((hfd_cont.clm_apply continuousOn_id).inner continuousOn_id)).congr heq
  let bumpOut : ContDiffBump z := ⟨c_ea' d / 2, 3 * c_ea' d / 4, by linarith [c_ea'_pos d hd], by linarith [c_ea'_pos d hd]⟩
  let v_glob : Amb d → Amb d := fun y => if y ∈ Metric.ball z (c_ea' d) then bumpOut y • v y else 0
  have hv_glob_cd : ContDiff ℝ 1 v_glob := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : ‖y - z‖ < 7 * c_ea' d / 8
    · have hyb : y ∈ Metric.ball z (c_ea' d) := by rw [Metric.mem_ball, dist_eq_norm]; linarith [c_ea'_pos d hd]
      have hev : v_glob =ᶠ[𝓝 y] fun w => bumpOut w • v w :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hyb) fun w hw => by simp only [v_glob, hw, ite_true]
      exact (((bumpOut.contDiff (n := 1)).contDiffAt.smul ((hv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hyb)).of_le (by simp))).congr_of_eventuallyEq hev)
    · push Not at hy
      have hev : v_glob =ᶠ[𝓝 y] fun _ => (0 : Amb d) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
          (show 3 * c_ea' d / 4 < ‖y - z‖ by linarith [c_ea'_pos d hd])) fun w hw => by
          dsimp only [v_glob]; split_ifs with hwb
          · rw [bumpOut.zero_of_le_dist (by rw [dist_eq_norm]; exact le_of_lt hw), zero_smul]
          · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hv_glob_eq : ∀ y ∈ Metric.ball z (c_ea' d / 2), v_glob =ᶠ[𝓝 y] v := fun y hy =>
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun w hw => by
      have hwb : w ∈ Metric.ball z (c_ea' d) := Metric.ball_subset_ball (by linarith [c_ea'_pos d hd]) hw
      simp only [v_glob, hwb, ite_true, bumpOut.one_of_mem_closedBall (Metric.ball_subset_closedBall hw), one_smul]
  by_contra hne
  have hsign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * sphereDiv 1 v x := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨s, _, hs_pos⟩ := hsign
  have hcont_at : ContinuousAt (fun y => s * sphereDiv 1 v y) x :=
    continuousAt_const.mul (hdiv_cont.continuousAt (Metric.isOpen_ball.mem_nhds hx_ball))
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.eventually_nhds_iff.mp
    (hcont_at.eventually (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hs_pos)))
  set rOut : ℝ := min (δ1 / 2) ((c_ea' d / 2 - ‖x - z‖) / 2)
  have hrOut_pos : 0 < rOut := lt_min (by positivity) (by linarith)
  let b : ContDiffBump x := ⟨rOut / 2, rOut, by positivity, by linarith⟩
  have hb_supp : ∀ y, (‖x - z‖ + rOut) ≤ ‖y - z‖ → b y = 0 := fun y hy =>
    b.zero_of_le_dist (by
      have htri : ‖y - z‖ ≤ ‖y - x‖ + ‖x - z‖ := by have := norm_add_le (y - x) (x - z); simpa [sub_add_sub_cancel] using this
      rw [dist_eq_norm]; linarith)
  have hzero_b := opL_trace_zero_integral_eq_zero hd hz hM htr (fun y => s * b y)
    (contDiff_const.mul (b.contDiff (n := 1))) (‖x - z‖ + rOut)
    (by have : rOut ≤ (c_ea' d / 2 - ‖x - z‖) / 2 := min_le_right _ _; linarith)
    (fun y hy => by rw [hb_supp y hy, mul_zero])
  let gfun : Amb d → ℝ := fun y => if ‖y‖ = 1 ∧ ‖y - z‖ < c_ea' d / 2 then (s * b y) * sphereDiv 1 v y else 0
  have hg_eq : ∀ y : S d, (s * b y.1) * sphereDiv 1 v y.1 = gfun ((1 : ℝ) • y.1) := fun y => by
    have hy1 : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    rw [one_smul]; dsimp only [gfun]; split_ifs with hcond
    · rfl
    · have hge : ‖x - z‖ + rOut ≤ ‖y.1 - z‖ := by
        have : rOut ≤ (c_ea' d / 2 - ‖x - z‖) / 2 := min_le_right _ _
        have : c_ea' d / 2 ≤ ‖y.1 - z‖ := not_lt.mp fun hlt => hcond ⟨hy1, hlt⟩
        linarith
      rw [hb_supp y.1 hge, mul_zero, zero_mul]
  have hg_supp : ∀ y : Amb d, y ∉ eaChart d z U 1 '' Metric.ball (0 : Ed d) (c_ea d * 1) → gfun y = 0 := fun y hy => by
    dsimp only [gfun]; split_ifs with hcond
    · exfalso; apply hy
      have hinv := eaChart_eaChartInv d hd hz hUz one_pos hcond.1 (by rw [one_smul, mul_one]; linarith [c_ea'_pos d hd, hcond.2])
      exact ⟨eaChartInv d z U 1 y, by simpa [Metric.mem_ball, dist_zero_right] using hinv.2, hinv.1⟩
    · rfl
  have hpull := eaChart_toSphere_integral_of_support d hd hz hUz one_pos hg_supp
  simp only [one_pow, one_mul, mul_one] at hpull
  change ∫ y : S d, (s * b y.1) * sphereDiv 1 v y.1 ∂(surfMeasure d) = 0 at hzero_b
  simp_rw [hg_eq] at hzero_b; dsimp only [S, surfMeasure] at hzero_b; rw [hpull] at hzero_b
  have hpos_int : 0 < ∫ u in Metric.ball (0 : Ed d) (c_ea d), gfun (eaChart d z U 1 u) := by
    have hnn : ∀ u ∈ Metric.ball (0 : Ed d) (c_ea d), 0 ≤ gfun (eaChart d z U 1 u) := fun u _ => by
      dsimp only [gfun]; split_ifs with hcond
      · by_cases hbx : ‖eaChart d z U 1 u - x‖ < rOut
        · have hsd : 0 < s * sphereDiv 1 v (eaChart d z U 1 u) :=
            hδ1 (lt_of_lt_of_le (by rwa [dist_eq_norm]) (lt_of_le_of_lt (min_le_left _ _) (by linarith)).le)
          rw [show s * b (eaChart d z U 1 u) * sphereDiv 1 v (eaChart d z U 1 u) =
            b (eaChart d z U 1 u) * (s * sphereDiv 1 v (eaChart d z U 1 u)) by ring]
          exact mul_nonneg b.nonneg hsd.le
        · push Not at hbx; rw [b.zero_of_le_dist (by rwa [dist_eq_norm]), mul_zero, zero_mul]
      · exact le_rfl
    have hchart_c : ContinuousOn (eaChart d z U 1) (Metric.ball (0 : Ed d) (c_ea d)) := by
      have hsub : eaChart d z U 1 = fun u => frameIso d z hz U hUz (eaModel d u) :=
        funext fun u => by simpa using eaChart_eq_scale_frame d z hz U hUz one_pos u
      rw [hsub]
      exact (frameIso d z hz U hUz).continuous.comp_continuousOn
        ((eaModel_contDiffOn d hd).continuousOn.mono (Metric.ball_subset_ball (by unfold c_ea; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)])))
    have hinv_x := eaChart_eaChartInv d hd hz hUz one_pos hx (by rw [one_smul, mul_one]; linarith [c_ea'_pos d hd])
    set ux : Ed d := eaChartInv d z U 1 x
    have hux_ball : ux ∈ Metric.ball (0 : Ed d) (c_ea d) := by simpa [Metric.mem_ball, dist_zero_right] using hinv_x.2
    have hcont_ux : ContinuousAt (fun u => (s * b (eaChart d z U 1 u)) * sphereDiv 1 v (eaChart d z U 1 u)) ux := by
      have hc1 := hchart_c.continuousAt (Metric.isOpen_ball.mem_nhds hux_ball)
      exact ((continuousAt_const.mul (b.continuous.continuousAt.comp hc1))).mul
        ((hdiv_cont.continuousAt (Metric.isOpen_ball.mem_nhds (by rw [hinv_x.1]; exact hx_ball))).comp hc1)
    have hval_ux : 0 < (s * b (eaChart d z U 1 ux)) * sphereDiv 1 v (eaChart d z U 1 ux) := by
      rw [hinv_x.1, b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), mul_one]; exact hs_pos
    have hev_ux : ∀ᶠ u in 𝓝 ux, u ∈ Metric.ball (0 : Ed d) (c_ea d) ∧
        eaChart d z U 1 u ∈ Metric.ball z (c_ea' d / 2) ∧
        0 < (s * b (eaChart d z U 1 u)) * sphereDiv 1 v (eaChart d z U 1 u) :=
      Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hux_ball)
        (Filter.Eventually.and
          ((hchart_c.continuousAt (Metric.isOpen_ball.mem_nhds hux_ball)).eventually
            (Metric.isOpen_ball.mem_nhds (show eaChart d z U 1 ux ∈ Metric.ball z (c_ea' d / 2) by
              rw [hinv_x.1, Metric.mem_ball, dist_eq_norm]; exact hxz)))
          (hcont_ux.eventually (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hval_ux))))
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hev_ux
    have hint_g : IntegrableOn (fun u => gfun (eaChart d z U 1 u)) (Metric.ball (0 : Ed d) (c_ea d)) volume := by
      have hbd_c : ContinuousOn (fun u => (s * b (eaChart d z U 1 u)) * sphereDiv 1 v_glob (eaChart d z U 1 u))
          (Metric.closedBall (0 : Ed d) (c_ea d)) := by
        have hch_cb : ContinuousOn (eaChart d z U 1) (Metric.closedBall (0 : Ed d) (c_ea d)) := by
          have hsub : eaChart d z U 1 = fun u => frameIso d z hz U hUz (eaModel d u) :=
            funext fun u => by simpa using eaChart_eq_scale_frame d z hz U hUz one_pos u
          rw [hsub]
          exact (frameIso d z hz U hUz).continuous.comp_continuousOn
            ((eaModel_contDiffOn d hd).continuousOn.mono (Metric.closedBall_subset_ball (by unfold c_ea; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)])))
        have hamb_g : Continuous (ambDiv v_glob) := continuous_sum' _ fun i _ =>
          ((((EuclideanSpace.proj i : Amb d →L[ℝ] ℝ).contDiff.comp hv_glob_cd).continuous_fderiv one_ne_zero).clm_apply continuous_const)
        have hdiv_g : Continuous (sphereDiv 1 v_glob) := by
          unfold sphereDiv
          exact hamb_g.sub ((continuous_const (y := (1 : ℝ) ^ (-2 : ℤ))).mul (((hv_glob_cd.continuous_fderiv one_ne_zero).clm_apply continuous_id).inner continuous_id))
        exact ((continuousOn_const.mul (b.continuous.comp_continuousOn hch_cb))).mul (hdiv_g.comp_continuousOn hch_cb)
      have heq_b : ∀ u ∈ Metric.ball (0 : Ed d) (c_ea d), gfun (eaChart d z U 1 u) =
          (s * b (eaChart d z U 1 u)) * sphereDiv 1 v_glob (eaChart d z U 1 u) := fun u hu => by
        have hp_n : ‖eaChart d z U 1 u‖ = 1 := eaChart_norm d hd hz hUz one_pos (by
          have : ‖u‖ < c_ea d := by simpa [Metric.mem_ball, dist_zero_right] using hu
          unfold c_ea at this; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)])
        dsimp only [gfun]; split_ifs with hcond
        · have hev := hv_glob_eq (eaChart d z U 1 u) (by simpa [Metric.mem_ball, dist_eq_norm] using hcond.2)
          have hamb_eq : ambDiv v_glob (eaChart d z U 1 u) = ambDiv v (eaChart d z U 1 u) := Finset.sum_congr rfl fun i _ => by
            have hevi : (fun w => v_glob w i) =ᶠ[𝓝 (eaChart d z U 1 u)] fun w => v w i := hev.mono fun w hw => by simp [hw]
            rw [hevi.fderiv_eq]
          simp [sphereDiv, hamb_eq, hev.fderiv_eq]
        · have hge : c_ea' d / 2 ≤ ‖eaChart d z U 1 u - z‖ := not_lt.mp fun hlt => hcond ⟨hp_n, hlt⟩
          have : rOut ≤ (c_ea' d / 2 - ‖x - z‖) / 2 := min_le_right _ _
          rw [hb_supp _ (by linarith), mul_zero, zero_mul]
      exact ((hbd_c.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall).congr_fun
        (fun u hu => (heq_b u hu).symm) measurableSet_ball
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_ball hnn) hint_g]
    have hsub : Metric.ball ux ε ⊆ Function.support (fun u => gfun (eaChart d z U 1 u)) ∩ Metric.ball (0 : Ed d) (c_ea d) := by
      intro u hu
      obtain ⟨hub, hltz, hpos_u⟩ := hε (Metric.mem_ball.mp hu)
      have hp_n : ‖eaChart d z U 1 u‖ = 1 := eaChart_norm d hd hz hUz one_pos (by
        have : ‖u‖ < c_ea d := by simpa [Metric.mem_ball, dist_zero_right] using hub
        unfold c_ea at this; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)])
      have hltz' : ‖eaChart d z U 1 u - z‖ < c_ea' d / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hltz
      exact ⟨by simp only [Function.mem_support, gfun, hp_n, hltz', and_self, ite_true]; exact hpos_u.ne', hub⟩
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume ux hε_pos) (measure_mono hsub)
  exact absurd hzero_b hpos_int.ne'

theorem opA_trace {d : ℕ} (hd : 2 ≤ d) {x z : Amb d} (hz : ‖z‖ = 1) (hx : ‖x‖ = 1)
    (hxz : ‖x - z‖ < c_ea' d / 2) {M : Amb d →L[ℝ] Amb d} (hM : IsSymmTan 1 z M) :
    tensorTrace (opA d x z M) = tensorTrace M := by
  have hM0 : IsSymmTan 1 z (M - (tensorTrace M / (d : ℝ)) • tanId 1 z) :=
    isSymmTan_sub hM (isSymmTan_smul _ (tanId_isSymmTan hz one_pos))
  have htr0 : tensorTrace (M - (tensorTrace M / (d : ℝ)) • tanId 1 z) = 0 := by
    rw [tensorTrace_sub, tensorTrace_smul, tensorTrace_tanId hz one_pos, div_mul_cancel₀ _ (by positivity), sub_self]
  rw [opA, tensorTrace_add, opL_trace_zero hd hz hx hxz hM0 htr0, zero_add,
    tensorTrace_smul, tensorTrace_tanId hx one_pos, div_mul_cancel₀ _ (by positivity)]

private lemma modelInv_hasFDerivAt_zero {d : ℕ} (hd : 2 ≤ d) :
    HasFDerivAt (modelInv d) (ContinuousLinearMap.id ℝ (Ed d)) 0 := by
  have hcd_inv : DifferentiableAt ℝ (modelInv d) 0 :=
    ((modelInv_contDiffOn hd).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (c_ea'_pos d hd)))).differentiableAt (by simp)
  have hfd_m : HasFDerivAt (eaModel d) (U0 d).toContinuousLinearMap 0 := by
    have h := eaModel_hasFDerivAt d hd (u := 0) (by simp [Real.sqrt_pos.mpr (delta_ea_pos d hd)])
    simpa [beta_ea_zero d hd] using h
  let proj : Ed d → Ed d := fun u => ContinuousLinearMap.adjoint (U0 d).toContinuousLinearMap (eaModel d u)
  have hproj : HasFDerivAt proj (ContinuousLinearMap.id ℝ (Ed d)) 0 := by
    have hc := (ContinuousLinearMap.adjoint (U0 d).toContinuousLinearMap).hasFDerivAt.comp 0 hfd_m
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have h0_eq : proj 0 = 0 := by
    simp [proj, eaModel, eaChart_zero d hd, adjoint_U_apply_z _ _ (U0_orth_z0 d)]
  have hcomp : HasFDerivAt (modelInv d ∘ proj)
      ((fderiv ℝ (modelInv d) 0).comp (ContinuousLinearMap.id ℝ (Ed d))) 0 := by
    have h1 : HasFDerivAt (modelInv d) (fderiv ℝ (modelInv d) 0) (proj 0) := by
      rw [h0_eq]; exact hcd_inv.hasFDerivAt
    exact h1.comp 0 hproj
  have hev : (modelInv d ∘ proj) =ᶠ[𝓝 (0 : Ed d)] id :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (c_ea_pos d hd))) fun u hu => by
      have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (c_ea d * 1) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using (Metric.mem_ball.mp hu).le
      have h1 : modelInv d (proj u) =
          eaChartInv d (z0 d) (U0 d) 1 (eaChart d (z0 d) (U0 d) 1 u) :=
        (modelInv_eq_eaChartInv (z0 d) (U0 d) (eaModel d u)).symm
      change modelInv d (proj u) = u
      rw [h1, eaChartInv_eaChart d hd (z0 d) (U0_orth_z0 d) one_pos hu_cb]
  have hfd_eq : fderiv ℝ (modelInv d) 0 = ContinuousLinearMap.id ℝ (Ed d) := by
    have h1 := hcomp.fderiv
    have h2 : fderiv ℝ (modelInv d ∘ proj) 0 = ContinuousLinearMap.id ℝ (Ed d) := by
      rw [hev.fderiv_eq, fderiv_id]
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.symm.trans h2
  rw [← hfd_eq]; exact hcd_inv.hasFDerivAt

lemma opL_self {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {M : Amb d →L[ℝ] Amb d} (hM : IsSymmTan 1 z M) :
    opL d z z M = M := by
  let U := unitTangentFrame d z
  have hUz : ∀ u, ⟪U u, z⟫_ℝ = 0 := unitTangentFrame_ortho hz
  let J := frameIso d z hz U hUz
  let A : Amb d →L[ℝ] Ed d := ContinuousLinearMap.adjoint U.toContinuousLinearMap
  let L_M : Ed d →L[ℝ] Ed d := A.comp (M.comp U.toContinuousLinearMap)
  have hAz : A z = 0 := adjoint_U_apply_z z U hUz
  have hfd_mf : DifferentiableAt ℝ (modelFDeriv d) 0 :=
    ((modelFDeriv_contDiffOn hd).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (c_ea'_pos d hd)))).differentiableAt (by simp)
  have hmf0 : modelFDeriv d 0 = (U0 d).toContinuousLinearMap := by
    dsimp only [modelFDeriv]; rw [modelInv_zero, (eaModel_hasFDerivAt d hd (by simp [Real.sqrt_pos.mpr (delta_ea_pos d hd)])).fderiv]
    simp [beta_ea_zero d hd]
  have hprod : HasFDerivAt (fun w => modelFDeriv d w (L_M (modelInv d w))) ((U0 d).toContinuousLinearMap.comp L_M) 0 := by
    have h1 := hfd_mf.hasFDerivAt.clm_apply (L_M.hasFDerivAt.comp 0 (modelInv_hasFDerivAt_zero hd))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [modelInv_zero, hmf0]
  have hev : eaDeformVec d z U 1 M =ᶠ[𝓝 z] fun y => J (modelFDeriv d (A y) (L_M (modelInv d (A y)))) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (c_ea'_pos d hd))) fun y hy => by
      simpa [A, L_M, J] using eaDeformVec_eq_model hd hz hUz one_pos M (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have hfd_v : fderiv ℝ (eaDeformVec d z U 1 M) z = M := by
    have hc : HasFDerivAt (fun y => J (modelFDeriv d (A y) (L_M (modelInv d (A y)))))
        (J.toContinuousLinearMap.comp (((U0 d).toContinuousLinearMap.comp L_M).comp A)) z :=
      J.toContinuousLinearMap.hasFDerivAt.comp z (by rw [← hAz] at hprod; exact hprod.comp z A.hasFDerivAt)
    rw [hev.fderiv_eq, hc.fderiv]
    refine ContinuousLinearMap.ext fun y => ?_
    change J (U0 d (A (M (U (A y))))) = M y
    rw [frameIso_apply_U0 d z hz U hUz]
    have h1 := orth_decomp_amb z hz U hUz (M (U (A y)))
    have h2 := orth_decomp_amb z hz U hUz y
    have hMz : ∀ w, ⟪M w, z⟫_ℝ = 0 := fun w => by rw [hM.1, hM.2, inner_zero_right]
    rw [hMz, zero_smul, zero_add] at h1
    rw [← h1, show M (U (A y)) = M y by conv_rhs => rw [h2, map_add, map_smul, hM.2, smul_zero, zero_add]]
  have hadj_M : ContinuousLinearMap.adjoint M = M :=
    ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => by rw [ContinuousLinearMap.adjoint_inner_left, hM.1]
  rw [opL, symTanDiff, hfd_v, hadj_M, tanId_comp_of_isSymmTan hM]
  ext u; simp [smul_add]; ring

theorem opA_self {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {M : Amb d →L[ℝ] Amb d} (hM : IsSymmTan 1 z M) :
    opA d z z M = M := by
  have hM0 : IsSymmTan 1 z (M - (tensorTrace M / (d : ℝ)) • tanId 1 z) :=
    isSymmTan_sub hM (isSymmTan_smul _ (tanId_isSymmTan hz one_pos))
  rw [opA, opL_self hd hz hM0, sub_add_cancel]

theorem opA_opNorm_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x z : Amb d} (M : Amb d →L[ℝ] Amb d),
      ‖z‖ = 1 → ‖x‖ = 1 → ‖x - z‖ ≤ c_ea' d / 2 → ‖opA d x z M‖ ≤ C * ‖M‖ := by
  obtain ⟨C1, hC1, hbd⟩ := eaDeformVec_contDiff_bounds hd 1
  set K : ℝ := ((d + 1 : ℕ) : ℝ) / (d : ℝ)
  set C : ℝ := C1 * (1 + K) + K
  refine ⟨C, by positivity, fun {x z} M hz hx hxz => ?_⟩
  have hL_le : ∀ N : Amb d →L[ℝ] Amb d, ‖opL d x z N‖ ≤ C1 * ‖N‖ := fun N => by
    have hfd := (hbd hz (unitTangentFrame_ortho hz) one_pos N (by simpa using hxz)).2.2 1 le_rfl le_rfl
    simp only [Nat.cast_one, sub_self, Real.rpow_zero, mul_one, norm_iteratedFDeriv_one] at hfd
    have hP : ‖tanId 1 x‖ ≤ 1 := tanId_opNorm_le_one hx one_pos
    have h1 : ‖(tanId 1 x).comp ((fderiv ℝ (eaDeformVec d z (unitTangentFrame d z) 1 N) x).comp (tanId 1 x))‖ ≤ C1 * ‖N‖ := by
      calc _ ≤ ‖tanId 1 x‖ * (‖fderiv ℝ (eaDeformVec d z (unitTangentFrame d z) 1 N) x‖ * ‖tanId 1 x‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 * ((C1 * ‖N‖) * 1) := by gcongr
        _ = C1 * ‖N‖ := by ring
    have h2 : ‖(tanId 1 x).comp ((ContinuousLinearMap.adjoint (fderiv ℝ (eaDeformVec d z (unitTangentFrame d z) 1 N) x)).comp (tanId 1 x))‖ ≤ C1 * ‖N‖ := by
      have hadj : ‖ContinuousLinearMap.adjoint (fderiv ℝ (eaDeformVec d z (unitTangentFrame d z) 1 N) x)‖ =
          ‖fderiv ℝ (eaDeformVec d z (unitTangentFrame d z) 1 N) x‖ := LinearIsometryEquiv.norm_map _ _
      calc _ ≤ ‖tanId 1 x‖ * (‖ContinuousLinearMap.adjoint (fderiv ℝ (eaDeformVec d z (unitTangentFrame d z) 1 N) x)‖ * ‖tanId 1 x‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 * ((C1 * ‖N‖) * 1) := by rw [hadj]; gcongr
        _ = C1 * ‖N‖ := by ring
    rw [opL, symTanDiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_add_le ((tanId 1 x).comp ((fderiv ℝ (eaDeformVec d z (unitTangentFrame d z) 1 N) x).comp (tanId 1 x)))
      ((tanId 1 x).comp ((ContinuousLinearMap.adjoint (fderiv ℝ (eaDeformVec d z (unitTangentFrame d z) 1 N) x)).comp (tanId 1 x)))]
  have htr_le : |tensorTrace M / (d : ℝ)| ≤ K * ‖M‖ := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < d)]
    exact (div_le_div_of_nonneg_right (tensorTrace_le_norm M) (by positivity)).trans_eq (by dsimp only [K]; ring)
  have hsub_le : ‖M - (tensorTrace M / (d : ℝ)) • tanId 1 z‖ ≤ (1 + K) * ‖M‖ := by
    have h1 := norm_sub_le M ((tensorTrace M / (d : ℝ)) • tanId 1 z)
    rw [norm_smul, Real.norm_eq_abs] at h1
    have hPz := tanId_opNorm_le_one hz one_pos
    have h2 : |tensorTrace M / (d : ℝ)| * ‖tanId 1 z‖ ≤ K * ‖M‖ := by nlinarith [abs_nonneg (tensorTrace M / (d : ℝ))]
    linarith
  have htr_tan : ‖(tensorTrace M / (d : ℝ)) • tanId 1 x‖ ≤ K * ‖M‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hPx := tanId_opNorm_le_one hx one_pos
    nlinarith [abs_nonneg (tensorTrace M / (d : ℝ))]
  rw [opA]
  calc ‖opL d x z (M - (tensorTrace M / (d : ℝ)) • tanId 1 z) + (tensorTrace M / (d : ℝ)) • tanId 1 x‖
      ≤ ‖opL d x z (M - (tensorTrace M / (d : ℝ)) • tanId 1 z)‖ + ‖(tensorTrace M / (d : ℝ)) • tanId 1 x‖ := norm_add_le _ _
    _ ≤ C1 * ((1 + K) * ‖M‖) + K * ‖M‖ := by linarith [hL_le (M - (tensorTrace M / (d : ℝ)) • tanId 1 z), mul_le_mul_of_nonneg_left hsub_le hC1.le]
    _ = C * ‖M‖ := by dsimp only [C]; ring


end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bGeomOps
