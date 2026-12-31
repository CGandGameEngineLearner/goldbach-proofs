import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cDeformGeom

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy hiding Amb Ed S

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

lemma taylor_two_integral {g : ℝ → ℝ} {r δ : ℝ} (hr : |δ| < r)
    (hg : ContDiffOn ℝ 2 g (Metric.ball (0 : ℝ) r)) :
    g δ - g 0 - δ * deriv g 0 =
      δ ^ 2 * ∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) * deriv (deriv g) (τ * δ) := by
  have hmem : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, τ * δ ∈ Metric.ball (0 : ℝ) r := fun τ hτ => by
    rw [Set.uIcc_of_le zero_le_one] at hτ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hτ.1]
    calc τ * |δ| ≤ 1 * |δ| := mul_le_mul_of_nonneg_right hτ.2 (abs_nonneg _)
      _ < r := by linarith
  have hdg_cd : ContDiffOn ℝ 1 (deriv g) (Metric.ball (0 : ℝ) r) := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ g) (Metric.ball (0 : ℝ) r) :=
      (hg.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun x hx => (fderivWithin_of_isOpen Metric.isOpen_ball hx).symm
    have h2 : deriv g = fun x => (fderiv ℝ g x) 1 := funext fun x => rfl
    rw [h2]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn h1
  have hddg_cont : ContinuousOn (deriv (deriv g)) (Metric.ball (0 : ℝ) r) := by
    have h1 : ContinuousOn (fderiv ℝ (deriv g)) (Metric.ball (0 : ℝ) r) :=
      ((hdg_cd.fderivWithin Metric.isOpen_ball.uniqueDiffOn (m := 0) (by norm_num)).continuousOn).congr
        fun x hx => (fderivWithin_of_isOpen Metric.isOpen_ball hx).symm
    have h2 : deriv (deriv g) = fun x => (fderiv ℝ (deriv g) x) 1 := funext fun x => rfl
    rw [h2]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn h1
  let F : ℝ → ℝ := fun τ => g (τ * δ) + (1 - τ) * δ * deriv g (τ * δ)
  have hF_deriv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - τ) * δ ^ 2 * deriv (deriv g) (τ * δ)) τ := fun τ hτ => by
    have hm := hmem τ hτ
    have hd_g : HasDerivAt g (deriv g (τ * δ)) (τ * δ) :=
      ((hg.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt (by norm_num)).hasDerivAt
    have hd_dg : HasDerivAt (deriv g) (deriv (deriv g) (τ * δ)) (τ * δ) :=
      ((hdg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt (by norm_num)).hasDerivAt
    have hd_mul : HasDerivAt (fun s => s * δ) δ τ := by
      simpa using (hasDerivAt_id τ).mul_const δ
    have h1 : HasDerivAt (fun s => g (s * δ)) (deriv g (τ * δ) * δ) τ := by
      change HasDerivAt (g ∘ fun s => s * δ) _ τ; exact hd_g.comp τ hd_mul
    have h2 : HasDerivAt (fun s => (1 - s) * δ) (-δ) τ := by
      have := ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).mul_const δ
      simpa using this
    have h3 : HasDerivAt (fun s => deriv g (s * δ)) (deriv (deriv g) (τ * δ) * δ) τ := by
      change HasDerivAt (deriv g ∘ fun s => s * δ) _ τ; exact hd_dg.comp τ hd_mul
    have hsum := h1.add (h2.mul h3)
    convert hsum using 1; ring
  have hint_c : IntervalIntegrable (fun τ => (1 - τ) * δ ^ 2 * deriv (deriv g) (τ * δ)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).mul ?_
    exact hddg_cont.comp (continuousOn_id.mul continuousOn_const) fun τ hτ => hmem τ hτ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_c
  have hF1 : F 1 = g δ := by dsimp only [F]; ring_nf
  have hF0 : F 0 = g 0 + δ * deriv g 0 := by dsimp only [F]; ring_nf
  rw [intervalIntegral.integral_of_le zero_le_one] at hftc
  have hpull : ∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) * δ ^ 2 * deriv (deriv g) (τ * δ) =
      δ ^ 2 * ∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) * deriv (deriv g) (τ * δ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ => by ring
  rw [hpull, hF1, hF0] at hftc
  linarith

/-- First and second time derivatives of `modelDeform` on the open ball `|t| < 1/2, ‖p - z0‖ < c_ea'/4`. -/
noncomputable def modelDeformD1 (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (p : Amb d) : Amb d :=
  deriv (fun τ => modelDeform d hd τ p) t

noncomputable def modelDeformD2 (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (p : Amb d) : Amb d :=
  deriv (fun τ => modelDeformD1 d hd τ p) t

lemma modelDeformD1_contDiffOn {d : ℕ} (hd : 2 ≤ d) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Amb d => modelDeformD1 d hd q.1 q.2)
      (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) := by
  let S_o : Set (ℝ × Amb d) :=
    Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)
  have hS_o : IsOpen S_o := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hcd := modelDeform_contDiffOn hd
  have hfd : ContDiffOn ℝ ∞ (fun q : ℝ × Amb d =>
      fderiv ℝ (fun w : ℝ × Amb d => modelDeform d hd w.1 w.2) q ((1 : ℝ), (0 : Amb d))) S_o := by
    have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (fun w : ℝ × Amb d => modelDeform d hd w.1 w.2)) S_o :=
      (hcd.fderivWithin hS_o.uniqueDiffOn (by simp)).congr fun x hx => (fderivWithin_of_isOpen hS_o hx).symm
    exact (ContinuousLinearMap.apply ℝ (Amb d) ((1 : ℝ), (0 : Amb d))).contDiff.comp_contDiffOn h1
  refine hfd.congr fun q hq => ?_
  have hda : DifferentiableAt ℝ (fun w : ℝ × Amb d => modelDeform d hd w.1 w.2) q :=
    (hcd.contDiffAt (hS_o.mem_nhds hq)).differentiableAt (by simp)
  have hline : HasDerivAt (fun τ : ℝ => (τ, q.2)) ((1 : ℝ), (0 : Amb d)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact (hda.hasFDerivAt.comp_hasDerivAt q.1 hline).deriv

lemma modelDeformD2_contDiffOn {d : ℕ} (hd : 2 ≤ d) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Amb d => modelDeformD2 d hd q.1 q.2)
      (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) := by
  let S_o : Set (ℝ × Amb d) :=
    Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)
  have hS_o : IsOpen S_o := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hcd := modelDeformD1_contDiffOn hd
  have hfd : ContDiffOn ℝ ∞ (fun q : ℝ × Amb d =>
      fderiv ℝ (fun w : ℝ × Amb d => modelDeformD1 d hd w.1 w.2) q ((1 : ℝ), (0 : Amb d))) S_o := by
    have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (fun w : ℝ × Amb d => modelDeformD1 d hd w.1 w.2)) S_o :=
      (hcd.fderivWithin hS_o.uniqueDiffOn (by simp)).congr fun x hx => (fderivWithin_of_isOpen hS_o hx).symm
    exact (ContinuousLinearMap.apply ℝ (Amb d) ((1 : ℝ), (0 : Amb d))).contDiff.comp_contDiffOn h1
  refine hfd.congr fun q hq => ?_
  have hda : DifferentiableAt ℝ (fun w : ℝ × Amb d => modelDeformD1 d hd w.1 w.2) q :=
    (hcd.contDiffAt (hS_o.mem_nhds hq)).differentiableAt (by simp)
  have hline : HasDerivAt (fun τ : ℝ => (τ, q.2)) ((1 : ℝ), (0 : Amb d)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact (hda.hasFDerivAt.comp_hasDerivAt q.1 hline).deriv

lemma hasDerivAt_modelDeformExt {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : |t| < 1 / 2)
    {p : Amb d} (hp : ‖p - Part4aEqualAreaAndDiv.z0 d‖ < Part4aEqualAreaAndDiv.c_ea' d / 4) :
    HasDerivAt (fun τ => modelDeformExt d hd τ p) (modelDeformD1 d hd t p) t ∧
    HasDerivAt (fun τ => modelDeformD1 d hd τ p) (modelDeformD2 d hd t p) t := by
  let S_o : Set (ℝ × Amb d) :=
    Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)
  have hS_o : IsOpen S_o := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hmem : (t, p) ∈ S_o := ⟨by simpa [Metric.mem_ball, Real.dist_eq] using ht,
    by simpa [Metric.mem_ball, dist_eq_norm] using hp⟩
  have h1 : DifferentiableAt ℝ (fun τ => modelDeform d hd τ p) t := by
    change DifferentiableAt ℝ ((fun q : ℝ × Amb d => modelDeform d hd q.1 q.2) ∘ fun τ : ℝ => (τ, p)) t
    exact ((modelDeform_contDiffOn hd).contDiffAt (hS_o.mem_nhds hmem)).differentiableAt (by simp) |>.comp t
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (𝕜 := ℝ) p))
  have h2 : DifferentiableAt ℝ (fun τ => modelDeformD1 d hd τ p) t := by
    change DifferentiableAt ℝ ((fun q : ℝ × Amb d => modelDeformD1 d hd q.1 q.2) ∘ fun τ : ℝ => (τ, p)) t
    exact ((modelDeformD1_contDiffOn hd).contDiffAt (hS_o.mem_nhds hmem)).differentiableAt (by simp) |>.comp t
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (𝕜 := ℝ) p))
  have hext : HasDerivAt (fun τ => modelDeformExt d hd τ p) (modelDeformD1 d hd t p) t := by
    have hsub := h1.hasDerivAt.sub (hasDerivAt_const t (modelDeform d hd 0 p))
    have hadd := (hasDerivAt_const t p).add hsub
    rw [sub_zero, zero_add] at hadd
    exact hadd
  exact ⟨hext, h2.hasDerivAt⟩

lemma modelDeformD1_zero_eq_eaDeformVec {d : ℕ} (hd : 2 ≤ d)
    {p : Amb d} (hp : ‖p - Part4aEqualAreaAndDiv.z0 d‖ < Part4aEqualAreaAndDiv.c_ea' d / 4) :
    modelDeformD1 d hd 0 p =
      Part4bGeomOps.eaDeformVec d (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.U0 d) 1
        (rankTwoAmb d hd (Part4aEqualAreaAndDiv.U0 d)) p := by
  let adjU0 : Amb d →L[ℝ] Ed d := ContinuousLinearMap.adjoint (Part4aEqualAreaAndDiv.U0 d).toContinuousLinearMap
  set w : Ed d := adjU0 p
  set u : Ed d := Part4bGeomOps.modelInv d w
  have hw_lt : ‖w‖ < Part4aEqualAreaAndDiv.c_ea' d := by
    have hsub : w = adjU0 (p - Part4aEqualAreaAndDiv.z0 d) := by
      dsimp only [w, adjU0]; rw [map_sub, Part4aEqualAreaAndDiv.adjoint_U_apply_z _ _ (Part4aEqualAreaAndDiv.U0_orth_z0 d), sub_zero]
    have hadj_n : ‖adjU0‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact (Part4aEqualAreaAndDiv.U0 d).norm_toContinuousLinearMap_le
    rw [hsub]
    calc ‖adjU0 (p - Part4aEqualAreaAndDiv.z0 d)‖ ≤ ‖adjU0‖ * ‖p - Part4aEqualAreaAndDiv.z0 d‖ := adjU0.le_opNorm _
      _ ≤ 1 * ‖p - Part4aEqualAreaAndDiv.z0 d‖ := mul_le_mul_of_nonneg_right hadj_n (norm_nonneg _)
      _ < Part4aEqualAreaAndDiv.c_ea' d := by linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hu_lt : ‖u‖ < Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) := by
    have h1 : ‖u‖ < Part4aEqualAreaAndDiv.c_ea d := by
      simpa [Metric.mem_ball, dist_zero_right] using Part4bGeomOps.modelInv_maps_ball hd (by simpa [Metric.mem_ball, dist_zero_right] using hw_lt)
    unfold Part4aEqualAreaAndDiv.c_ea at h1; linarith [Real.sqrt_pos.mpr (Part4aEqualAreaAndDiv.delta_ea_pos d hd)]
  have hea_d : HasFDerivAt (Part4aEqualAreaAndDiv.eaModel d) (fderiv ℝ (Part4aEqualAreaAndDiv.eaModel d) u) u :=
    ((Part4aEqualAreaAndDiv.eaModel_contDiffOn d hd).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hu_lt))).differentiableAt (by simp) |>.hasFDerivAt
  have hea_d' : HasFDerivAt (Part4aEqualAreaAndDiv.eaModel d)
      (fderiv ℝ (Part4aEqualAreaAndDiv.eaModel d) u) (diagExpEquiv d hd 0 u) := by
    rw [diagExpEquiv_zero]; exact hea_d
  have hdiag_d : HasDerivAt (fun τ => diagExpEquiv d hd τ u) (rankTwoCLM d hd u) 0 := by
    simpa [diagExpEquiv_zero] using hasDerivAt_diagExpEquiv hd 0 u
  have hcomp : HasDerivAt (fun τ => modelDeform d hd τ p) (fderiv ℝ (Part4aEqualAreaAndDiv.eaModel d) u (rankTwoCLM d hd u)) 0 := by
    change HasDerivAt (Part4aEqualAreaAndDiv.eaModel d ∘ fun τ => diagExpEquiv d hd τ u) _ 0
    exact hea_d'.comp_hasDerivAt 0 hdiag_d
  rw [show modelDeformD1 d hd 0 p = fderiv ℝ (Part4aEqualAreaAndDiv.eaModel d) u (rankTwoCLM d hd u) from hcomp.deriv]
  have hp_lt : ‖p - (1 : ℝ) • Part4aEqualAreaAndDiv.z0 d‖ < Part4aEqualAreaAndDiv.c_ea' d * 1 := by
    rw [one_smul, mul_one]; linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  rw [Part4bGeomOps.eaDeformVec_eq_model hd (Part4aEqualAreaAndDiv.z0_norm d) (Part4aEqualAreaAndDiv.U0_orth_z0 d) one_pos _ hp_lt]
  have hJ : Part4aEqualAreaAndDiv.frameIso d (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.z0_norm d)
      (Part4aEqualAreaAndDiv.U0 d) (Part4aEqualAreaAndDiv.U0_orth_z0 d) = LinearIsometryEquiv.refl ℝ (Amb d) := by
    ext v; have hdec := Part4aEqualAreaAndDiv.orth_decomp_amb (Part4aEqualAreaAndDiv.z0 d)
      (Part4aEqualAreaAndDiv.z0_norm d) (Part4aEqualAreaAndDiv.U0 d) (Part4aEqualAreaAndDiv.U0_orth_z0 d) v
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, Part4aEqualAreaAndDiv.frameIso_apply_z0, Part4aEqualAreaAndDiv.frameIso_apply_U0, ← hdec]; rfl
  rw [inv_one, one_smul, one_smul, hJ]
  change fderiv ℝ (Part4aEqualAreaAndDiv.eaModel d) u (rankTwoCLM d hd u) =
    Part4bGeomOps.modelFDeriv d w
      ((ContinuousLinearMap.adjoint (Part4aEqualAreaAndDiv.U0 d).toContinuousLinearMap)
        (rankTwoAmb d hd (Part4aEqualAreaAndDiv.U0 d) (Part4aEqualAreaAndDiv.U0 d u)))
  dsimp only [Part4bGeomOps.modelFDeriv]
  rw [rankTwoAmb_apply_U, Part4aEqualAreaAndDiv.adjoint_U_apply_U]

/-- Exact scaled velocity fields `eaDeformD1` and `eaDeformD2` for `eaDeformExt`. -/
noncomputable def eaDeformD1 {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) (R t : ℝ) (x : Amb d) : Amb d :=
  let J := Part4aEqualAreaAndDiv.frameIso d z hz U hUz
  R • J (modelDeformD1 d hd t (R⁻¹ • J.symm x))

noncomputable def eaDeformD2 {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) (R t : ℝ) (x : Amb d) : Amb d :=
  let J := Part4aEqualAreaAndDiv.frameIso d z hz U hUz
  R • J (modelDeformD2 d hd t (R⁻¹ • J.symm x))

lemma eaDeformD1_zero_eq_eaDeformVec {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    {x : Amb d} (hx : ‖x - R • z‖ < (Part4aEqualAreaAndDiv.c_ea' d / 4) * R) :
    eaDeformD1 hd hz hUz R 0 x = Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) x := by
  let J := Part4aEqualAreaAndDiv.frameIso d z hz U hUz
  have hJ_z0 : J (Part4aEqualAreaAndDiv.z0 d) = z := Part4aEqualAreaAndDiv.frameIso_apply_z0 d z hz U hUz
  have hp_lt : ‖R⁻¹ • J.symm x - Part4aEqualAreaAndDiv.z0 d‖ < Part4aEqualAreaAndDiv.c_ea' d / 4 := by
    have heq : R⁻¹ • J.symm x - Part4aEqualAreaAndDiv.z0 d = R⁻¹ • J.symm (x - R • z) := by
      rw [map_sub, map_smul, show J.symm z = Part4aEqualAreaAndDiv.z0 d by rw [← hJ_z0, J.symm_apply_apply],
        smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), J.symm.norm_map, inv_mul_eq_div, div_lt_iff₀ hR]
    exact hx
  dsimp only [eaDeformD1]
  rw [modelDeformD1_zero_eq_eaDeformVec hd hp_lt]
  have hx_lt : ‖x - R • z‖ < Part4aEqualAreaAndDiv.c_ea' d * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hp_lt1 : ‖R⁻¹ • J.symm x - (1 : ℝ) • Part4aEqualAreaAndDiv.z0 d‖ < Part4aEqualAreaAndDiv.c_ea' d * 1 := by
    rw [one_smul, mul_one]; linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  rw [Part4bGeomOps.eaDeformVec_eq_model hd hz hUz hR _ hx_lt,
    Part4bGeomOps.eaDeformVec_eq_model hd (Part4aEqualAreaAndDiv.z0_norm d) (Part4aEqualAreaAndDiv.U0_orth_z0 d) one_pos _ hp_lt1]
  have hJ0 : Part4aEqualAreaAndDiv.frameIso d (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.z0_norm d)
      (Part4aEqualAreaAndDiv.U0 d) (Part4aEqualAreaAndDiv.U0_orth_z0 d) = LinearIsometryEquiv.refl ℝ (Amb d) := by
    ext v; have hdec := Part4aEqualAreaAndDiv.orth_decomp_amb (Part4aEqualAreaAndDiv.z0 d)
      (Part4aEqualAreaAndDiv.z0_norm d) (Part4aEqualAreaAndDiv.U0 d) (Part4aEqualAreaAndDiv.U0_orth_z0 d) v
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, Part4aEqualAreaAndDiv.frameIso_apply_z0, Part4aEqualAreaAndDiv.frameIso_apply_U0, ← hdec]; rfl
  rw [inv_one, one_smul, one_smul, hJ0]
  have hadj_eq : ContinuousLinearMap.adjoint (Part4aEqualAreaAndDiv.U0 d).toContinuousLinearMap (R⁻¹ • J.symm x) =
      R⁻¹ • ContinuousLinearMap.adjoint U.toContinuousLinearMap x := by
    rw [map_smul]; congr 1
    refine ext_inner_right ℝ fun u => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    change ⟪J.symm x, Part4aEqualAreaAndDiv.U0 d u⟫_ℝ = ⟪x, U u⟫_ℝ
    rw [← J.inner_map_map, J.apply_symm_apply, Part4aEqualAreaAndDiv.frameIso_apply_U0]
  change R • J (Part4bGeomOps.modelFDeriv d _ _) = R • J (Part4bGeomOps.modelFDeriv d _ _)
  rw [hadj_eq]
  refine congr_arg (fun v => R • J (Part4bGeomOps.modelFDeriv d (R⁻¹ • ContinuousLinearMap.adjoint U.toContinuousLinearMap x) v)) ?_
  change ContinuousLinearMap.adjoint (Part4aEqualAreaAndDiv.U0 d).toContinuousLinearMap
      (rankTwoAmb d hd (Part4aEqualAreaAndDiv.U0 d) (Part4aEqualAreaAndDiv.U0 d
        (Part4bGeomOps.modelInv d (R⁻¹ • ContinuousLinearMap.adjoint U.toContinuousLinearMap x)))) =
    ContinuousLinearMap.adjoint U.toContinuousLinearMap
      (rankTwoAmb d hd U (U
        (Part4bGeomOps.modelInv d (R⁻¹ • ContinuousLinearMap.adjoint U.toContinuousLinearMap x))))
  rw [rankTwoAmb_apply_U, Part4aEqualAreaAndDiv.adjoint_U_apply_U,
    rankTwoAmb_apply_U, Part4aEqualAreaAndDiv.adjoint_U_apply_U]

/-- Exact 2nd-order kernel `K_2(t, a, b) = ∂_t^2 (‖Φ̃_t a - Φ̃_t b‖ ^ (-s))`. -/
noncomputable def deformK2 {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) (R s t : ℝ) (a b : Amb d) : ℝ :=
  let v0 := eaDeformExt hd hz hUz R t a - eaDeformExt hd hz hUz R t b
  let v1 := eaDeformD1 hd hz hUz R t a - eaDeformD1 hd hz hUz R t b
  let v2 := eaDeformD2 hd hz hUz R t a - eaDeformD2 hd hz hUz R t b
  s * (s + 2) * (‖v0‖ ^ 2) ^ (-s / 2 - 2) * ⟪v0, v1⟫_ℝ ^ 2 -
    s * (‖v0‖ ^ 2) ^ (-s / 2 - 1) * (⟪v1, v1⟫_ℝ + ⟪v0, v2⟫_ℝ)

/-- Exact 1st-order kernel `K_1(a, b) = -s * ‖a - b‖ ^ (-s - 2) * ⟪v(a) - v(b), a - b⟫_ℝ`. -/
noncomputable def deformK1 {d : ℕ} (hd : 2 ≤ d) (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (R s : ℝ) (a b : Amb d) : ℝ :=
  let v := Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U)
  (-s) * ‖a - b‖ ^ (-s - 2) * ⟪v a - v b, a - b⟫_ℝ

/-- Pure calculus helper: first and second derivatives of `(‖v0 τ‖ ^ 2) ^ (-s / 2)` for abstract curves `v0, v1, v2`. -/
private lemma rpow_norm_sq_hasDerivAt2 {d : ℕ} (s t : ℝ) {v0 v1 v2 : ℝ → Amb d}
    (h0 : HasDerivAt v0 (v1 t) t) (h1 : HasDerivAt v1 (v2 t) t) (hpos_v : 0 < ‖v0 t‖) :
    HasDerivAt (fun τ => (‖v0 τ‖ ^ 2) ^ (-s / 2))
      (-s * (‖v0 t‖ ^ 2) ^ (-s / 2 - 1) * ⟪v0 t, v1 t⟫_ℝ) t ∧
    HasDerivAt (fun τ => -s * (‖v0 τ‖ ^ 2) ^ (-s / 2 - 1) * ⟪v0 τ, v1 τ⟫_ℝ)
      (s * (s + 2) * (‖v0 t‖ ^ 2) ^ (-s / 2 - 2) * ⟪v0 t, v1 t⟫_ℝ ^ 2 -
        s * (‖v0 t‖ ^ 2) ^ (-s / 2 - 1) * (⟪v1 t, v1 t⟫_ℝ + ⟪v0 t, v2 t⟫_ℝ)) t := by
  have hpos : 0 < ‖v0 t‖ ^ 2 := sq_pos_of_pos hpos_v
  have hnorm2 : HasDerivAt (fun τ => ‖v0 τ‖ ^ 2) (2 * ⟪v0 t, v1 t⟫_ℝ) t := by
    have heq : (fun τ => ‖v0 τ‖ ^ 2) = fun τ => ⟪v0 τ, v0 τ⟫_ℝ := funext fun τ => (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact (h0.inner ℝ h0).congr_deriv (by rw [real_inner_comm (v1 t) (v0 t)]; ring)
  constructor
  · have hrp := (Real.hasDerivAt_rpow_const (p := -s / 2) (Or.inl hpos.ne')).comp t hnorm2
    change HasDerivAt ((fun x : ℝ => x ^ (-s / 2)) ∘ fun τ => ‖v0 τ‖ ^ 2) _ t
    exact hrp.congr_deriv (by ring)
  · have hrp := (Real.hasDerivAt_rpow_const (p := -s / 2 - 1) (Or.inl hpos.ne')).comp t hnorm2
    have hpow : HasDerivAt (fun τ => (‖v0 τ‖ ^ 2) ^ (-s / 2 - 1))
        ((-s / 2 - 1) * (‖v0 t‖ ^ 2) ^ (-s / 2 - 2) * (2 * ⟪v0 t, v1 t⟫_ℝ)) t := by
      change HasDerivAt ((fun x : ℝ => x ^ (-s / 2 - 1)) ∘ fun τ => ‖v0 τ‖ ^ 2) _ t
      exact hrp.congr_deriv (by rw [show (-s / 2 - 1) - 1 = -s / 2 - 2 by ring])
    have hinn := h0.inner ℝ h1
    exact ((hpow.const_mul (-s)).mul hinn).congr_deriv (by ring)

/-- Exact pointwise 2nd-order Taylor identity for `‖Φ̃_δ a - Φ̃_δ b‖ ^ (-s) - ‖a - b‖ ^ (-s)`. -/
lemma deform_rpow_taylor_pointwise {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R s δ : ℝ}
    (hR : 0 < R) (hδ : |δ| ≤ deformDelta0 d hd)
    {a b : Amb d} (ha : ‖a - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R)
    (hb : ‖b - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R) (hab : a ≠ b) :
    ‖eaDeformExt hd hz hUz R δ a - eaDeformExt hd hz hUz R δ b‖ ^ (-s) - ‖a - b‖ ^ (-s) =
      δ * deformK1 hd z U R s a b +
      δ ^ 2 * ∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) * deformK2 hd hz hUz R s (τ * δ) a b := by
  let J := Part4aEqualAreaAndDiv.frameIso d z hz U hUz
  have hJ_z0 : J (Part4aEqualAreaAndDiv.z0 d) = z := Part4aEqualAreaAndDiv.frameIso_apply_z0 d z hz U hUz
  have hconv : ∀ x : Amb d, ‖x - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R →
      ‖R⁻¹ • J.symm x - Part4aEqualAreaAndDiv.z0 d‖ < Part4aEqualAreaAndDiv.c_ea' d / 4 := fun x hx => by
    have heq : R⁻¹ • J.symm x - Part4aEqualAreaAndDiv.z0 d = R⁻¹ • J.symm (x - R • z) := by
      rw [map_sub, map_smul, show J.symm z = Part4aEqualAreaAndDiv.z0 d by rw [← hJ_z0, J.symm_apply_apply],
        smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), J.symm.norm_map, inv_mul_eq_div, div_lt_iff₀ hR]
    nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  set r0 : ℝ := deformDelta0 d hd
  have hr0_pos : 0 < r0 := (deformDelta0_spec hd).1
  have hr0_le : r0 ≤ 1 / 4 := (deformDelta0_spec hd).2.1
  have hsub_ne : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  let v0 : ℝ → Amb d := fun t => eaDeformExt hd hz hUz R t a - eaDeformExt hd hz hUz R t b
  let v1 : ℝ → Amb d := fun t => eaDeformD1 hd hz hUz R t a - eaDeformD1 hd hz hUz R t b
  let v2 : ℝ → Amb d := fun t => eaDeformD2 hd hz hUz R t a - eaDeformD2 hd hz hUz R t b
  have hv0_pos : ∀ t : ℝ, |t| ≤ r0 → 0 < ‖v0 t‖ := fun t ht => by
    have := (eaDeformExt_bilip hd hz hUz hR ht ha hb).1; linarith
  have hv_deriv : ∀ t : ℝ, |t| < 1 / 2 → HasDerivAt v0 (v1 t) t ∧ HasDerivAt v1 (v2 t) t := fun t ht => by
    have ha' := hasDerivAt_modelDeformExt hd ht (hconv a ha)
    have hb' := hasDerivAt_modelDeformExt hd ht (hconv b hb)
    let L_out : Amb d →L[ℝ] Amb d := R • J.toContinuousLinearMap
    have hL : ∀ (f : ℝ → Amb d) (f' : Amb d), HasDerivAt f f' t →
        HasDerivAt (fun τ => R • J (f τ)) (R • J f') t := fun f f' hf => by
      change HasDerivAt (L_out ∘ f) (L_out f') t
      exact L_out.hasFDerivAt.comp_hasDerivAt t hf
    exact ⟨(hL _ _ ha'.1).sub (hL _ _ hb'.1), (hL _ _ ha'.2).sub (hL _ _ hb'.2)⟩
  let g : ℝ → ℝ := fun t => (‖v0 t‖ ^ 2) ^ (-s / 2)
  have hg_eq : ∀ t : ℝ, g t = ‖v0 t‖ ^ (-s) := fun t => by
    dsimp only [g]; rw [← Real.rpow_natCast ‖v0 t‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hv0_zero : v0 0 = a - b := by
    dsimp only [v0, eaDeformExt, modelDeformExt]
    simp only [sub_self, add_zero, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hg_deriv : ∀ t : ℝ, |t| ≤ r0 →
      HasDerivAt g (-s * (‖v0 t‖ ^ 2) ^ (-s / 2 - 1) * ⟪v0 t, v1 t⟫_ℝ) t := fun t ht =>
    (rpow_norm_sq_hasDerivAt2 s t (hv_deriv t (by linarith)).1 (hv_deriv t (by linarith)).2 (hv0_pos t ht)).1
  have hg_deriv2 : ∀ t : ℝ, |t| ≤ r0 →
      HasDerivAt (fun τ => -s * (‖v0 τ‖ ^ 2) ^ (-s / 2 - 1) * ⟪v0 τ, v1 τ⟫_ℝ)
        (deformK2 hd hz hUz R s t a b) t := fun t ht =>
    (rpow_norm_sq_hasDerivAt2 s t (hv_deriv t (by linarith)).1 (hv_deriv t (by linarith)).2 (hv0_pos t ht)).2
  -- Apply FTC directly on `[0, 1]` without needing `ContDiffOn` past `r0`!
  let g1 : ℝ → ℝ := fun t => -s * (‖v0 t‖ ^ 2) ^ (-s / 2 - 1) * ⟪v0 t, v1 t⟫_ℝ
  let F : ℝ → ℝ := fun τ => g (τ * δ) + (1 - τ) * δ * g1 (τ * δ)
  have hmem_r0 : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, |τ * δ| ≤ r0 := fun τ hτ => by
    rw [Set.uIcc_of_le zero_le_one] at hτ
    rw [abs_mul, abs_of_nonneg hτ.1]
    calc τ * |δ| ≤ 1 * |δ| := mul_le_mul_of_nonneg_right hτ.2 (abs_nonneg _)
      _ ≤ r0 := by linarith
  have hF_deriv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - τ) * δ ^ 2 * deformK2 hd hz hUz R s (τ * δ) a b) τ := fun τ hτ => by
    have hm := hmem_r0 τ hτ
    have hd_mul : HasDerivAt (fun x => x * δ) δ τ := by simpa using (hasDerivAt_id τ).mul_const δ
    have h1 : HasDerivAt (fun x => g (x * δ)) (g1 (τ * δ) * δ) τ := by
      change HasDerivAt (g ∘ fun x => x * δ) _ τ; exact (hg_deriv (τ * δ) hm).comp τ hd_mul
    have h2 : HasDerivAt (fun x => (1 - x) * δ) (-δ) τ := by
      simpa using ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).mul_const δ
    have h3 : HasDerivAt (fun x => g1 (x * δ)) (deformK2 hd hz hUz R s (τ * δ) a b * δ) τ := by
      change HasDerivAt (g1 ∘ fun x => x * δ) _ τ; exact (hg_deriv2 (τ * δ) hm).comp τ hd_mul
    exact (h1.add (h2.mul h3)).congr_deriv (by ring)
  have hK2_cont : ContinuousOn (fun τ => (1 - τ) * δ ^ 2 * deformK2 hd hz hUz R s (τ * δ) a b) (Set.uIcc 0 1) := by
    have hS_o : IsOpen (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hc_v : ∀ (F_m : ℝ → Amb d → Amb d),
        ContDiffOn ℝ ∞ (fun q : ℝ × Amb d => F_m q.1 q.2)
          (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) →
        ContinuousOn (fun τ : ℝ => R • J (F_m (τ * δ) (R⁻¹ • J.symm a)) - R • J (F_m (τ * δ) (R⁻¹ • J.symm b)))
          (Set.uIcc 0 1) := fun F_m hFm => by
      have hc1 : ∀ x : Amb d, ‖x - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R →
          ContinuousOn (fun τ : ℝ => R • J (F_m (τ * δ) (R⁻¹ • J.symm x))) (Set.uIcc 0 1) := fun x hx =>
        (J.continuous.const_smul R).comp_continuousOn
          (hFm.continuousOn.comp ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
            fun τ hτ => ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; change |τ * δ| < 1 / 2; linarith only [hmem_r0 τ hτ, hr0_le],
              by simp [Metric.mem_ball, dist_eq_norm]; exact hconv x hx⟩)
      exact (hc1 a ha).sub (hc1 b hb)
    have hv0_c : ContinuousOn (fun τ => v0 (τ * δ)) (Set.uIcc 0 1) := hc_v _ (modelDeformExt_contDiffOn hd)
    have hv1_c : ContinuousOn (fun τ => v1 (τ * δ)) (Set.uIcc 0 1) := hc_v _ (modelDeformD1_contDiffOn hd)
    have hv2_c : ContinuousOn (fun τ => v2 (τ * δ)) (Set.uIcc 0 1) := hc_v _ (modelDeformD2_contDiffOn hd)
    have hnsq_c : ContinuousOn (fun τ => ‖v0 (τ * δ)‖ ^ 2) (Set.uIcc 0 1) := (hv0_c.norm).pow 2
    have hnsq_ne : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, ‖v0 (τ * δ)‖ ^ 2 ≠ 0 := fun τ hτ =>
      (sq_pos_of_pos (hv0_pos (τ * δ) (hmem_r0 τ hτ))).ne'
    refine ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).mul ?_
    exact ((continuousOn_const.mul (hnsq_c.rpow_const fun τ hτ => Or.inl (hnsq_ne τ hτ))).mul ((hv0_c.inner hv1_c).pow 2)).sub
      ((continuousOn_const.mul (hnsq_c.rpow_const fun τ hτ => Or.inl (hnsq_ne τ hτ))).mul
        ((hv1_c.inner hv1_c).add (hv0_c.inner hv2_c)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hK2_cont.intervalIntegrable
  rw [intervalIntegral.integral_of_le zero_le_one] at hftc
  have hpull : ∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) * δ ^ 2 * deformK2 hd hz hUz R s (τ * δ) a b =
      δ ^ 2 * ∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) * deformK2 hd hz hUz R s (τ * δ) a b := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ _ => by ring
  have hF1 : F 1 = ‖eaDeformExt hd hz hUz R δ a - eaDeformExt hd hz hUz R δ b‖ ^ (-s) := by
    dsimp only [F]; rw [one_mul, sub_self, zero_mul, zero_mul, add_zero, hg_eq]
  have hF0 : F 0 = ‖a - b‖ ^ (-s) + δ * deformK1 hd z U R s a b := by
    dsimp only [F, g1]
    rw [zero_mul, sub_zero, one_mul, hg_eq, hv0_zero]
    congr 1; congr 1
    dsimp only [deformK1]
    have hv1_0 : v1 0 = Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) a -
        Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) b := by
      dsimp only [v1]
      rw [eaDeformD1_zero_eq_eaDeformVec hd hz hUz hR (by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]),
        eaDeformD1_zero_eq_eaDeformVec hd hz hUz hR (by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR])]
    rw [hv1_0, real_inner_comm (a - b)]
    have hpow : (‖a - b‖ ^ 2) ^ (-s / 2 - 1) = ‖a - b‖ ^ (-s - 2) := by
      rw [← Real.rpow_natCast ‖a - b‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    rw [hpow]
  rw [hpull, hF1, hF0] at hftc
  linarith

/-- Difference-field smoothness and scaled derivative bounds for `R • J (F_m τ (R⁻¹ • J.symm a)) - ...`. -/
private lemma deform_field_diff_bounds {d : ℕ} (hd : 2 ≤ d) (k_ord : ℕ)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {R r M_f Mv : ℝ} (hR : 0 < R) (hr_pos : 0 < r) (hr_le_R : r ≤ R)
    (hMf1 : 1 ≤ M_f) (hMf_le : M_f ≤ Mv / 2)
    {F_m : ℝ → Amb d → Amb d}
    (hFm_cd : ContDiffOn ℝ ∞ (fun q : ℝ × Amb d => F_m q.1 q.2)
      (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)))
    (hFm_bd : ∀ l ≤ max k_ord 1, ∀ q ∈ Metric.closedBall (0 : ℝ) (1 / 4) ×ˢ
        Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 8),
      ‖iteratedFDeriv ℝ l (fun w : ℝ × Amb d => F_m w.1 w.2) q‖ ≤ M_f)
    {τ : ℝ} (hτ : |τ| ≤ deformDelta0 d hd) :
    let J := Part4aEqualAreaAndDiv.frameIso d z hz U hUz
    let G : Amb d × Amb d → Amb d := fun q =>
      R • J (F_m τ (R⁻¹ • J.symm q.1)) - R • J (F_m τ (R⁻¹ • J.symm q.2))
    ContDiffOn ℝ ∞ G
      (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ
        Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)) ∧
    (∀ a b : Amb d, ‖a - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R →
      ‖b - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R →
      ‖G (a, b)‖ ≤ (Mv / 2) * ‖a - b‖ ∧
      (‖a - b‖ ≤ 2 * r → ∀ l ≤ k_ord, ‖iteratedFDeriv ℝ l G (a, b)‖ ≤ (2 * Mv * r) * r ^ (-(l : ℝ)))) := by
  intro J G
  let S_o : Set (ℝ × Amb d) :=
    Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)
  have hS_o : IsOpen S_o := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hJ_z0 : J (Part4aEqualAreaAndDiv.z0 d) = z := Part4aEqualAreaAndDiv.frameIso_apply_z0 d z hz U hUz
  have hc'_R : 0 < Part4aEqualAreaAndDiv.c_ea' d * R := mul_pos (Part4aEqualAreaAndDiv.c_ea'_pos d hd) hR
  have h8_lt_4 : (Part4aEqualAreaAndDiv.c_ea' d / 8) * R < (Part4aEqualAreaAndDiv.c_ea' d / 4) * R := by
    have h1 : (Part4aEqualAreaAndDiv.c_ea' d / 8) * R = (1 / 8 : ℝ) * (Part4aEqualAreaAndDiv.c_ea' d * R) := by ring
    have h2 : (Part4aEqualAreaAndDiv.c_ea' d / 4) * R = (1 / 4 : ℝ) * (Part4aEqualAreaAndDiv.c_ea' d * R) := by ring
    linarith only [h1, h2, hc'_R]
  have hτ_ball : τ ∈ Metric.ball (0 : ℝ) (1 / 2) := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith [(deformDelta0_spec hd).2.1]
  have hτ_4 : |τ| ≤ 1 / 4 := hτ.trans (deformDelta0_spec hd).2.1
  have hslice_cd : ContDiffOn ℝ ∞ (F_m τ)
      (Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) := by
    change ContDiffOn ℝ ∞ ((fun q : ℝ × Amb d => F_m q.1 q.2) ∘ fun p : Amb d => (τ, p)) _
    exact hFm_cd.comp ((contDiffOn_const (c := τ)).prodMk contDiffOn_id) fun p hp => ⟨hτ_ball, hp⟩
  let L_in : Amb d →L[ℝ] Amb d := R⁻¹ • J.symm.toContinuousLinearMap
  let L_out : Amb d →L[ℝ] Amb d := R • J.toContinuousLinearMap
  have hmaps_in : Set.MapsTo L_in (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R))
      (Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) := fun x hx => by
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    have heq : L_in x - Part4aEqualAreaAndDiv.z0 d = R⁻¹ • J.symm (x - R • z) := by
      dsimp only [L_in]; simp only [smul_apply]
      rw [map_sub, map_smul, show J.symm z = Part4aEqualAreaAndDiv.z0 d by rw [← hJ_z0, J.symm_apply_apply],
        smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]; rfl
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), J.symm.norm_map, inv_mul_eq_div, div_lt_iff₀ hR]
    exact hx
  have hone_cd : ContDiffOn ℝ ∞ (fun x => L_out (F_m τ (L_in x)))
      (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)) :=
    L_out.contDiff.comp_contDiffOn (hslice_cd.comp L_in.contDiff.contDiffOn hmaps_in)
  let B_ball : Set (Amb d) := Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)
  have hG_cd : ContDiffOn ℝ ∞ G (B_ball ×ˢ B_ball) :=
    (hone_cd.comp contDiffOn_fst fun q (hq : q ∈ B_ball ×ˢ B_ball) => hq.1).sub
      (hone_cd.comp contDiffOn_snd fun q (hq : q ∈ B_ball ×ˢ B_ball) => hq.2)
  have hslice_bd : ∀ l ≤ max k_ord 1, ∀ p ∈ Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 8),
      ‖iteratedFDeriv ℝ l (F_m τ) p‖ ≤ M_f := fun l hl p hp => by
    have hp_o : p ∈ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hp
      rw [Metric.mem_ball, dist_eq_norm]; linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
    have hcomp_inr : F_m τ = fun p' => (fun w : ℝ × Amb d => F_m w.1 w.2)
        ((τ, (0 : Amb d)) + ContinuousLinearMap.inr ℝ ℝ (Amb d) p') := by ext p'; simp
    have hpt : (τ, (0 : Amb d)) + ContinuousLinearMap.inr ℝ ℝ (Amb d) p = (τ, p) := by simp
    have hadd := Part4bGeomOps.iteratedFDeriv_comp_add_clm_of_open hS_o hFm_cd (τ, (0 : Amb d))
      (ContinuousLinearMap.inr ℝ ℝ (Amb d)) (x := p) (by rw [hpt]; exact ⟨hτ_ball, hp_o⟩) (k := l) (by simp)
    rw [hcomp_inr, hadd, hpt]
    have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (Amb d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [Prod.norm_def]
    calc ‖(iteratedFDeriv ℝ l (fun w : ℝ × Amb d => F_m w.1 w.2) (τ, p)).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inr ℝ ℝ (Amb d))‖
        ≤ ‖iteratedFDeriv ℝ l (fun w : ℝ × Amb d => F_m w.1 w.2) (τ, p)‖ *
            ∏ _i : Fin l, ‖ContinuousLinearMap.inr ℝ ℝ (Amb d)‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖iteratedFDeriv ℝ l (fun w : ℝ × Amb d => F_m w.1 w.2) (τ, p)‖ * 1 :=
          mul_le_mul_of_nonneg_left (by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_one₀ (norm_nonneg _) hinr) (norm_nonneg _)
      _ ≤ M_f := by
          rw [mul_one]
          exact hFm_bd l hl (τ, p) ⟨by simpa [Metric.mem_closedBall, Real.dist_eq] using hτ_4, hp⟩
  have hcb : ∀ x : Amb d, ‖x - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R →
      L_in x ∈ Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 8) := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have heq : L_in x - Part4aEqualAreaAndDiv.z0 d = R⁻¹ • J.symm (x - R • z) := by
      dsimp only [L_in]; simp only [smul_apply]
      rw [map_sub, map_smul, show J.symm z = Part4aEqualAreaAndDiv.z0 d by rw [← hJ_z0, J.symm_apply_apply],
        smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]; rfl
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), J.symm.norm_map, inv_mul_eq_div, div_le_iff₀ hR]
    exact hx
  have hLout_n : ‖L_out‖ ≤ R := ContinuousLinearMap.opNorm_le_bound _ hR.le fun v => by
    dsimp only [L_out]; rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (J.norm_map v).le hR.le
  have hLin_n : ‖L_in‖ ≤ R⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hR.le) fun v => by
    dsimp only [L_in]; rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact mul_le_mul_of_nonneg_left (J.symm.norm_map v).le (inv_nonneg.mpr hR.le)
  have hone_d : ∀ l, 1 ≤ l → l ≤ k_ord → ∀ x : Amb d, ‖x - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R →
      ‖iteratedFDeriv ℝ l (fun y => L_out (F_m τ (L_in y))) x‖ ≤ M_f * R ^ (1 - (l : ℝ)) := fun l hl1 hlk x hx => by
    have hx_o : x ∈ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith only [hx, h8_lt_4]
    have h1 := L_out.iteratedFDeriv_comp_left ((hslice_cd.comp L_in.contDiff.contDiffOn hmaps_in).contDiffAt
      (Metric.isOpen_ball.mem_nhds hx_o)) (i := l) (by simp)
    change ‖iteratedFDeriv ℝ l (⇑L_out ∘ F_m τ ∘ ⇑L_in) x‖ ≤ _
    rw [h1]
    have h2 := Part4bGeomOps.norm_iteratedFDeriv_comp_clm_le_of_open Metric.isOpen_ball hslice_cd L_in hLin_n (hmaps_in hx_o) (k := l) (by simp)
    have hpow : R * (R⁻¹) ^ l = R ^ (1 - (l : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast R l, Real.rpow_sub hR, Real.rpow_one, div_eq_mul_inv]
    calc ‖L_out.compContinuousMultilinearMap (iteratedFDeriv ℝ l (F_m τ ∘ ⇑L_in) x)‖
        ≤ ‖L_out‖ * ‖iteratedFDeriv ℝ l (F_m τ ∘ ⇑L_in) x‖ := L_out.norm_compContinuousMultilinearMap_le _
      _ ≤ R * (M_f * (R⁻¹) ^ l) :=
          mul_le_mul hLout_n (h2.trans (mul_le_mul_of_nonneg_right (hslice_bd l (by omega) _ (hcb x hx))
            (by positivity))) (norm_nonneg _) hR.le
      _ = M_f * R ^ (1 - (l : ℝ)) := by rw [← hpow]; ring
  refine ⟨hG_cd, fun a b ha hb => ?_⟩
  have hlip : ‖G (a, b)‖ ≤ (Mv / 2) * ‖a - b‖ := by
    have hmvt := (convex_closedBall (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 8)).norm_image_sub_le_of_norm_fderiv_le
      (f := F_m τ) (C := M_f)
      (fun w hw => (hslice_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
        (by rw [Metric.mem_closedBall, dist_eq_norm] at hw; rw [Metric.mem_ball, dist_eq_norm]; linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]))).differentiableAt (by simp))
      (fun w hw => by rw [← norm_iteratedFDeriv_one]; exact hslice_bd 1 (le_max_right _ _) w hw)
      (hcb b hb) (hcb a ha)
    have hG_n : ‖G (a, b)‖ = R * ‖F_m τ (L_in a) - F_m τ (L_in b)‖ := by
      dsimp only [G, L_in]; rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, J.norm_map]; rfl
    have hL_n : ‖L_in a - L_in b‖ = R⁻¹ * ‖a - b‖ := by
      dsimp only [L_in]; rw [← map_sub, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]; exact congrArg (R⁻¹ * ·) (J.symm.norm_map (a - b))
    rw [hG_n]
    calc R * ‖F_m τ (L_in a) - F_m τ (L_in b)‖ ≤ R * (M_f * ‖L_in a - L_in b‖) := mul_le_mul_of_nonneg_left hmvt hR.le
      _ = M_f * ‖a - b‖ := by rw [hL_n]; field_simp [hR.ne']
      _ ≤ (Mv / 2) * ‖a - b‖ := mul_le_mul_of_nonneg_right hMf_le (norm_nonneg _)
  refine ⟨hlip, fun hab l hl => ?_⟩
  by_cases hl0 : l = 0
  · subst hl0; rw [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    have hMv_nn : 0 ≤ Mv := by linarith only [hMf1, hMf_le]
    calc ‖G (a, b)‖ ≤ (Mv / 2) * ‖a - b‖ := hlip
      _ ≤ (Mv / 2) * (2 * r) := mul_le_mul_of_nonneg_left hab (by linarith only [hMv_nn])
      _ ≤ 2 * Mv * r := by linarith only [mul_nonneg hMv_nn hr_pos.le]
  · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
    have h1l_le : (1 : ℝ) - (l : ℝ) ≤ 0 := by linarith [show (1 : ℝ) ≤ (l : ℝ) by exact_mod_cast hl1]
    have ha_o : a ∈ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith only [ha, h8_lt_4]
    have hb_o : b ∈ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith only [hb, h8_lt_4]
    have hfst_cd : ContDiffAt ℝ l (fun q : Amb d × Amb d => L_out (F_m τ (L_in q.1))) (a, b) :=
      ((hone_cd.contDiffAt (Metric.isOpen_ball.mem_nhds ha_o)).comp (a, b) contDiffAt_fst).of_le (by simp)
    have hsnd_cd : ContDiffAt ℝ l (fun q : Amb d × Amb d => L_out (F_m τ (L_in q.2))) (a, b) :=
      ((hone_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hb_o)).comp (a, b) contDiffAt_snd).of_le (by simp)
    change ‖iteratedFDeriv ℝ l ((fun q : Amb d × Amb d => L_out (F_m τ (L_in q.1))) -
      (fun q : Amb d × Amb d => L_out (F_m τ (L_in q.2)))) (a, b)‖ ≤ _
    rw [iteratedFDeriv_sub_apply hfst_cd hsnd_cd]
    have hfn : ‖ContinuousLinearMap.fst ℝ (Amb d) (Amb d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp [Prod.norm_def]
    have hsn : ‖ContinuousLinearMap.snd ℝ (Amb d) (Amb d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp [Prod.norm_def]
    have hbf := Part4bGeomOps.norm_iteratedFDeriv_comp_clm_le_of_open Metric.isOpen_ball hone_cd
      (ContinuousLinearMap.fst ℝ (Amb d) (Amb d)) hfn (x := (a, b)) ha_o (k := l) (by simp)
    have hbs := Part4bGeomOps.norm_iteratedFDeriv_comp_clm_le_of_open Metric.isOpen_ball hone_cd
      (ContinuousLinearMap.snd ℝ (Amb d) (Amb d)) hsn (x := (a, b)) hb_o (k := l) (by simp)
    have hpow_r : R ^ (1 - (l : ℝ)) ≤ r * r ^ (-(l : ℝ)) := by
      calc R ^ (1 - (l : ℝ)) ≤ r ^ (1 - (l : ℝ)) := Real.rpow_le_rpow_of_nonpos hr_pos hr_le_R h1l_le
        _ = r * r ^ (-(l : ℝ)) := by rw [sub_eq_add_neg, Real.rpow_add hr_pos, Real.rpow_one]
    have ha1 : ‖iteratedFDeriv ℝ l (fun q : Amb d × Amb d => L_out (F_m τ (L_in q.1))) (a, b)‖ ≤
        M_f * R ^ (1 - (l : ℝ)) :=
      hbf.trans (by rw [one_pow, mul_one]; exact hone_d l hl1 hl a ha)
    have hb1 : ‖iteratedFDeriv ℝ l (fun q : Amb d × Amb d => L_out (F_m τ (L_in q.2))) (a, b)‖ ≤
        M_f * R ^ (1 - (l : ℝ)) :=
      hbs.trans (by rw [one_pow, mul_one]; exact hone_d l hl1 hl b hb)
    calc ‖iteratedFDeriv ℝ l (fun q : Amb d × Amb d => L_out (F_m τ (L_in q.1))) (a, b) -
            iteratedFDeriv ℝ l (fun q : Amb d × Amb d => L_out (F_m τ (L_in q.2))) (a, b)‖
        ≤ ‖iteratedFDeriv ℝ l (fun q : Amb d × Amb d => L_out (F_m τ (L_in q.1))) (a, b)‖ +
          ‖iteratedFDeriv ℝ l (fun q : Amb d × Amb d => L_out (F_m τ (L_in q.2))) (a, b)‖ := norm_sub_le _ _
      _ ≤ M_f * R ^ (1 - (l : ℝ)) + M_f * R ^ (1 - (l : ℝ)) := add_le_add ha1 hb1
      _ = (2 * M_f) * R ^ (1 - (l : ℝ)) := by ring
      _ ≤ (2 * Mv) * (r * r ^ (-(l : ℝ))) :=
          mul_le_mul (by linarith only [hMf1, hMf_le]) hpow_r (Real.rpow_nonneg hR.le _) (by linarith only [hMf1, hMf_le])
      _ = (2 * Mv * r) * r ^ (-(l : ℝ)) := by ring

/-- Dimensionless rescaled `rpow` and inner-product derivative bounds on an open set. -/
private lemma deform_rpow_inner_rescaled_bounds {d : ℕ} (k_ord : ℕ)
    {r Mv α_p C_p : ℝ} (hr_pos : 0 < r) (hMv : 1 ≤ Mv) (hCp : 1 ≤ C_p)
    (hrp_a : ∀ j ≤ k_ord, ∀ u : ℝ, 0 < u →
      ‖iteratedFDeriv ℝ j (fun τ : ℝ => τ ^ α_p) u‖ ≤ C_p * u ^ (α_p - (j : ℝ)))
    {E_open : Set (Amb d × Amb d)} (hEo : IsOpen E_open) {q : Amb d × Amb d} (hqE : q ∈ E_open)
    {f0 : Amb d × Amb d → Amb d} (hf0_cd : ContDiffOn ℝ ∞ f0 E_open)
    (hf0_bd : ∀ i ≤ k_ord, ‖iteratedFDeriv ℝ i f0 q‖ ≤ (2 * Mv * r) * r ^ (-(i : ℝ)))
    (hf0_lo : (1 / 4) * r ≤ ‖f0 q‖) (hf0_hi : ‖f0 q‖ ≤ 3 * r) :
    let D_u : ℝ := (2 ^ k_ord : ℝ) * (2 * Mv) ^ 2 + 1
    let U_p : ℝ := C_p * max ((1 / 16 : ℝ) ^ α_p) ((9 : ℝ) ^ α_p) * (16 : ℝ) ^ k_ord
    let B_p : ℝ := (k_ord.factorial : ℝ) * U_p * D_u ^ k_ord
    ∀ i ≤ k_ord, ‖iteratedFDeriv ℝ i (fun p => (r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) ^ α_p) q‖ ≤
      B_p * r ^ (-(i : ℝ)) := by
  intro D_u U_p B_p i hi
  have hDu_ge : 1 ≤ D_u := by
    dsimp only [D_u]; linarith [show 0 ≤ (2 ^ k_ord : ℝ) * (2 * Mv) ^ 2 by positivity]
  have hUp_nn : 0 ≤ U_p := by
    have : 0 ≤ max ((1 / 16 : ℝ) ^ α_p) ((9 : ℝ) ^ α_p) :=
      le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
    positivity
  let u_fn : Amb d × Amb d → ℝ := fun p => r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ
  have hu_cd : ContDiffOn ℝ ∞ u_fn E_open := contDiffOn_const.mul (hf0_cd.inner ℝ hf0_cd)
  have hu_val : u_fn q = (‖f0 q‖ / r) ^ 2 := by
    dsimp only [u_fn]; rw [real_inner_self_eq_norm_sq, div_pow, div_eq_mul_inv,
      ← Real.rpow_natCast r 2, ← Real.rpow_neg hr_pos.le]; push_cast; ring
  have hu_lo : (1 / 16 : ℝ) ≤ u_fn q := by
    rw [hu_val]
    have h1 : (1 / 4 : ℝ) ≤ ‖f0 q‖ / r := (le_div_iff₀ hr_pos).mpr hf0_lo
    nlinarith
  have hu_hi : u_fn q ≤ 9 := by
    rw [hu_val]
    have h1 : ‖f0 q‖ / r ≤ 3 := (div_le_iff₀ hr_pos).mpr hf0_hi
    nlinarith [div_nonneg (norm_nonneg (f0 q)) hr_pos.le]
  have hu_bd : ∀ j ≤ k_ord, ‖iteratedFDeriv ℝ j u_fn q‖ ≤ D_u * r ^ (-(j : ℝ)) := fun j hj => by
    have h1 := Part4bGeomOps.norm_iteratedFDerivWithin_inner_rescaled hEo hqE hr_pos
      (by positivity) (by positivity) (hf0_cd.of_le (by simp)) (hf0_cd.of_le (by simp)) hf0_bd hf0_bd hj
    have hsc : iteratedFDeriv ℝ j u_fn q = r ^ (-2 : ℝ) • iteratedFDeriv ℝ j (fun p => ⟪f0 p, f0 p⟫_ℝ) q :=
      iteratedFDeriv_const_smul_apply' (a := r ^ (-2 : ℝ)) ((hf0_cd.inner ℝ hf0_cd).contDiffAt (hEo.mem_nhds hqE) |>.of_le (by simp))
    rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
    have hrc : r ^ (-2 : ℝ) * ((2 ^ k_ord : ℝ) * (2 * Mv * r) * (2 * Mv * r)) = (2 ^ k_ord : ℝ) * (2 * Mv) ^ 2 := by
      have hr2 : r ^ (-2 : ℝ) * (r * r) = 1 := by
        rw [← sq, ← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos]; norm_num
      calc r ^ (-2 : ℝ) * ((2 ^ k_ord : ℝ) * (2 * Mv * r) * (2 * Mv * r))
          = (2 ^ k_ord : ℝ) * (2 * Mv) ^ 2 * (r ^ (-2 : ℝ) * (r * r)) := by ring
        _ = (2 ^ k_ord : ℝ) * (2 * Mv) ^ 2 := by rw [hr2, mul_one]
    calc r ^ (-2 : ℝ) * ‖iteratedFDeriv ℝ j (fun p => ⟪f0 p, f0 p⟫_ℝ) q‖
        ≤ r ^ (-2 : ℝ) * (((2 ^ k_ord : ℝ) * (2 * Mv * r) * (2 * Mv * r)) * r ^ (-(j : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 ^ k_ord : ℝ) * (2 * Mv) ^ 2) * r ^ (-(j : ℝ)) := by rw [← mul_assoc, hrc]
      _ ≤ D_u * r ^ (-(j : ℝ)) := mul_le_mul_of_nonneg_right (by dsimp only [D_u]; linarith) (by positivity)
  let E_pos : Set (Amb d × Amb d) := E_open ∩ u_fn ⁻¹' Set.Ioi (0 : ℝ)
  have hEpos_o : IsOpen E_pos := hu_cd.continuousOn.isOpen_inter_preimage hEo isOpen_Ioi
  have hqEp : q ∈ E_pos := ⟨hqE, by change 0 < u_fn q; linarith⟩
  have hmaps : Set.MapsTo u_fn E_pos (Set.Ioi (0 : ℝ)) := fun _ hp => hp.2
  have hga_cd : ContDiffOn ℝ ∞ (fun τ : ℝ => τ ^ α_p) (Set.Ioi (0 : ℝ)) :=
    contDiffOn_id.rpow_const_of_ne (p := α_p) (fun τ hτ => (Set.mem_Ioi.mp hτ).ne')
  have hga_bd : ∀ j ≤ i, ‖iteratedFDeriv ℝ j (fun τ : ℝ => τ ^ α_p) (u_fn q)‖ ≤ U_p := fun j hj => by
    have h1 := hrp_a j (by omega) (u_fn q) (by linarith)
    have hsplit : (u_fn q) ^ (α_p - (j : ℝ)) = (u_fn q) ^ α_p * (u_fn q) ^ (-(j : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add (by linarith)]
    have ha_le : (u_fn q) ^ α_p ≤ max ((1 / 16 : ℝ) ^ α_p) ((9 : ℝ) ^ α_p) := by
      rcases le_or_gt 0 α_p with hα | hα
      · exact (Real.rpow_le_rpow (by linarith) hu_hi hα).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hu_lo hα.le).trans (le_max_left _ _)
    have hj_le : (u_fn q) ^ (-(j : ℝ)) ≤ (16 : ℝ) ^ k_ord := by
      have h2 := Real.rpow_le_rpow_of_nonpos (by norm_num) hu_lo (neg_nonpos.mpr (Nat.cast_nonneg j))
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, Real.rpow_natCast] at h2
      exact h2.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [hsplit] at h1
    calc ‖iteratedFDeriv ℝ j (fun τ : ℝ => τ ^ α_p) (u_fn q)‖
        ≤ C_p * ((u_fn q) ^ α_p * (u_fn q) ^ (-(j : ℝ))) := h1
      _ ≤ C_p * (max ((1 / 16 : ℝ) ^ α_p) ((9 : ℝ) ^ α_p) * (16 : ℝ) ^ k_ord) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ha_le hj_le (by positivity)
            (le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _))) (by linarith)
      _ = U_p := by dsimp only [U_p]; ring
  have hcomp := norm_iteratedFDeriv_comp_unit_scale hEpos_o isOpen_Ioi hmaps hqEp hga_cd
    (hu_cd.mono fun _ hp => hp.1) (by simp) hr_pos hUp_nn hDu_ge hga_bd (fun j _ hj => hu_bd j (by omega))
  refine hcomp.trans ?_
  have hfac : (i.factorial : ℝ) ≤ (k_ord.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
  have hDp : D_u ^ i ≤ D_u ^ k_ord := pow_le_pow_right₀ hDu_ge hi
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right hfac hUp_nn) hDp (by positivity) (by positivity)) (by positivity)

/-- Pointwise short-range upper bounds for `deformK2` and `deformK1`. -/
private lemma deform_kernels_pointwise_bounds {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs_pos : 0 < s)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {R W t Mv : ℝ} (hR : 0 < R) (hW_pos : 0 < W) (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R)
    (ht : |t| ≤ deformDelta0 d hd) (hMv : 1 ≤ Mv)
    {a b : Amb d} (ha : ‖a - R • z‖ ≤ 4 * W) (hb : ‖b - R • z‖ ≤ 4 * W) (hab : a ≠ b)
    (hv0_hi : ‖eaDeformExt hd hz hUz R t a - eaDeformExt hd hz hUz R t b‖ ≤ Mv * ‖a - b‖)
    (hv1_hi : ‖eaDeformD1 hd hz hUz R t a - eaDeformD1 hd hz hUz R t b‖ ≤ Mv * ‖a - b‖)
    (hv2_hi : ‖eaDeformD2 hd hz hUz R t a - eaDeformD2 hd hz hUz R t b‖ ≤ Mv * ‖a - b‖)
    (hv10_hi : ‖eaDeformD1 hd hz hUz R 0 a - eaDeformD1 hd hz hUz R 0 b‖ ≤ Mv * ‖a - b‖) :
    let C_pt : ℝ := s * (s + 2) * (2 : ℝ) ^ (s + 4) * (Mv ^ 2) ^ 2 +
      s * (2 : ℝ) ^ (s + 2) * (2 * Mv ^ 2) + s * Mv + 1
    |deformK2 hd hz hUz R s t a b| ≤ C_pt * ‖a - b‖ ^ (-s) ∧
    |deformK1 hd z U R s a b| ≤ C_pt * ‖a - b‖ ^ (-s) := by
  intro C_pt
  have ha8 : ‖a - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith
  have hb8 : ‖b - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith
  have hnorm_ab : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  set v0 := eaDeformExt hd hz hUz R t a - eaDeformExt hd hz hUz R t b
  set v1 := eaDeformD1 hd hz hUz R t a - eaDeformD1 hd hz hUz R t b
  set v2 := eaDeformD2 hd hz hUz R t a - eaDeformD2 hd hz hUz R t b
  have hv0_lo : (1 / 2) * ‖a - b‖ ≤ ‖v0‖ := (eaDeformExt_bilip hd hz hUz hR ht ha8 hb8).1
  have hrp_4 : (‖v0‖ ^ 2) ^ (-s / 2 - 2) ≤ (2 : ℝ) ^ (s + 4) * ‖a - b‖ ^ (-s - 4) := by
    have h1 : (‖v0‖ ^ 2) ^ (-s / 2 - 2) = ‖v0‖ ^ (-s - 4) := by
      rw [← Real.rpow_natCast ‖v0‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
    rw [h1]
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hv0_lo (show -s - 4 ≤ 0 by linarith)
    rw [Real.mul_rpow (by norm_num) hnorm_ab.le, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), show -(-s - 4) = s + 4 by ring] at h2
    exact h2
  have hrp_2 : (‖v0‖ ^ 2) ^ (-s / 2 - 1) ≤ (2 : ℝ) ^ (s + 2) * ‖a - b‖ ^ (-s - 2) := by
    have h1 : (‖v0‖ ^ 2) ^ (-s / 2 - 1) = ‖v0‖ ^ (-s - 2) := by
      rw [← Real.rpow_natCast ‖v0‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
    rw [h1]
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hv0_lo (show -s - 2 ≤ 0 by linarith)
    rw [Real.mul_rpow (by norm_num) hnorm_ab.le, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), show -(-s - 2) = s + 2 by ring] at h2
    exact h2
  have h01 : |⟪v0, v1⟫_ℝ| ≤ Mv ^ 2 * ‖a - b‖ ^ 2 := by
    calc |⟪v0, v1⟫_ℝ| ≤ ‖v0‖ * ‖v1‖ := abs_real_inner_le_norm v0 v1
      _ ≤ (Mv * ‖a - b‖) * (Mv * ‖a - b‖) := mul_le_mul hv0_hi hv1_hi (norm_nonneg _) (by positivity)
      _ = Mv ^ 2 * ‖a - b‖ ^ 2 := by ring
  have h11 : |⟪v1, v1⟫_ℝ| ≤ Mv ^ 2 * ‖a - b‖ ^ 2 := by
    calc |⟪v1, v1⟫_ℝ| ≤ ‖v1‖ * ‖v1‖ := abs_real_inner_le_norm v1 v1
      _ ≤ (Mv * ‖a - b‖) * (Mv * ‖a - b‖) := mul_le_mul hv1_hi hv1_hi (norm_nonneg _) (by positivity)
      _ = Mv ^ 2 * ‖a - b‖ ^ 2 := by ring
  have h02 : |⟪v0, v2⟫_ℝ| ≤ Mv ^ 2 * ‖a - b‖ ^ 2 := by
    calc |⟪v0, v2⟫_ℝ| ≤ ‖v0‖ * ‖v2‖ := abs_real_inner_le_norm v0 v2
      _ ≤ (Mv * ‖a - b‖) * (Mv * ‖a - b‖) := mul_le_mul hv0_hi hv2_hi (norm_nonneg _) (by positivity)
      _ = Mv ^ 2 * ‖a - b‖ ^ 2 := by ring
  have hpow4 : ‖a - b‖ ^ (-s - 4) * (‖a - b‖ ^ 2) ^ 2 = ‖a - b‖ ^ (-s) := by
    rw [← pow_mul, ← Real.rpow_natCast ‖a - b‖ (2 * 2), ← Real.rpow_add hnorm_ab]; congr 1; push_cast; ring
  have hpow2 : ‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2 = ‖a - b‖ ^ (-s) := by
    rw [← Real.rpow_natCast ‖a - b‖ 2, ← Real.rpow_add hnorm_ab]; congr 1; push_cast; ring
  constructor
  · dsimp only [deformK2]
    have ht1 : |s * (s + 2) * (‖v0‖ ^ 2) ^ (-s / 2 - 2) * ⟪v0, v1⟫_ℝ ^ 2| ≤
        s * (s + 2) * (2 : ℝ) ^ (s + 4) * (Mv ^ 2) ^ 2 * ‖a - b‖ ^ (-s) := by
      rw [abs_of_nonneg (by positivity)]
      have hsq : ⟪v0, v1⟫_ℝ ^ 2 ≤ (Mv ^ 2) ^ 2 * (‖a - b‖ ^ 2) ^ 2 := by
        rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h01 2
      calc s * (s + 2) * (‖v0‖ ^ 2) ^ (-s / 2 - 2) * ⟪v0, v1⟫_ℝ ^ 2
          ≤ s * (s + 2) * ((2 : ℝ) ^ (s + 4) * ‖a - b‖ ^ (-s - 4)) * ((Mv ^ 2) ^ 2 * (‖a - b‖ ^ 2) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrp_4 (by positivity)) hsq (sq_nonneg _) (by positivity)
        _ = s * (s + 2) * (2 : ℝ) ^ (s + 4) * (Mv ^ 2) ^ 2 * (‖a - b‖ ^ (-s - 4) * (‖a - b‖ ^ 2) ^ 2) := by ring
        _ = s * (s + 2) * (2 : ℝ) ^ (s + 4) * (Mv ^ 2) ^ 2 * ‖a - b‖ ^ (-s) := by rw [hpow4]
    have ht2 : |s * (‖v0‖ ^ 2) ^ (-s / 2 - 1) * (⟪v1, v1⟫_ℝ + ⟪v0, v2⟫_ℝ)| ≤
        s * (2 : ℝ) ^ (s + 2) * (2 * Mv ^ 2) * ‖a - b‖ ^ (-s) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum : |⟪v1, v1⟫_ℝ + ⟪v0, v2⟫_ℝ| ≤ (2 * Mv ^ 2) * ‖a - b‖ ^ 2 := by
        calc |⟪v1, v1⟫_ℝ + ⟪v0, v2⟫_ℝ| ≤ |⟪v1, v1⟫_ℝ| + |⟪v0, v2⟫_ℝ| := abs_add_le _ _
          _ ≤ Mv ^ 2 * ‖a - b‖ ^ 2 + Mv ^ 2 * ‖a - b‖ ^ 2 := add_le_add h11 h02
          _ = (2 * Mv ^ 2) * ‖a - b‖ ^ 2 := by ring
      calc s * (‖v0‖ ^ 2) ^ (-s / 2 - 1) * |⟪v1, v1⟫_ℝ + ⟪v0, v2⟫_ℝ|
          ≤ s * ((2 : ℝ) ^ (s + 2) * ‖a - b‖ ^ (-s - 2)) * ((2 * Mv ^ 2) * ‖a - b‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrp_2 hs_pos.le) hsum (abs_nonneg _) (by positivity)
        _ = s * (2 : ℝ) ^ (s + 2) * (2 * Mv ^ 2) * (‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2) := by ring
        _ = s * (2 : ℝ) ^ (s + 2) * (2 * Mv ^ 2) * ‖a - b‖ ^ (-s) := by rw [hpow2]
    calc |s * (s + 2) * (‖v0‖ ^ 2) ^ (-s / 2 - 2) * ⟪v0, v1⟫_ℝ ^ 2 -
            s * (‖v0‖ ^ 2) ^ (-s / 2 - 1) * (⟪v1, v1⟫_ℝ + ⟪v0, v2⟫_ℝ)|
        ≤ |s * (s + 2) * (‖v0‖ ^ 2) ^ (-s / 2 - 2) * ⟪v0, v1⟫_ℝ ^ 2| +
          |s * (‖v0‖ ^ 2) ^ (-s / 2 - 1) * (⟪v1, v1⟫_ℝ + ⟪v0, v2⟫_ℝ)| := abs_sub _ _
      _ ≤ (s * (s + 2) * (2 : ℝ) ^ (s + 4) * (Mv ^ 2) ^ 2 + s * (2 : ℝ) ^ (s + 2) * (2 * Mv ^ 2)) * ‖a - b‖ ^ (-s) := by
          linarith only [ht1, ht2]
      _ ≤ C_pt * ‖a - b‖ ^ (-s) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_pt]; linarith [show 0 ≤ s * Mv + 1 by positivity]) (by positivity)
  · dsimp only [deformK1]
    have hv10 : ‖Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) a -
        Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) b‖ ≤ Mv * ‖a - b‖ := by
      rw [← eaDeformD1_zero_eq_eaDeformVec hd hz hUz hR (by linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]),
        ← eaDeformD1_zero_eq_eaDeformVec hd hz hUz hR (by linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd])]
      exact hv10_hi
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hs_pos, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc s * ‖a - b‖ ^ (-s - 2) * |⟪Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) a -
            Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) b, a - b⟫_ℝ|
        ≤ s * ‖a - b‖ ^ (-s - 2) * (Mv * ‖a - b‖ * ‖a - b‖) :=
          mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv10 (norm_nonneg _))) (by positivity)
      _ = (s * Mv) * (‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2) := by ring
      _ = (s * Mv) * ‖a - b‖ ^ (-s) := by rw [hpow2]
      _ ≤ C_pt * ‖a - b‖ ^ (-s) := mul_le_mul_of_nonneg_right (by dsimp only [C_pt]; linarith [show 0 ≤ s * (s + 2) * (2 : ℝ) ^ (s + 4) * (Mv ^ 2) ^ 2 + s * (2 : ℝ) ^ (s + 2) * (2 * Mv ^ 2) + 1 by positivity]) (by positivity)

/-- Helper: scaled inner product `r^{-2} * ⟪f, g⟫` derivative bound at `q`. -/
private lemma deform_scaled_inner_deriv_bounds {d : ℕ} (k_ord : ℕ) {r Mv : ℝ}
    (hr_pos : 0 < r) (hMv : 1 ≤ Mv)
    {E_open : Set (Amb d × Amb d)} (hEo : IsOpen E_open) {q : Amb d × Amb d} (hqE : q ∈ E_open)
    {f g : Amb d × Amb d → Amb d} (hf_cd : ContDiffOn ℝ ∞ f E_open) (hg_cd : ContDiffOn ℝ ∞ g E_open)
    (hf_bd : ∀ i ≤ k_ord, ‖iteratedFDeriv ℝ i f q‖ ≤ (2 * Mv * r) * r ^ (-(i : ℝ)))
    (hg_bd : ∀ i ≤ k_ord, ‖iteratedFDeriv ℝ i g q‖ ≤ (2 * Mv * r) * r ^ (-(i : ℝ))) :
    ∀ i ≤ k_ord, ‖iteratedFDeriv ℝ i (fun p => r ^ (-2 : ℝ) * ⟪f p, g p⟫_ℝ) q‖ ≤
      ((2 ^ k_ord : ℝ) * (2 * Mv) ^ 2) * r ^ (-(i : ℝ)) := fun i hi => by
  have h1 := Part4bGeomOps.norm_iteratedFDerivWithin_inner_rescaled hEo hqE hr_pos
    (by positivity) (by positivity) (hf_cd.of_le (by simp)) (hg_cd.of_le (by simp)) hf_bd hg_bd hi
  have hsc : iteratedFDeriv ℝ i (fun p => r ^ (-2 : ℝ) * ⟪f p, g p⟫_ℝ) q =
      r ^ (-2 : ℝ) • iteratedFDeriv ℝ i (fun p => ⟪f p, g p⟫_ℝ) q :=
    iteratedFDeriv_const_smul_apply' (a := r ^ (-2 : ℝ))
      ((hf_cd.inner ℝ hg_cd).contDiffAt (hEo.mem_nhds hqE) |>.of_le (by simp))
  rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
  have hr2 : r ^ (-2 : ℝ) * (r * r) = 1 := by
    rw [← sq, ← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos]; norm_num
  calc r ^ (-2 : ℝ) * ‖iteratedFDeriv ℝ i (fun p => ⟪f p, g p⟫_ℝ) q‖
      ≤ r ^ (-2 : ℝ) * (((2 ^ k_ord : ℝ) * (2 * Mv * r) * (2 * Mv * r)) * r ^ (-(i : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 ^ k_ord : ℝ) * (2 * Mv) ^ 2 * (r ^ (-2 : ℝ) * (r * r)) * r ^ (-(i : ℝ)) := by ring
    _ = ((2 ^ k_ord : ℝ) * (2 * Mv) ^ 2) * r ^ (-(i : ℝ)) := by rw [hr2, mul_one]

/-- Helper: product of two scalar functions on an open set with rescaled derivative bounds at `q`. -/
private lemma deform_mul_rescaled_at {d : ℕ} (k_ord : ℕ) {r Mf Mg : ℝ}
    (hr_pos : 0 < r) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    {E_open : Set (Amb d × Amb d)} (hEo : IsOpen E_open) {q : Amb d × Amb d} (hqE : q ∈ E_open)
    {f g : Amb d × Amb d → ℝ}
    (hf : ContDiffOn ℝ ((k_ord : ℕ) : ℕ∞) f E_open) (hg : ContDiffOn ℝ ((k_ord : ℕ) : ℕ∞) g E_open)
    (hfb : ∀ i ≤ k_ord, ‖iteratedFDeriv ℝ i f q‖ ≤ Mf * r ^ (-(i : ℝ)))
    (hgb : ∀ i ≤ k_ord, ‖iteratedFDeriv ℝ i g q‖ ≤ Mg * r ^ (-(i : ℝ))) :
    ∀ i ≤ k_ord, ‖iteratedFDeriv ℝ i (fun p => f p * g p) q‖ ≤ ((2 ^ k_ord : ℝ) * Mf * Mg) * r ^ (-(i : ℝ)) :=
  fun i hi => by
    have hmul_n : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => by
          rw [one_mul]; simp [Real.norm_eq_abs]
    exact (Part4bGeomOps.norm_iteratedFDerivWithin_bilin_rescaled (ContinuousLinearMap.mul ℝ ℝ)
      hEo hqE hr_pos hMf hMg hf hg hfb hgb hi).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ (2 ^ k_ord : ℝ) * Mf * Mg by positivity]) (by positivity))

/-- Derivative bound for `deformK2` at an active shell point `q`. -/
private lemma deform_K2_deriv_at_shell {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs_pos : 0 < s) (k_ord : ℕ)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {R t r Mv Cp1 Cp2 : ℝ} (hr_pos : 0 < r) (hMv : 1 ≤ Mv) (hCp1 : 1 ≤ Cp1) (hCp2 : 1 ≤ Cp2)
    (hrp1 : ∀ j ≤ k_ord, ∀ u : ℝ, 0 < u → ‖iteratedFDeriv ℝ j (fun τ : ℝ => τ ^ (-s / 2 - 1)) u‖ ≤ Cp1 * u ^ (-s / 2 - 1 - (j : ℝ)))
    (hrp2 : ∀ j ≤ k_ord, ∀ u : ℝ, 0 < u → ‖iteratedFDeriv ℝ j (fun τ : ℝ => τ ^ (-s / 2 - 2)) u‖ ≤ Cp2 * u ^ (-s / 2 - 2 - (j : ℝ)))
    {q : Amb d × Amb d}
    (hq_o : q ∈ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ
        Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R))
    (hf0_lo : (1 / 4) * r ≤ ‖eaDeformExt hd hz hUz R t q.1 - eaDeformExt hd hz hUz R t q.2‖)
    (hf0_hi : ‖eaDeformExt hd hz hUz R t q.1 - eaDeformExt hd hz hUz R t q.2‖ ≤ 3 * r)
    (hV0_cd : ContDiffOn ℝ ∞ (fun p : Amb d × Amb d => eaDeformExt hd hz hUz R t p.1 - eaDeformExt hd hz hUz R t p.2)
      (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)))
    (hV1_cd : ContDiffOn ℝ ∞ (fun p : Amb d × Amb d => eaDeformD1 hd hz hUz R t p.1 - eaDeformD1 hd hz hUz R t p.2)
      (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)))
    (hV2_cd : ContDiffOn ℝ ∞ (fun p : Amb d × Amb d => eaDeformD2 hd hz hUz R t p.1 - eaDeformD2 hd hz hUz R t p.2)
      (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)))
    (hV0_bd : ∀ j ≤ k_ord, ‖iteratedFDeriv ℝ j (fun p : Amb d × Amb d => eaDeformExt hd hz hUz R t p.1 - eaDeformExt hd hz hUz R t p.2) q‖ ≤ (2 * Mv * r) * r ^ (-(j : ℝ)))
    (hV1_bd : ∀ j ≤ k_ord, ‖iteratedFDeriv ℝ j (fun p : Amb d × Amb d => eaDeformD1 hd hz hUz R t p.1 - eaDeformD1 hd hz hUz R t p.2) q‖ ≤ (2 * Mv * r) * r ^ (-(j : ℝ)))
    (hV2_bd : ∀ j ≤ k_ord, ‖iteratedFDeriv ℝ j (fun p : Amb d × Amb d => eaDeformD2 hd hz hUz R t p.1 - eaDeformD2 hd hz hUz R t p.2) q‖ ≤ (2 * Mv * r) * r ^ (-(j : ℝ))) :
    let D_u : ℝ := (2 ^ k_ord : ℝ) * (2 * Mv) ^ 2 + 1
    let U_pow1 : ℝ := Cp1 * max ((1 / 16 : ℝ) ^ (-s / 2 - 1)) ((9 : ℝ) ^ (-s / 2 - 1)) * (16 : ℝ) ^ k_ord
    let U_pow2 : ℝ := Cp2 * max ((1 / 16 : ℝ) ^ (-s / 2 - 2)) ((9 : ℝ) ^ (-s / 2 - 2)) * (16 : ℝ) ^ k_ord
    let B_rp1 : ℝ := (k_ord.factorial : ℝ) * U_pow1 * D_u ^ k_ord
    let B_rp2 : ℝ := (k_ord.factorial : ℝ) * U_pow2 * D_u ^ k_ord
    let B_inn : ℝ := (2 ^ k_ord : ℝ) * (2 * Mv) ^ 2
    let B_K2 : ℝ := (|s| * |s + 2|) * ((2 ^ k_ord : ℝ) * B_rp2 * ((2 ^ k_ord : ℝ) * B_inn ^ 2)) +
      |s| * ((2 ^ k_ord : ℝ) * B_rp1 * (2 * B_inn))
    ∀ i ≤ k_ord, ‖iteratedFDeriv ℝ i (Function.uncurry (deformK2 hd hz hUz R s t)) q‖ ≤
      (B_K2 * r ^ (-s)) * r ^ (-(i : ℝ)) := by
  intro D_u U_pow1 U_pow2 B_rp1 B_rp2 B_inn B_K2 i hi
  have hUp1_nn : 0 ≤ U_pow1 := by
    have : 0 ≤ max ((1 / 16 : ℝ) ^ (-s / 2 - 1)) ((9 : ℝ) ^ (-s / 2 - 1)) :=
      le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
    positivity
  have hUp2_nn : 0 ≤ U_pow2 := by
    have : 0 ≤ max ((1 / 16 : ℝ) ^ (-s / 2 - 2)) ((9 : ℝ) ^ (-s / 2 - 2)) :=
      le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
    positivity
  let f0 : Amb d × Amb d → Amb d := fun p => eaDeformExt hd hz hUz R t p.1 - eaDeformExt hd hz hUz R t p.2
  let f1 : Amb d × Amb d → Amb d := fun p => eaDeformD1 hd hz hUz R t p.1 - eaDeformD1 hd hz hUz R t p.2
  let f2 : Amb d × Amb d → Amb d := fun p => eaDeformD2 hd hz hUz R t p.1 - eaDeformD2 hd hz hUz R t p.2
  let U_act' : Set (Amb d × Amb d) :=
    (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ
      Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)) ∩
    (fun p : Amb d × Amb d => ‖f0 p‖) ⁻¹' Set.Ioi (0 : ℝ)
  have hUact_open' : IsOpen U_act' :=
    hV0_cd.continuousOn.norm.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball) isOpen_Ioi
  have hq_act : q ∈ U_act' := ⟨hq_o, by change 0 < ‖f0 q‖; linarith⟩
  have hsub : U_act' ⊆ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ
      Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) := fun _ hp => hp.1
  have hrp2_b := deform_rpow_inner_rescaled_bounds k_ord hr_pos hMv hCp2 hrp2 hUact_open' hq_act (hV0_cd.mono hsub) hV0_bd hf0_lo hf0_hi
  have hrp1_b := deform_rpow_inner_rescaled_bounds k_ord hr_pos hMv hCp1 hrp1 hUact_open' hq_act (hV0_cd.mono hsub) hV0_bd hf0_lo hf0_hi
  have hi01 := deform_scaled_inner_deriv_bounds k_ord hr_pos hMv hUact_open' hq_act (hV0_cd.mono hsub) (hV1_cd.mono hsub) hV0_bd hV1_bd
  have hi11 := deform_scaled_inner_deriv_bounds k_ord hr_pos hMv hUact_open' hq_act (hV1_cd.mono hsub) (hV1_cd.mono hsub) hV1_bd hV1_bd
  have hi02 := deform_scaled_inner_deriv_bounds k_ord hr_pos hMv hUact_open' hq_act (hV0_cd.mono hsub) (hV2_cd.mono hsub) hV0_bd hV2_bd
  have hne : ∀ p ∈ U_act', r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ ≠ 0 := fun p hp => by
    rw [real_inner_self_eq_norm_sq]; exact (mul_pos (Real.rpow_pos_of_pos hr_pos _) (sq_pos_of_pos (Set.mem_Ioi.mp hp.2))).ne'
  have hu_cd : ContDiffOn ℝ ∞ (fun p => r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) U_act' :=
    contDiffOn_const.mul ((hV0_cd.mono hsub).inner ℝ (hV0_cd.mono hsub))
  have h01_cd : ContDiffOn ℝ ∞ (fun p => r ^ (-2 : ℝ) * ⟪f0 p, f1 p⟫_ℝ) U_act' :=
    contDiffOn_const.mul ((hV0_cd.mono hsub).inner ℝ (hV1_cd.mono hsub))
  have h11_cd : ContDiffOn ℝ ∞ (fun p => r ^ (-2 : ℝ) * ⟪f1 p, f1 p⟫_ℝ) U_act' :=
    contDiffOn_const.mul ((hV1_cd.mono hsub).inner ℝ (hV1_cd.mono hsub))
  have h02_cd : ContDiffOn ℝ ∞ (fun p => r ^ (-2 : ℝ) * ⟪f0 p, f2 p⟫_ℝ) U_act' :=
    contDiffOn_const.mul ((hV0_cd.mono hsub).inner ℝ (hV2_cd.mono hsub))
  have hsq_bd : ∀ j ≤ k_ord, ‖iteratedFDeriv ℝ j (fun p => (r ^ (-2 : ℝ) * ⟪f0 p, f1 p⟫_ℝ) * (r ^ (-2 : ℝ) * ⟪f0 p, f1 p⟫_ℝ)) q‖ ≤
      ((2 ^ k_ord : ℝ) * B_inn ^ 2) * r ^ (-(j : ℝ)) := fun j hj =>
    (deform_mul_rescaled_at k_ord hr_pos (by positivity) (by positivity) hUact_open' hq_act
      (h01_cd.of_le (by simp)) (h01_cd.of_le (by simp)) hi01 hi01 j hj).trans_eq (by ring)
  have hsum_bd : ∀ j ≤ k_ord, ‖iteratedFDeriv ℝ j (fun p => r ^ (-2 : ℝ) * ⟪f1 p, f1 p⟫_ℝ + r ^ (-2 : ℝ) * ⟪f0 p, f2 p⟫_ℝ) q‖ ≤
      (2 * B_inn) * r ^ (-(j : ℝ)) := fun j hj => by
    have h1 := iteratedFDeriv_add_apply (i := j) (f := fun p => r ^ (-2 : ℝ) * ⟪f1 p, f1 p⟫_ℝ)
      (g := fun p => r ^ (-2 : ℝ) * ⟪f0 p, f2 p⟫_ℝ)
      ((h11_cd.contDiffAt (hUact_open'.mem_nhds hq_act)).of_le (by simp))
      ((h02_cd.contDiffAt (hUact_open'.mem_nhds hq_act)).of_le (by simp))
    change ‖iteratedFDeriv ℝ j ((fun p => r ^ (-2 : ℝ) * ⟪f1 p, f1 p⟫_ℝ) + (fun p => r ^ (-2 : ℝ) * ⟪f0 p, f2 p⟫_ℝ)) q‖ ≤ _
    rw [h1]
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ B_inn * r ^ (-(j : ℝ)) + B_inn * r ^ (-(j : ℝ)) := add_le_add (hi11 j hj) (hi02 j hj)
      _ = (2 * B_inn) * r ^ (-(j : ℝ)) := by ring
  have hterm1_cd : ContDiffOn ℝ ∞ (fun p => (r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) ^ (-s / 2 - 2) *
      ((r ^ (-2 : ℝ) * ⟪f0 p, f1 p⟫_ℝ) * (r ^ (-2 : ℝ) * ⟪f0 p, f1 p⟫_ℝ))) U_act' :=
    (hu_cd.rpow_const_of_ne (p := -s / 2 - 2) hne).mul (h01_cd.mul h01_cd)
  have hterm2_cd : ContDiffOn ℝ ∞ (fun p => (r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) ^ (-s / 2 - 1) *
      (r ^ (-2 : ℝ) * ⟪f1 p, f1 p⟫_ℝ + r ^ (-2 : ℝ) * ⟪f0 p, f2 p⟫_ℝ)) U_act' :=
    (hu_cd.rpow_const_of_ne (p := -s / 2 - 1) hne).mul (h11_cd.add h02_cd)
  have ht1_b := deform_mul_rescaled_at k_ord hr_pos (by positivity) (by positivity) hUact_open' hq_act
    ((hu_cd.rpow_const_of_ne (p := -s / 2 - 2) hne).of_le (by simp)) ((h01_cd.mul h01_cd).of_le (by simp)) hrp2_b hsq_bd i hi
  have ht2_b := deform_mul_rescaled_at k_ord hr_pos (by positivity) (by positivity) hUact_open' hq_act
    ((hu_cd.rpow_const_of_ne (p := -s / 2 - 1) hne).of_le (by simp)) ((h11_cd.add h02_cd).of_le (by simp)) hrp1_b hsum_bd i hi
  have hev_K2 : Function.uncurry (deformK2 hd hz hUz R s t) =ᶠ[𝓝 q]
      fun p => (r ^ (-s) * (s * (s + 2))) • ((r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) ^ (-s / 2 - 2) *
          ((r ^ (-2 : ℝ) * ⟪f0 p, f1 p⟫_ℝ) * (r ^ (-2 : ℝ) * ⟪f0 p, f1 p⟫_ℝ))) -
        (r ^ (-s) * s) • ((r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) ^ (-s / 2 - 1) *
          (r ^ (-2 : ℝ) * ⟪f1 p, f1 p⟫_ℝ + r ^ (-2 : ℝ) * ⟪f0 p, f2 p⟫_ℝ)) := by
    filter_upwards [hUact_open'.mem_nhds hq_act] with p hp
    dsimp only [Function.uncurry, deformK2, smul_eq_mul]
    have h1 : (r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) ^ (-s / 2 - 2) = r ^ (s + 4) * (‖f0 p‖ ^ 2) ^ (-s / 2 - 2) := by
      rw [real_inner_self_eq_norm_sq, Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_mul hr_pos.le]
      congr 1; congr 1; ring
    have h2 : (r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) ^ (-s / 2 - 1) = r ^ (s + 2) * (‖f0 p‖ ^ 2) ^ (-s / 2 - 1) := by
      rw [real_inner_self_eq_norm_sq, Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_mul hr_pos.le]
      congr 1; congr 1; ring
    have hc1 : r ^ (-s) * r ^ (s + 4) * r ^ (-2 : ℝ) * r ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; norm_num
    have hc2 : r ^ (-s) * r ^ (s + 2) * r ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; norm_num
    rw [h1, h2]
    calc s * (s + 2) * (‖f0 p‖ ^ 2) ^ (-s / 2 - 2) * ⟪f0 p, f1 p⟫_ℝ ^ 2 -
          s * (‖f0 p‖ ^ 2) ^ (-s / 2 - 1) * (⟪f1 p, f1 p⟫_ℝ + ⟪f0 p, f2 p⟫_ℝ)
        = s * (s + 2) * (‖f0 p‖ ^ 2) ^ (-s / 2 - 2) * ⟪f0 p, f1 p⟫_ℝ ^ 2 * 1 -
          s * (‖f0 p‖ ^ 2) ^ (-s / 2 - 1) * (⟪f1 p, f1 p⟫_ℝ + ⟪f0 p, f2 p⟫_ℝ) * 1 := by ring
      _ = s * (s + 2) * (‖f0 p‖ ^ 2) ^ (-s / 2 - 2) * ⟪f0 p, f1 p⟫_ℝ ^ 2 *
            (r ^ (-s) * r ^ (s + 4) * r ^ (-2 : ℝ) * r ^ (-2 : ℝ)) -
          s * (‖f0 p‖ ^ 2) ^ (-s / 2 - 1) * (⟪f1 p, f1 p⟫_ℝ + ⟪f0 p, f2 p⟫_ℝ) *
            (r ^ (-s) * r ^ (s + 2) * r ^ (-2 : ℝ)) := by rw [hc1, hc2]
      _ = _ := by ring
  rw [(hev_K2.iteratedFDeriv ℝ i).eq_of_nhds]
  have hd1 : ContDiffAt ℝ i (fun p => (r ^ (-s) * (s * (s + 2))) • ((r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) ^ (-s / 2 - 2) *
      ((r ^ (-2 : ℝ) * ⟪f0 p, f1 p⟫_ℝ) * (r ^ (-2 : ℝ) * ⟪f0 p, f1 p⟫_ℝ)))) q :=
    ((hterm1_cd.contDiffAt (hUact_open'.mem_nhds hq_act)).const_smul _).of_le (by simp)
  have hd2 : ContDiffAt ℝ i (fun p => (r ^ (-s) * s) • ((r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) ^ (-s / 2 - 1) *
      (r ^ (-2 : ℝ) * ⟪f1 p, f1 p⟫_ℝ + r ^ (-2 : ℝ) * ⟪f0 p, f2 p⟫_ℝ))) q :=
    ((hterm2_cd.contDiffAt (hUact_open'.mem_nhds hq_act)).const_smul _).of_le (by simp)
  change ‖iteratedFDeriv ℝ i ((fun p => (r ^ (-s) * (s * (s + 2))) • ((r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) ^ (-s / 2 - 2) *
      ((r ^ (-2 : ℝ) * ⟪f0 p, f1 p⟫_ℝ) * (r ^ (-2 : ℝ) * ⟪f0 p, f1 p⟫_ℝ)))) -
    (fun p => (r ^ (-s) * s) • ((r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) ^ (-s / 2 - 1) *
      (r ^ (-2 : ℝ) * ⟪f1 p, f1 p⟫_ℝ + r ^ (-2 : ℝ) * ⟪f0 p, f2 p⟫_ℝ)))) q‖ ≤ _
  rw [iteratedFDeriv_sub_apply hd1 hd2,
    iteratedFDeriv_const_smul_apply' ((hterm1_cd.contDiffAt (hUact_open'.mem_nhds hq_act)).of_le (by simp)),
    iteratedFDeriv_const_smul_apply' ((hterm2_cd.contDiffAt (hUact_open'.mem_nhds hq_act)).of_le (by simp))]
  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ = (r ^ (-s) * (s * (s + 2))) * ‖_‖ + (r ^ (-s) * s) * ‖_‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity), abs_of_pos (by positivity)]
    _ ≤ (r ^ (-s) * (s * (s + 2))) * (((2 ^ k_ord : ℝ) * B_rp2 * ((2 ^ k_ord : ℝ) * B_inn ^ 2)) * r ^ (-(i : ℝ))) +
        (r ^ (-s) * s) * (((2 ^ k_ord : ℝ) * B_rp1 * (2 * B_inn)) * r ^ (-(i : ℝ))) :=
        (add_le_add (mul_le_mul_of_nonneg_left ht1_b (by positivity)) (mul_le_mul_of_nonneg_left ht2_b (by positivity)))
    _ = (B_K2 * r ^ (-s)) * r ^ (-(i : ℝ)) := by
        dsimp only [B_K2]; rw [abs_of_pos hs_pos, abs_of_pos (by linarith : (0 : ℝ) < s + 2)]; ring

/-- Derivative bound for `deformK1` at an active shell point `q`. -/
private lemma deform_K1_deriv_at_shell {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs_pos : 0 < s) (k_ord : ℕ)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {R r Mv Cp1 : ℝ} (hR : 0 < R) (hr_pos : 0 < r) (hMv : 1 ≤ Mv) (hCp1 : 1 ≤ Cp1)
    (hrp1 : ∀ j ≤ k_ord, ∀ u : ℝ, 0 < u → ‖iteratedFDeriv ℝ j (fun τ : ℝ => τ ^ (-s / 2 - 1)) u‖ ≤ Cp1 * u ^ (-s / 2 - 1 - (j : ℝ)))
    {q : Amb d × Amb d}
    (hq_o : q ∈ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ
        Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R))
    (hq_lo : r / 2 ≤ ‖q.1 - q.2‖) (hq_hi : ‖q.1 - q.2‖ ≤ 2 * r)
    (hV00_cd : ContDiffOn ℝ ∞ (fun p : Amb d × Amb d => eaDeformExt hd hz hUz R 0 p.1 - eaDeformExt hd hz hUz R 0 p.2)
      (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)))
    (hV10_cd : ContDiffOn ℝ ∞ (fun p : Amb d × Amb d => eaDeformD1 hd hz hUz R 0 p.1 - eaDeformD1 hd hz hUz R 0 p.2)
      (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)))
    (hV00_bd : ∀ j ≤ k_ord, ‖iteratedFDeriv ℝ j (fun p : Amb d × Amb d => eaDeformExt hd hz hUz R 0 p.1 - eaDeformExt hd hz hUz R 0 p.2) q‖ ≤ (2 * Mv * r) * r ^ (-(j : ℝ)))
    (hV10_bd : ∀ j ≤ k_ord, ‖iteratedFDeriv ℝ j (fun p : Amb d × Amb d => eaDeformD1 hd hz hUz R 0 p.1 - eaDeformD1 hd hz hUz R 0 p.2) q‖ ≤ (2 * Mv * r) * r ^ (-(j : ℝ))) :
    let D_u : ℝ := (2 ^ k_ord : ℝ) * (2 * Mv) ^ 2 + 1
    let U_pow1 : ℝ := Cp1 * max ((1 / 16 : ℝ) ^ (-s / 2 - 1)) ((9 : ℝ) ^ (-s / 2 - 1)) * (16 : ℝ) ^ k_ord
    let B_rp1 : ℝ := (k_ord.factorial : ℝ) * U_pow1 * D_u ^ k_ord
    let B_inn : ℝ := (2 ^ k_ord : ℝ) * (2 * Mv) ^ 2
    let B_K1 : ℝ := |s| * ((2 ^ k_ord : ℝ) * B_rp1 * B_inn)
    ∀ i ≤ k_ord, ‖iteratedFDeriv ℝ i (Function.uncurry (deformK1 hd z U R s)) q‖ ≤
      (B_K1 * r ^ (-s)) * r ^ (-(i : ℝ)) := by
  intro D_u U_pow1 B_rp1 B_inn B_K1 i hi
  have hUp1_nn : 0 ≤ U_pow1 := by
    have : 0 ≤ max ((1 / 16 : ℝ) ^ (-s / 2 - 1)) ((9 : ℝ) ^ (-s / 2 - 1)) :=
      le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
    positivity
  let J := Part4aEqualAreaAndDiv.frameIso d z hz U hUz
  let f0 : Amb d × Amb d → Amb d := fun p => eaDeformExt hd hz hUz R 0 p.1 - eaDeformExt hd hz hUz R 0 p.2
  let f1 : Amb d × Amb d → Amb d := fun p => eaDeformD1 hd hz hUz R 0 p.1 - eaDeformD1 hd hz hUz R 0 p.2
  let U_sh : Set (Amb d × Amb d) :=
    (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ
      Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)) ∩
    {p : Amb d × Amb d | r / 4 < ‖p.1 - p.2‖}
  have hU_open : IsOpen U_sh :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).inter
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.sub continuous_snd)))
  have hq_sh : q ∈ U_sh := ⟨hq_o, by change r / 4 < ‖q.1 - q.2‖; linarith⟩
  have hsub : U_sh ⊆ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ
      Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) := fun _ hp => hp.1
  have hf0_eq : ∀ p : Amb d × Amb d, f0 p = p.1 - p.2 := fun p => by
    dsimp only [f0, eaDeformExt, modelDeformExt]
    simp only [sub_self, add_zero, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hrp1_b := deform_rpow_inner_rescaled_bounds k_ord hr_pos hMv hCp1 hrp1 hU_open hq_sh (hV00_cd.mono hsub)
    hV00_bd (by change (1 / 4) * r ≤ ‖f0 q‖; rw [hf0_eq]; linarith) (by change ‖f0 q‖ ≤ 3 * r; rw [hf0_eq]; linarith)
  have hi10 := deform_scaled_inner_deriv_bounds k_ord hr_pos hMv hU_open hq_sh (hV10_cd.mono hsub) (hV00_cd.mono hsub) hV10_bd hV00_bd
  have hne : ∀ p ∈ U_sh, r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ ≠ 0 := fun p hp => by
    have hp2 : r / 4 < ‖p.1 - p.2‖ := hp.2
    rw [real_inner_self_eq_norm_sq, hf0_eq]
    exact (mul_pos (Real.rpow_pos_of_pos hr_pos _) (sq_pos_of_pos (by linarith only [hp2, hr_pos]))).ne'
  have hu_cd : ContDiffOn ℝ ∞ (fun p => r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) U_sh :=
    contDiffOn_const.mul ((hV00_cd.mono hsub).inner ℝ (hV00_cd.mono hsub))
  have h10_cd : ContDiffOn ℝ ∞ (fun p => r ^ (-2 : ℝ) * ⟪f1 p, f0 p⟫_ℝ) U_sh :=
    contDiffOn_const.mul ((hV10_cd.mono hsub).inner ℝ (hV00_cd.mono hsub))
  have hterm_cd : ContDiffOn ℝ ∞ (fun p => (r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) ^ (-s / 2 - 1) *
      (r ^ (-2 : ℝ) * ⟪f1 p, f0 p⟫_ℝ)) U_sh :=
    (hu_cd.rpow_const_of_ne (p := -s / 2 - 1) hne).mul h10_cd
  have ht_b := deform_mul_rescaled_at k_ord hr_pos (by positivity) (by positivity) hU_open hq_sh
    ((hu_cd.rpow_const_of_ne (p := -s / 2 - 1) hne).of_le (by simp)) (h10_cd.of_le (by simp)) hrp1_b hi10 i hi
  have hev_K1 : Function.uncurry (deformK1 hd z U R s) =ᶠ[𝓝 q]
      fun p => (-s * r ^ (-s)) • ((r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) ^ (-s / 2 - 1) *
        (r ^ (-2 : ℝ) * ⟪f1 p, f0 p⟫_ℝ)) := by
    filter_upwards [hU_open.mem_nhds hq_sh] with p hp
    dsimp only [Function.uncurry, deformK1, smul_eq_mul]
    have h1 : (r ^ (-2 : ℝ) * ⟪f0 p, f0 p⟫_ℝ) ^ (-s / 2 - 1) = r ^ (s + 2) * ‖p.1 - p.2‖ ^ (-s - 2) := by
      rw [real_inner_self_eq_norm_sq, hf0_eq, Real.mul_rpow (by positivity) (sq_nonneg _),
        ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast ‖p.1 - p.2‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1 <;> (congr 1; push_cast; ring)
    have hf1_eq : f1 p = Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) p.1 -
        Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) p.2 := by
      dsimp only [f1]
      rw [eaDeformD1_zero_eq_eaDeformVec hd hz hUz hR (by simpa [Metric.mem_ball, dist_eq_norm] using hp.1.1),
        eaDeformD1_zero_eq_eaDeformVec hd hz hUz hR (by simpa [Metric.mem_ball, dist_eq_norm] using hp.1.2)]
    have hc : r ^ (-s) * r ^ (s + 2) * r ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; norm_num
    rw [h1, hf1_eq, hf0_eq]
    calc -s * ‖p.1 - p.2‖ ^ (-s - 2) * ⟪_, p.1 - p.2⟫_ℝ
        = -s * ‖p.1 - p.2‖ ^ (-s - 2) * ⟪_, p.1 - p.2⟫_ℝ * 1 := by ring
      _ = -s * ‖p.1 - p.2‖ ^ (-s - 2) * ⟪_, p.1 - p.2⟫_ℝ * (r ^ (-s) * r ^ (s + 2) * r ^ (-2 : ℝ)) := by rw [hc]
      _ = _ := by ring
  rw [(hev_K1.iteratedFDeriv ℝ i).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' ((hterm_cd.contDiffAt (hU_open.mem_nhds hq_sh)).of_le (by simp)),
    norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hs_pos, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
  calc s * r ^ (-s) * ‖_‖
      ≤ s * r ^ (-s) * (((2 ^ k_ord : ℝ) * B_rp1 * B_inn) * r ^ (-(i : ℝ))) :=
        mul_le_mul_of_nonneg_left ht_b (by positivity)
    _ = (B_K1 * r ^ (-s)) * r ^ (-(i : ℝ)) := by dsimp only [B_K1]; rw [abs_of_pos hs_pos]; ring

/-- Shell cutoff product smoothness and rescaled derivative bounds. -/
private lemma deform_cutoff_shell_deriv_bounds {d : ℕ} (k_ord : ℕ)
    {C_rad C_shb : ℝ} (hC_rad : 1 ≤ C_rad) (hC_shb : 1 ≤ C_shb)
    (hrad : ∀ (a : Amb d) (r : ℝ), 0 < r → ∀ j ≤ k_ord, ∀ x : Amb d,
      ‖iteratedFDeriv ℝ j (fun y => stressChi (‖y - a‖ / r)) x‖ ≤ C_rad * r ^ (-(j : ℝ)))
    (hshb : ∀ (a : Amb d) (r : ℝ), 0 < r → ∀ j ≤ k_ord, ∀ x : Amb d,
      ‖iteratedFDeriv ℝ j (fun y => shellBump (‖y - a‖ / r)) x‖ ≤ C_shb * r ^ (-(j : ℝ)))
    {c : Amb d} {W r : ℝ} (hW_pos : 0 < W) (hr_pos : 0 < r) (hrW : r ≤ 32 * W) :
    let χ_cut : Amb d × Amb d → ℝ := fun q =>
      stressChi (‖q.1 - c‖ / (2 * W)) * stressChi (‖q.2 - c‖ / (2 * W)) * shellBump (‖q.1 - q.2‖ / r)
    let B_cut : ℝ := (2 ^ k_ord : ℝ) * ((2 ^ k_ord : ℝ) * (C_rad * (16 : ℝ) ^ k_ord) *
      (C_rad * (16 : ℝ) ^ k_ord)) * (C_shb * (2 : ℝ) ^ k_ord)
    ContDiff ℝ ∞ χ_cut ∧
    (∀ q : Amb d × Amb d,
      (4 * W ≤ ‖q.1 - c‖ ∨ 4 * W ≤ ‖q.2 - c‖ ∨ ‖q.1 - q.2‖ ≤ r / 2 ∨ 2 * r ≤ ‖q.1 - q.2‖) →
      χ_cut q = 0) ∧
    (∀ l ≤ k_ord, ∀ q : Amb d × Amb d, ‖iteratedFDeriv ℝ l χ_cut q‖ ≤ B_cut * r ^ (-(l : ℝ))) := by
  intro χ_cut B_cut
  have hsh_cd : ContDiff ℝ ∞ (fun q : Amb d × Amb d => shellBump (‖q.1 - q.2‖ / r)) := by
    have heq : (fun q : Amb d × Amb d => shellBump (‖q.1 - q.2‖ / r)) =
        (fun y : Amb d => shellBump (‖y - (0 : Amb d)‖ / r)) ∘ fun q : Amb d × Amb d => q.1 - q.2 :=
      funext fun q => by simp
    rw [heq]
    exact (shell_bump_contDiff (0 : Amb d) r).comp (contDiff_fst.sub contDiff_snd)
  have hcd : ContDiff ℝ ∞ χ_cut :=
    (((radial_cutoff_contDiff c (2 * W)).comp contDiff_fst).mul
      ((radial_cutoff_contDiff c (2 * W)).comp contDiff_snd)).mul hsh_cd
  refine ⟨hcd, fun q hq => by
      dsimp only [χ_cut]
      rcases hq with h1 | h2 | h3 | h4
      · rw [stressChi_zero_of_two_le (r := ‖q.1 - c‖ / (2 * W)) (by rw [le_div_iff₀ (by positivity)]; linarith), zero_mul, zero_mul]
      · rw [stressChi_zero_of_two_le (r := ‖q.2 - c‖ / (2 * W)) (by rw [le_div_iff₀ (by positivity)]; linarith), mul_zero, zero_mul]
      · rw [shellBump_zero_of_abs_le_half (by rw [abs_of_nonneg (by positivity), div_le_iff₀ hr_pos]; linarith), mul_zero]
      · rw [shellBump_zero_of_two_le_abs (by rw [abs_of_nonneg (by positivity), le_div_iff₀ hr_pos]; linarith), mul_zero],
    fun l hl q => ?_⟩
  have hpowW : ∀ i ≤ k_ord, (2 * W) ^ (-(i : ℝ)) ≤ (16 : ℝ) ^ k_ord * r ^ (-(i : ℝ)) := fun i hi => by
    have hle := Real.rpow_le_rpow_of_nonpos hr_pos (show r ≤ 16 * (2 * W) by linarith) (neg_nonpos.mpr (Nat.cast_nonneg i))
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hle
    have hinv : (2 * W) ^ (-(i : ℝ)) ≤ (16 : ℝ) ^ i * r ^ (-(i : ℝ)) := by
      calc (2 * W) ^ (-(i : ℝ)) = (16 : ℝ) ^ i * ((16 : ℝ) ^ (-(i : ℝ)) * (2 * W) ^ (-(i : ℝ))) := by
            rw [← Real.rpow_natCast (16 : ℝ) i, ← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (16 : ℝ) ^ i * r ^ (-(i : ℝ)) := mul_le_mul_of_nonneg_left hle (by positivity)
    exact hinv.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity))
  have hfst_bd : ∀ i ≤ k_ord, ∀ p : Amb d × Amb d,
      ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => stressChi (‖p.1 - c‖ / (2 * W))) p‖ ≤
        (C_rad * (16 : ℝ) ^ k_ord) * r ^ (-(i : ℝ)) := fun i hi p => by
    have hfn : ‖ContinuousLinearMap.fst ℝ (Amb d) (Amb d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
    have h1 := Part4bGeomOps.norm_iteratedFDeriv_comp_clm_le_of_open isOpen_univ
      (radial_cutoff_contDiff c (2 * W)).contDiffOn (ContinuousLinearMap.fst ℝ (Amb d) (Amb d))
      hfn (x := p) (Set.mem_univ p.1) (k := i) (by simp)
    rw [one_pow, mul_one] at h1
    exact (h1.trans (hrad c (2 * W) (by positivity) i hi p.1)).trans
      ((mul_le_mul_of_nonneg_left (hpowW i hi) (by linarith)).trans_eq (by ring))
  have hsnd_bd : ∀ i ≤ k_ord, ∀ p : Amb d × Amb d,
      ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => stressChi (‖p.2 - c‖ / (2 * W))) p‖ ≤
        (C_rad * (16 : ℝ) ^ k_ord) * r ^ (-(i : ℝ)) := fun i hi p => by
    have hsn : ‖ContinuousLinearMap.snd ℝ (Amb d) (Amb d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
    have h1 := Part4bGeomOps.norm_iteratedFDeriv_comp_clm_le_of_open isOpen_univ
      (radial_cutoff_contDiff c (2 * W)).contDiffOn (ContinuousLinearMap.snd ℝ (Amb d) (Amb d))
      hsn (x := p) (Set.mem_univ p.2) (k := i) (by simp)
    rw [one_pow, mul_one] at h1
    exact (h1.trans (hrad c (2 * W) (by positivity) i hi p.2)).trans
      ((mul_le_mul_of_nonneg_left (hpowW i hi) (by linarith)).trans_eq (by ring))
  have hshb_bd : ∀ i ≤ k_ord, ∀ p : Amb d × Amb d,
      ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => shellBump (‖p.1 - p.2‖ / r)) p‖ ≤
        (C_shb * (2 : ℝ) ^ k_ord) * r ^ (-(i : ℝ)) := fun i hi p => by
    let L_sub : Amb d × Amb d →L[ℝ] Amb d :=
      ContinuousLinearMap.fst ℝ (Amb d) (Amb d) - ContinuousLinearMap.snd ℝ (Amb d) (Amb d)
    have hL_n : ‖L_sub‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
      change ‖v.1 - v.2‖ ≤ 2 * ‖v‖
      calc ‖v.1 - v.2‖ ≤ ‖v.1‖ + ‖v.2‖ := norm_sub_le _ _
        _ ≤ ‖v‖ + ‖v‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * ‖v‖ := by ring
    have h1 := Part4bGeomOps.norm_iteratedFDeriv_comp_clm_le_of_open isOpen_univ
      (shell_bump_contDiff (0 : Amb d) r).contDiffOn L_sub hL_n (x := p) (Set.mem_univ (p.1 - p.2)) (k := i) (by simp)
    have hsh0_eq : (fun y : Amb d => shellBump (‖y - (0 : Amb d)‖ / r)) ∘ L_sub =
        fun q : Amb d × Amb d => shellBump (‖q.1 - q.2‖ / r) := funext fun q => by
      change shellBump (‖(q.1 - q.2) - 0‖ / r) = _; simp
    rw [hsh0_eq] at h1
    have h2 := hshb (0 : Amb d) r hr_pos i hi (p.1 - p.2)
    have h2' : ‖iteratedFDeriv ℝ i (fun y : Amb d => shellBump (‖y - (0 : Amb d)‖ / r)) (L_sub p)‖ ≤ C_shb * r ^ (-(i : ℝ)) := by
      change ‖iteratedFDeriv ℝ i (fun y : Amb d => shellBump (‖y - (0 : Amb d)‖ / r)) (p.1 - p.2)‖ ≤ _; exact h2
    calc ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => shellBump (‖p.1 - p.2‖ / r)) p‖
        ≤ (C_shb * r ^ (-(i : ℝ))) * (2 : ℝ) ^ i := h1.trans (mul_le_mul_of_nonneg_right h2' (by positivity))
      _ ≤ (C_shb * r ^ (-(i : ℝ))) * (2 : ℝ) ^ k_ord := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
      _ = (C_shb * (2 : ℝ) ^ k_ord) * r ^ (-(i : ℝ)) := by ring
  have hprod1 : ∀ i ≤ k_ord, ∀ p : Amb d × Amb d,
      ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => stressChi (‖p.1 - c‖ / (2 * W)) * stressChi (‖p.2 - c‖ / (2 * W))) p‖ ≤
        ((2 ^ k_ord : ℝ) * (C_rad * (16 : ℝ) ^ k_ord) * (C_rad * (16 : ℝ) ^ k_ord)) * r ^ (-(i : ℝ)) := fun i hi p =>
    norm_iteratedFDeriv_mul_rescaled hr_pos (by positivity) (by positivity)
      (((radial_cutoff_contDiff c (2 * W)).comp contDiff_fst).of_le (by simp))
      (((radial_cutoff_contDiff c (2 * W)).comp contDiff_snd).of_le (by simp))
      hfst_bd hsnd_bd hi p
  exact norm_iteratedFDeriv_mul_rescaled hr_pos (by positivity) (by positivity)
    ((((radial_cutoff_contDiff c (2 * W)).comp contDiff_fst).mul
      ((radial_cutoff_contDiff c (2 * W)).comp contDiff_snd)).of_le (by simp))
    (hsh_cd.of_le (by simp))
    hprod1 hshb_bd hl q

/-- Uniform shell derivative bounds for `deformK2` and `deformK1` multiplied by `χ_B(a) * χ_B(b) * shellBump(‖a-b‖/r)`. -/
lemma deform_kernels_shell_bounds {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs_pos : 0 < s) (k_ord : ℕ) :
    ∃ C_ker : ℝ, 1 ≤ C_ker ∧
      ∀ {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {R W t r : ℝ} (_ : 0 < R) (_ : 1 ≤ W) (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R)
        (_ : |t| ≤ deformDelta0 d hd) (_ : 1 ≤ r) (_ : r ≤ 32 * W),
        let χ_B : Amb d → ℝ := fun y => stressChi (‖y - R • z‖ / (2 * W))
        let H2 : Amb d → Amb d → ℝ := fun a b =>
          χ_B a * χ_B b * shellBump (‖a - b‖ / r) * deformK2 hd hz hUz R s t a b
        let H1 : Amb d → Amb d → ℝ := fun a b =>
          χ_B a * χ_B b * shellBump (‖a - b‖ / r) * deformK1 hd z U R s a b
        ContDiff ℝ (k_ord : ℕ) (Function.uncurry H2) ∧
        ContDiff ℝ (k_ord : ℕ) (Function.uncurry H1) ∧
        (∀ a b : Amb d, ‖a - R • z‖ ≤ 4 * W → ‖b - R • z‖ ≤ 4 * W → a ≠ b →
          |deformK2 hd hz hUz R s t a b| ≤ C_ker * ‖a - b‖ ^ (-s) ∧
          |deformK1 hd z U R s a b| ≤ C_ker * ‖a - b‖ ^ (-s)) ∧
        (∀ l ≤ k_ord, ∀ q : Amb d × Amb d,
          ‖iteratedFDeriv ℝ l (Function.uncurry H2) q‖ ≤ C_ker * r ^ (-s - (l : ℝ)) ∧
          ‖iteratedFDeriv ℝ l (Function.uncurry H1) q‖ ≤ C_ker * r ^ (-s - (l : ℝ))) := by
  let S_o : Set (ℝ × Amb d) :=
    Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)
  let K_c : Set (ℝ × Amb d) :=
    Metric.closedBall (0 : ℝ) (1 / 4) ×ˢ Metric.closedBall (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 8)
  have hS_o : IsOpen S_o := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hK_sub : K_c ⊆ S_o := by
    rintro ⟨t, p⟩ ⟨ht, hp⟩
    exact ⟨by simp only [Metric.mem_closedBall, Metric.mem_ball, Real.dist_eq, sub_zero] at ht ⊢; linarith,
      by simp only [Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm] at hp ⊢; linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]⟩
  have hex_bdd : ∀ (F_m : ℝ → Amb d → Amb d),
      ContDiffOn ℝ ∞ (fun q : ℝ × Amb d => F_m q.1 q.2) S_o →
      ∃ M : ℝ, 1 ≤ M ∧ ∀ l ≤ max k_ord 1, ∀ q ∈ K_c,
        ‖iteratedFDeriv ℝ l (fun w : ℝ × Amb d => F_m w.1 w.2) q‖ ≤ M := fun F_m hFm => by
    have h1 : ∀ l : ℕ, ∃ Ml : ℝ, 0 ≤ Ml ∧ ∀ q ∈ K_c,
        ‖iteratedFDeriv ℝ l (fun w : ℝ × Amb d => F_m w.1 w.2) q‖ ≤ Ml := fun l => by
      have hcont : ContinuousOn (fun q : ℝ × Amb d =>
          ‖iteratedFDeriv ℝ l (fun w : ℝ × Amb d => F_m w.1 w.2) q‖) K_c :=
        ((hFm.continuousOn_iteratedFDerivWithin (m := l) (by simp) hS_o.uniqueDiffOn).mono hK_sub).norm.congr
          fun q hq => by dsimp only; rw [iteratedFDerivWithin_of_isOpen l hS_o (hK_sub hq)]
      obtain ⟨q0, _, hq0⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_isMaxOn
        ⟨(0, Part4aEqualAreaAndDiv.z0 d), Metric.mem_closedBall_self (by norm_num),
          Metric.mem_closedBall_self (by linarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd])⟩ hcont
      exact ⟨_, norm_nonneg _, fun q hq => hq0 hq⟩
    choose Ml hMl_nn hMl using h1
    refine ⟨1 + ∑ l ∈ Finset.range (max k_ord 1 + 1), Ml l,
      by linarith [Finset.sum_nonneg (fun l (_ : l ∈ Finset.range (max k_ord 1 + 1)) => hMl_nn l)],
      fun l hl q hq => (hMl l q hq).trans ?_⟩
    have := Finset.single_le_sum (fun i _ => hMl_nn i) (Finset.mem_range.mpr (by omega) : l ∈ Finset.range (max k_ord 1 + 1))
    linarith
  obtain ⟨M0, hM0, hbd0⟩ := hex_bdd (modelDeformExt d hd) (modelDeformExt_contDiffOn hd)
  obtain ⟨M1, hM1, hbd1⟩ := hex_bdd (modelDeformD1 d hd) (modelDeformD1_contDiffOn hd)
  obtain ⟨M2, hM2, hbd2⟩ := hex_bdd (modelDeformD2 d hd) (modelDeformD2_contDiffOn hd)
  set Mv : ℝ := 2 * max M0 (max M1 M2)
  have hMv : 1 ≤ Mv := by dsimp only [Mv]; linarith [le_max_left M0 (max M1 M2)]
  obtain ⟨Cp1, hCp1, hrp1⟩ := rpow_iteratedDeriv_bound (α := -s / 2 - 1) k_ord
  obtain ⟨Cp2, hCp2, hrp2⟩ := rpow_iteratedDeriv_bound (α := -s / 2 - 2) k_ord
  obtain ⟨C_rad, hC_rad, hrad⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) k_ord
  obtain ⟨C_shb, hC_shb, hshb⟩ := shell_bump_iteratedFDeriv_bound (E := Amb d) k_ord
  -- Universal constants for dimensionless rpow factors on `[1/16, 9]`
  set U_pow1 : ℝ := Cp1 * max ((1 / 16 : ℝ) ^ (-s / 2 - 1)) ((9 : ℝ) ^ (-s / 2 - 1)) * (16 : ℝ) ^ k_ord
  set U_pow2 : ℝ := Cp2 * max ((1 / 16 : ℝ) ^ (-s / 2 - 2)) ((9 : ℝ) ^ (-s / 2 - 2)) * (16 : ℝ) ^ k_ord
  have hUp1_nn : 0 ≤ U_pow1 := by
    have : 0 ≤ max ((1 / 16 : ℝ) ^ (-s / 2 - 1)) ((9 : ℝ) ^ (-s / 2 - 1)) :=
      le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
    positivity
  have hUp2_nn : 0 ≤ U_pow2 := by
    have : 0 ≤ max ((1 / 16 : ℝ) ^ (-s / 2 - 2)) ((9 : ℝ) ^ (-s / 2 - 2)) :=
      le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
    positivity
  set D_u : ℝ := (2 ^ k_ord : ℝ) * (2 * Mv) ^ 2 + 1
  have hDu_ge : 1 ≤ D_u := by dsimp only [D_u]; linarith [show 0 ≤ (2 ^ k_ord : ℝ) * (2 * Mv) ^ 2 by positivity]
  set B_rp1 : ℝ := (k_ord.factorial : ℝ) * U_pow1 * D_u ^ k_ord
  set B_rp2 : ℝ := (k_ord.factorial : ℝ) * U_pow2 * D_u ^ k_ord
  set B_inn : ℝ := (2 ^ k_ord : ℝ) * (2 * Mv) ^ 2
  set B_K2 : ℝ := (|s| * |s + 2|) * ((2 ^ k_ord : ℝ) * B_rp2 * ((2 ^ k_ord : ℝ) * B_inn ^ 2)) +
    |s| * ((2 ^ k_ord : ℝ) * B_rp1 * (2 * B_inn))
  set B_K1 : ℝ := |s| * ((2 ^ k_ord : ℝ) * B_rp1 * B_inn)
  set B_cut : ℝ := (2 ^ k_ord : ℝ) * ((2 ^ k_ord : ℝ) * (C_rad * (16 : ℝ) ^ k_ord) * (C_rad * (16 : ℝ) ^ k_ord)) *
    (C_shb * (2 : ℝ) ^ k_ord)
  set C_pt : ℝ := s * (s + 2) * (2 : ℝ) ^ (s + 4) * (Mv ^ 2) ^ 2 +
    s * (2 : ℝ) ^ (s + 2) * (2 * Mv ^ 2) + s * Mv + 1
  set C_ker : ℝ := max C_pt ((2 ^ k_ord : ℝ) * B_cut * (max B_K2 B_K1) + 1)
  have hC_ker_ge : 1 ≤ C_ker := le_trans (by
    dsimp only [C_pt]
    linarith [show 0 ≤ s * (s + 2) * (2 : ℝ) ^ (s + 4) * (Mv ^ 2) ^ 2 +
      s * (2 : ℝ) ^ (s + 2) * (2 * Mv ^ 2) + s * Mv by positivity]) (le_max_left _ _)
  refine ⟨C_ker, hC_ker_ge, fun {z} hz {U} hUz {R W t r} hR hW1 hWR ht hr1 hrW => ?_⟩
  intro χ_B H2 H1
  have hW_pos : 0 < W := by linarith
  have hr_pos : 0 < r := by linarith
  have hc'_le1 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
    unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
    have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Part4aEqualAreaAndDiv.delta_ea_le d hd])
    linarith
  have hr_le_R : r ≤ R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  let J := Part4aEqualAreaAndDiv.frameIso d z hz U hUz
  have hJ_z0 : J (Part4aEqualAreaAndDiv.z0 d) = z := Part4aEqualAreaAndDiv.frameIso_apply_z0 d z hz U hUz
  -- Instantiate `deform_field_diff_bounds` for `V0, V1, V2` at `t` and `V0_0, V1_0` at `0`
  have ht0 : |(0 : ℝ)| ≤ deformDelta0 d hd := by rw [abs_zero]; exact (deformDelta0_spec hd).1.le
  obtain ⟨hV0_cd, hV0_bd⟩ := deform_field_diff_bounds hd k_ord hz hUz hR hr_pos hr_le_R (Mv := Mv) hM0
    (by dsimp only [Mv]; linarith [le_max_left M0 (max M1 M2)]) (modelDeformExt_contDiffOn hd) hbd0 ht
  obtain ⟨hV1_cd, hV1_bd⟩ := deform_field_diff_bounds hd k_ord hz hUz hR hr_pos hr_le_R (Mv := Mv) hM1
    (by dsimp only [Mv]; linarith [le_max_right M0 (max M1 M2), le_max_left M1 M2]) (modelDeformD1_contDiffOn hd) hbd1 ht
  obtain ⟨hV2_cd, hV2_bd⟩ := deform_field_diff_bounds hd k_ord hz hUz hR hr_pos hr_le_R (Mv := Mv) hM2
    (by dsimp only [Mv]; linarith [le_max_right M0 (max M1 M2), le_max_right M1 M2]) (modelDeformD2_contDiffOn hd) hbd2 ht
  obtain ⟨hV00_cd, hV00_bd⟩ := deform_field_diff_bounds hd k_ord hz hUz hR hr_pos hr_le_R (Mv := Mv) hM0
    (by dsimp only [Mv]; linarith [le_max_left M0 (max M1 M2)]) (modelDeformExt_contDiffOn hd) hbd0 ht0
  obtain ⟨hV10_cd, hV10_bd⟩ := deform_field_diff_bounds hd k_ord hz hUz hR hr_pos hr_le_R (Mv := Mv) hM1
    (by dsimp only [Mv]; linarith [le_max_right M0 (max M1 M2), le_max_left M1 M2]) (modelDeformD1_contDiffOn hd) hbd1 ht0
  -- Open shell neighborhood `U_sh = B(R•z, c_ea'/4 * R)^2 ∩ {‖a - b‖ > r/4}`
  let U_sh : Set (Amb d × Amb d) :=
    (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ
      Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)) ∩
    {q : Amb d × Amb d | r / 4 < ‖q.1 - q.2‖}
  have hU_open : IsOpen U_sh :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).inter
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.sub continuous_snd)))
  -- Open set where `v0 ≠ 0`
  let U_act' : Set (Amb d × Amb d) :=
    (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ
      Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)) ∩
    (fun q : Amb d × Amb d => ‖eaDeformExt hd hz hUz R t q.1 - eaDeformExt hd hz hUz R t q.2‖) ⁻¹' Set.Ioi (0 : ℝ)
  have hUact_open' : IsOpen U_act' := by
    have hc : ContinuousOn (fun q : Amb d × Amb d =>
        ‖eaDeformExt hd hz hUz R t q.1 - eaDeformExt hd hz hUz R t q.2‖)
        (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ
          Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)) := hV0_cd.continuousOn.norm
    exact hc.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball) isOpen_Ioi
  have hK2_cd_act : ContDiffOn ℝ ∞ (Function.uncurry (deformK2 hd hz hUz R s t)) U_act' := by
    have hsub : U_act' ⊆ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ
        Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) := fun q hq => hq.1
    have h0 := hV0_cd.mono hsub
    have h1 := hV1_cd.mono hsub
    have h2 := hV2_cd.mono hsub
    have hnsq : ContDiffOn ℝ ∞ (fun q : Amb d × Amb d =>
        ‖eaDeformExt hd hz hUz R t q.1 - eaDeformExt hd hz hUz R t q.2‖ ^ 2) U_act' := by
      have heq : (fun q : Amb d × Amb d => ‖eaDeformExt hd hz hUz R t q.1 - eaDeformExt hd hz hUz R t q.2‖ ^ 2) =
          fun q => ⟪eaDeformExt hd hz hUz R t q.1 - eaDeformExt hd hz hUz R t q.2,
            eaDeformExt hd hz hUz R t q.1 - eaDeformExt hd hz hUz R t q.2⟫_ℝ :=
        funext fun q => (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact h0.inner ℝ h0
    have hne : ∀ q ∈ U_act', ‖eaDeformExt hd hz hUz R t q.1 - eaDeformExt hd hz hUz R t q.2‖ ^ 2 ≠ 0 :=
      fun q hq => (sq_pos_of_pos (Set.mem_Ioi.mp hq.2)).ne'
    have hrp_2 := hnsq.rpow_const_of_ne (p := -s / 2 - 2) hne
    have hrp_1 := hnsq.rpow_const_of_ne (p := -s / 2 - 1) hne
    exact ((contDiffOn_const.mul hrp_2).mul ((h0.inner ℝ h1).pow 2)).sub
      ((contDiffOn_const.mul hrp_1).mul ((h1.inner ℝ h1).add (h0.inner ℝ h2)))
  have hK1_cd_sh : ContDiffOn ℝ ∞ (Function.uncurry (deformK1 hd z U R s)) U_sh := by
    have hsub : U_sh ⊆ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ
        Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) := fun q hq => hq.1
    have h1 := hV10_cd.mono hsub
    have hdif : ContDiffOn ℝ ∞ (fun q : Amb d × Amb d => q.1 - q.2) U_sh := contDiffOn_fst.sub contDiffOn_snd
    have hnsq : ContDiffOn ℝ ∞ (fun q : Amb d × Amb d => ‖q.1 - q.2‖ ^ 2) U_sh := by
      have heq : (fun q : Amb d × Amb d => ‖q.1 - q.2‖ ^ 2) = fun q => ⟪q.1 - q.2, q.1 - q.2⟫_ℝ :=
        funext fun q => (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact hdif.inner ℝ hdif
    have hne : ∀ q ∈ U_sh, ‖q.1 - q.2‖ ^ 2 ≠ 0 := fun q hq => by
      have hq2 : r / 4 < ‖q.1 - q.2‖ := hq.2
      exact (sq_pos_of_pos (by linarith only [hq2, hr_pos])).ne'
    have hrp := hnsq.rpow_const_of_ne (p := (-s - 2) / 2) hne
    refine (((contDiffOn_const (c := -s)).mul hrp).mul (h1.inner ℝ hdif)).congr fun q hq => ?_
    dsimp only [Function.uncurry, deformK1]
    change _ = (-s) * (‖q.1 - q.2‖ ^ 2) ^ ((-s - 2) / 2) *
      ⟪eaDeformD1 hd hz hUz R 0 q.1 - eaDeformD1 hd hz hUz R 0 q.2, q.1 - q.2⟫_ℝ
    rw [eaDeformD1_zero_eq_eaDeformVec hd hz hUz hR (by simpa [Metric.mem_ball, dist_eq_norm] using hq.1.1),
      eaDeformD1_zero_eq_eaDeformVec hd hz hUz hR (by simpa [Metric.mem_ball, dist_eq_norm] using hq.1.2)]
    congr 1; congr 1
    rw [← Real.rpow_natCast ‖q.1 - q.2‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  -- Cutoff product `χ_cut(a, b) = χ_B(a) * χ_B(b) * shellBump(‖a - b‖ / r)`
  let χ_cut : Amb d × Amb d → ℝ := fun q => χ_B q.1 * χ_B q.2 * shellBump (‖q.1 - q.2‖ / r)
  obtain ⟨hχ_cut_cd', hχ_cut_zero', hχ_cut_bd'⟩ :=
    deform_cutoff_shell_deriv_bounds k_ord hC_rad hC_shb hrad hshb (c := R • z) hW_pos hr_pos hrW
  have hχ_cut_cd : ContDiff ℝ ∞ χ_cut := hχ_cut_cd'
  have hχ_cut_zero : ∀ q : Amb d × Amb d,
      (4 * W ≤ ‖q.1 - R • z‖ ∨ 4 * W ≤ ‖q.2 - R • z‖ ∨ ‖q.1 - q.2‖ ≤ r / 2 ∨ 2 * r ≤ ‖q.1 - q.2‖) →
      χ_cut q = 0 := hχ_cut_zero'
  have hχ_cut_bd : ∀ l ≤ k_ord, ∀ q : Amb d × Amb d, ‖iteratedFDeriv ℝ l χ_cut q‖ ≤ B_cut * r ^ (-(l : ℝ)) := hχ_cut_bd'
  have hc'_R_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d * R := mul_pos (Part4aEqualAreaAndDiv.c_ea'_pos d hd) hR
  -- Global smoothness of `H2` and `H1`
  have hH2_cd : ContDiff ℝ (k_ord : ℕ) (Function.uncurry H2) := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : ‖q.1 - R • z‖ ≤ 4 * W ∧ ‖q.2 - R • z‖ ≤ 4 * W ∧ r / 3 < ‖q.1 - q.2‖
    · have h1 : ‖q.1 - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith only [hq.1, hWR, hc'_R_pos]
      have h2 : ‖q.2 - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith only [hq.2.1, hWR, hc'_R_pos]
      have hv0 : 0 < ‖eaDeformExt hd hz hUz R t q.1 - eaDeformExt hd hz hUz R t q.2‖ := by
        have hb := (eaDeformExt_bilip hd hz hUz hR ht h1 h2).1; linarith only [hb, hq.2.2, hr_pos]
      have hmem : q ∈ U_act' :=
        ⟨⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith only [h1, hc'_R_pos],
          by rw [Metric.mem_ball, dist_eq_norm]; linarith only [h2, hc'_R_pos]⟩, hv0⟩
      exact (hχ_cut_cd.contDiffAt.of_le (by simp)).mul ((hK2_cd_act.contDiffAt (hUact_open'.mem_nhds hmem)).of_le (by simp))
    · push Not at hq
      have hev : Function.uncurry H2 =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        by_cases h1 : 4 * W < ‖q.1 - R • z‖
        · filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.sub continuous_const))).mem_nhds h1] with p hp
          dsimp only [Function.uncurry, H2]; rw [show χ_B p.1 * χ_B p.2 * shellBump (‖p.1 - p.2‖ / r) = χ_cut p from rfl, hχ_cut_zero p (Or.inl hp.le), zero_mul]
        · push Not at h1
          by_cases h2 : 4 * W < ‖q.2 - R • z‖
          · filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.sub continuous_const))).mem_nhds h2] with p hp
            dsimp only [Function.uncurry, H2]; rw [show χ_B p.1 * χ_B p.2 * shellBump (‖p.1 - p.2‖ / r) = χ_cut p from rfl, hχ_cut_zero p (Or.inr (Or.inl hp.le)), zero_mul]
          · push Not at h2
            have h3 : ‖q.1 - q.2‖ ≤ r / 3 := hq h1 h2
            filter_upwards [(isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_snd)) continuous_const).mem_nhds (show ‖q.1 - q.2‖ < r / 2 by linarith only [h3, hr_pos])] with p hp
            dsimp only [Function.uncurry, H2]; rw [show χ_B p.1 * χ_B p.2 * shellBump (‖p.1 - p.2‖ / r) = χ_cut p from rfl, hχ_cut_zero p (Or.inr (Or.inr (Or.inl hp.le))), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hH1_cd : ContDiff ℝ (k_ord : ℕ) (Function.uncurry H1) := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : ‖q.1 - R • z‖ ≤ 4 * W ∧ ‖q.2 - R • z‖ ≤ 4 * W ∧ r / 3 < ‖q.1 - q.2‖
    · have hmem : q ∈ U_sh :=
        ⟨⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith only [hq.1, hWR, hc'_R_pos],
          by rw [Metric.mem_ball, dist_eq_norm]; linarith only [hq.2.1, hWR, hc'_R_pos]⟩,
         by change r / 4 < ‖q.1 - q.2‖; linarith only [hq.2.2, hr_pos]⟩
      exact (hχ_cut_cd.contDiffAt.of_le (by simp)).mul ((hK1_cd_sh.contDiffAt (hU_open.mem_nhds hmem)).of_le (by simp))
    · push Not at hq
      have hev : Function.uncurry H1 =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        by_cases h1 : 4 * W < ‖q.1 - R • z‖
        · filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.sub continuous_const))).mem_nhds h1] with p hp
          dsimp only [Function.uncurry, H1]; rw [show χ_B p.1 * χ_B p.2 * shellBump (‖p.1 - p.2‖ / r) = χ_cut p from rfl, hχ_cut_zero p (Or.inl hp.le), zero_mul]
        · push Not at h1
          by_cases h2 : 4 * W < ‖q.2 - R • z‖
          · filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.sub continuous_const))).mem_nhds h2] with p hp
            dsimp only [Function.uncurry, H1]; rw [show χ_B p.1 * χ_B p.2 * shellBump (‖p.1 - p.2‖ / r) = χ_cut p from rfl, hχ_cut_zero p (Or.inr (Or.inl hp.le)), zero_mul]
          · push Not at h2
            have h3 : ‖q.1 - q.2‖ ≤ r / 3 := hq h1 h2
            filter_upwards [(isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_snd)) continuous_const).mem_nhds (show ‖q.1 - q.2‖ < r / 2 by linarith only [h3, hr_pos])] with p hp
            dsimp only [Function.uncurry, H1]; rw [show χ_B p.1 * χ_B p.2 * shellBump (‖p.1 - p.2‖ / r) = χ_cut p from rfl, hχ_cut_zero p (Or.inr (Or.inr (Or.inl hp.le))), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨hH2_cd, hH1_cd, fun a b ha hb hab => ?_, fun l hl q => ?_⟩
  · -- Pointwise short-range bounds for `deformK2` and `deformK1`
    have ha8 : ‖a - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith only [ha, hWR, hc'_R_pos]
    have hb8 : ‖b - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith only [hb, hWR, hc'_R_pos]
    have hpt := deform_kernels_pointwise_bounds hd hs_pos hz hUz hR hW_pos hWR ht hMv ha hb hab
      ((hV0_bd a b ha8 hb8).1.trans (by nlinarith only [hMv, norm_nonneg (a - b)]))
      ((hV1_bd a b ha8 hb8).1.trans (by nlinarith only [hMv, norm_nonneg (a - b)]))
      ((hV2_bd a b ha8 hb8).1.trans (by nlinarith only [hMv, norm_nonneg (a - b)]))
      ((hV10_bd a b ha8 hb8).1.trans (by nlinarith only [hMv, norm_nonneg (a - b)]))
    exact ⟨hpt.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      hpt.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · -- Joint derivative bounds on `H2` and `H1` at `q`
    by_cases hsupp : 4 * W < ‖q.1 - R • z‖ ∨ 4 * W < ‖q.2 - R • z‖ ∨ ‖q.1 - q.2‖ < r / 2 ∨ 2 * r < ‖q.1 - q.2‖
    · have hzero_ev : ∀ K : Amb d → Amb d → ℝ,
          (fun p : Amb d × Amb d => χ_cut p * K p.1 p.2) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := fun K => by
        rcases hsupp with h1 | h2 | h3 | h4
        · filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.sub continuous_const))).mem_nhds h1] with p hp
          rw [hχ_cut_zero p (Or.inl hp.le), zero_mul]
        · filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.sub continuous_const))).mem_nhds h2] with p hp
          rw [hχ_cut_zero p (Or.inr (Or.inl hp.le)), zero_mul]
        · filter_upwards [(isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_snd)) continuous_const).mem_nhds h3] with p hp
          rw [hχ_cut_zero p (Or.inr (Or.inr (Or.inl hp.le))), zero_mul]
        · filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.sub continuous_snd))).mem_nhds h4] with p hp
          rw [hχ_cut_zero p (Or.inr (Or.inr (Or.inr hp.le))), zero_mul]
      have h0_norm : ∀ K : Amb d → Amb d → ℝ,
          ‖iteratedFDeriv ℝ l (fun p : Amb d × Amb d => χ_cut p * K p.1 p.2) q‖ = 0 := fun K => by
        rw [((hzero_ev K).iteratedFDeriv ℝ l).eq_of_nhds]
        cases l with
        | zero => simp
        | succ l' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]
      exact ⟨by change ‖iteratedFDeriv ℝ l (fun p : Amb d × Amb d => χ_cut p * deformK2 hd hz hUz R s t p.1 p.2) q‖ ≤ _; rw [h0_norm]; positivity,
        by change ‖iteratedFDeriv ℝ l (fun p : Amb d × Amb d => χ_cut p * deformK1 hd z U R s p.1 p.2) q‖ ≤ _; rw [h0_norm]; positivity⟩
    · push Not at hsupp
      obtain ⟨hq1, hq2, hq_lo, hq_hi⟩ := hsupp
      have hq1_8 : ‖q.1 - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith only [hq1, hWR, hc'_R_pos]
      have hq2_8 : ‖q.2 - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith only [hq2, hWR, hc'_R_pos]
      have hq_o : q ∈ Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ
          Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) :=
        ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith only [hq1_8, hc'_R_pos],
         by rw [Metric.mem_ball, dist_eq_norm]; linarith only [hq2_8, hc'_R_pos]⟩
      have hq_sh : q ∈ U_sh := ⟨hq_o, by change r / 4 < ‖q.1 - q.2‖; linarith only [hq_lo, hr_pos]⟩
      have hv0_bil := eaDeformExt_bilip hd hz hUz hR ht hq1_8 hq2_8
      have hq_act : q ∈ U_act' := ⟨hq_o, by change 0 < ‖eaDeformExt hd hz hUz R t q.1 - eaDeformExt hd hz hUz R t q.2‖; linarith only [hv0_bil.1, hq_lo, hr_pos]⟩
      have hf0_lo' : (1 / 4) * r ≤ ‖eaDeformExt hd hz hUz R t q.1 - eaDeformExt hd hz hUz R t q.2‖ := by
        linarith only [hv0_bil.1, hq_lo]
      have hf0_hi' : ‖eaDeformExt hd hz hUz R t q.1 - eaDeformExt hd hz hUz R t q.2‖ ≤ 3 * r := by
        linarith only [hv0_bil.2, hq_hi]
      have hK2_bd := deform_K2_deriv_at_shell hd hs_pos k_ord hz hUz hr_pos hMv hCp1 hCp2 hrp1 hrp2
        hq_o hf0_lo' hf0_hi' hV0_cd hV1_cd hV2_cd
        (fun j hj => (hV0_bd q.1 q.2 hq1_8 hq2_8).2 hq_hi j hj)
        (fun j hj => (hV1_bd q.1 q.2 hq1_8 hq2_8).2 hq_hi j hj)
        (fun j hj => (hV2_bd q.1 q.2 hq1_8 hq2_8).2 hq_hi j hj)
      have hK1_bd := deform_K1_deriv_at_shell hd hs_pos k_ord hz hUz hR hr_pos hMv hCp1 hrp1
        hq_o hq_lo hq_hi hV00_cd hV10_cd
        (fun j hj => (hV00_bd q.1 q.2 hq1_8 hq2_8).2 hq_hi j hj)
        (fun j hj => (hV10_bd q.1 q.2 hq1_8 hq2_8).2 hq_hi j hj)
      -- Multiply by `χ_cut`
      have hpow_combine : r ^ (-s) * r ^ (-(l : ℝ)) = r ^ (-s - (l : ℝ)) := by
        rw [← Real.rpow_add hr_pos, sub_eq_add_neg]
      constructor
      · have h1 := deform_mul_rescaled_at k_ord hr_pos (by positivity) (by positivity) hUact_open' hq_act
          (hχ_cut_cd.contDiffOn.of_le (by simp)) (hK2_cd_act.of_le (by simp))
          (fun i hi => hχ_cut_bd i hi q) hK2_bd l hl
        refine h1.trans ?_
        have hcle : (2 ^ k_ord : ℝ) * B_cut * B_K2 ≤ C_ker := by
          have hm1 : B_K2 ≤ max B_K2 B_K1 := le_max_left _ _
          have hm2 : (2 ^ k_ord : ℝ) * B_cut * B_K2 ≤ (2 ^ k_ord : ℝ) * B_cut * max B_K2 B_K1 :=
            mul_le_mul_of_nonneg_left hm1 (by positivity)
          linarith only [hm2, le_max_right C_pt ((2 ^ k_ord : ℝ) * B_cut * max B_K2 B_K1 + 1)]
        calc ((2 ^ k_ord : ℝ) * B_cut * (B_K2 * r ^ (-s))) * r ^ (-(l : ℝ))
            = ((2 ^ k_ord : ℝ) * B_cut * B_K2) * (r ^ (-s) * r ^ (-(l : ℝ))) := by ring
          _ ≤ C_ker * r ^ (-s - (l : ℝ)) := by rw [hpow_combine]; exact mul_le_mul_of_nonneg_right hcle (by positivity)
      · have h1 := deform_mul_rescaled_at k_ord hr_pos (by positivity) (by positivity) hU_open hq_sh
          (hχ_cut_cd.contDiffOn.of_le (by simp)) (hK1_cd_sh.of_le (by simp))
          (fun i hi => hχ_cut_bd i hi q) hK1_bd l hl
        refine h1.trans ?_
        have hcle : (2 ^ k_ord : ℝ) * B_cut * B_K1 ≤ C_ker := by
          have hm1 : B_K1 ≤ max B_K2 B_K1 := le_max_right _ _
          have hm2 : (2 ^ k_ord : ℝ) * B_cut * B_K1 ≤ (2 ^ k_ord : ℝ) * B_cut * max B_K2 B_K1 :=
            mul_le_mul_of_nonneg_left hm1 (by positivity)
          linarith only [hm2, le_max_right C_pt ((2 ^ k_ord : ℝ) * B_cut * max B_K2 B_K1 + 1)]
        calc ((2 ^ k_ord : ℝ) * B_cut * (B_K1 * r ^ (-s))) * r ^ (-(l : ℝ))
            = ((2 ^ k_ord : ℝ) * B_cut * B_K1) * (r ^ (-s) * r ^ (-(l : ℝ))) := by ring
          _ ≤ C_ker * r ^ (-s - (l : ℝ)) := by rw [hpow_combine]; exact mul_le_mul_of_nonneg_right hcle (by positivity)

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless
