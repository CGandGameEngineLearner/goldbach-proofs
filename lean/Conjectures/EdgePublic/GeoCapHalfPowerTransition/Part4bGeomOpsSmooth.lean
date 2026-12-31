import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bGeomOpsTransport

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


/-! ## Section 3: Smooth Householder Frame, radExt, eaBall, and Ball-Averaging Operator -/

noncomputable def unitize {d : ℕ} (y : Amb d) : Amb d := ‖y‖⁻¹ • y

lemma unitize_norm {d : ℕ} {y : Amb d} (hy : y ≠ 0) : ‖unitize y‖ = 1 := by
  dsimp only [unitize]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

lemma unitize_smul_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (y : Amb d) : unitize (c • y) = unitize y := by
  dsimp only [unitize]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
  congr 1; field_simp [hc.ne']

lemma unitize_of_norm_one {d : ℕ} {y : Amb d} (hy : ‖y‖ = 1) : unitize y = y := by
  simp [unitize, hy]

lemma unitize_sub_norm_le {d : ℕ} {y z : Amb d} (hz : ‖z‖ = 1) (hy : y ≠ 0) :
    ‖unitize y - z‖ ≤ 2 * ‖y - z‖ := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hsplit : unitize y - z = ‖y‖⁻¹ • (y - z) + (‖y‖⁻¹ - 1) • z := by
    dsimp only [unitize]; rw [smul_sub, sub_smul, one_smul]; abel
  have h1 : ‖‖y‖⁻¹ • (y - z)‖ = ‖y‖⁻¹ * ‖y - z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos)]
  have h2 : ‖(‖y‖⁻¹ - 1) • z‖ = |1 - ‖y‖| * ‖y‖⁻¹ := by
    rw [norm_smul, hz, mul_one, Real.norm_eq_abs, show ‖y‖⁻¹ - 1 = (1 - ‖y‖) * ‖y‖⁻¹ by field_simp [hy_pos.ne'],
      abs_mul, abs_of_pos (inv_pos.mpr hy_pos)]
  have h3 : |1 - ‖y‖| ≤ ‖y - z‖ := by rw [← hz, abs_sub_comm]; exact abs_norm_sub_norm_le y z
  by_cases hge : 1 ≤ ‖y‖
  · have hinv : ‖y‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    calc ‖unitize y - z‖ ≤ ‖‖y‖⁻¹ • (y - z)‖ + ‖(‖y‖⁻¹ - 1) • z‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖y‖⁻¹ * ‖y - z‖ + |1 - ‖y‖| * ‖y‖⁻¹ := by rw [h1, h2]
      _ ≤ 1 * ‖y - z‖ + ‖y - z‖ * 1 := by gcongr
      _ = 2 * ‖y - z‖ := by ring
  · push Not at hge
    have hsplit2 : unitize y - z = (y - z) + (1 - ‖y‖) • unitize y := by
      dsimp only [unitize]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]; abel
    calc ‖unitize y - z‖ ≤ ‖y - z‖ + ‖(1 - ‖y‖) • unitize y‖ := by rw [hsplit2]; exact norm_add_le _ _
      _ = ‖y - z‖ + |1 - ‖y‖| := by rw [norm_smul, unitize_norm hy, mul_one, Real.norm_eq_abs]
      _ ≤ 2 * ‖y - z‖ := by linarith

lemma unitize_contDiffOn {d : ℕ} : ContDiffOn ℝ ∞ (unitize (d := d)) {y : Amb d | y ≠ 0} := fun _ hy =>
  ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id |>.contDiffWithinAt

noncomputable def smoothFrame {d : ℕ} (z0 : Amb d) (U0 : Ed d →ₗᵢ[ℝ] Amb d) (y : Amb d) :
    Ed d →L[ℝ] Amb d :=
  let yhat : Amb d := unitize y
  U0.toContinuousLinearMap -
    ((1 + ⟪z0, yhat⟫_ℝ)⁻¹ • ((innerSL ℝ yhat).comp U0.toContinuousLinearMap)).smulRight (z0 + yhat)

lemma smoothFrame_apply {d : ℕ} (z0 : Amb d) (U0 : Ed d →ₗᵢ[ℝ] Amb d) (y : Amb d) (u : Ed d) :
    smoothFrame z0 U0 y u =
      U0 u - (⟪U0 u, unitize y⟫_ℝ / (1 + ⟪z0, unitize y⟫_ℝ)) • (z0 + unitize y) := by
  simp only [smoothFrame, sub_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    LinearIsometry.coe_toContinuousLinearMap, smul_eq_mul, real_inner_comm (unitize y) (U0 u), div_eq_inv_mul]

lemma one_add_inner_unitize_pos {d : ℕ} {z0 y : Amb d} (hz0 : ‖z0‖ = 1) (hy : ‖y - z0‖ < 1) :
    y ≠ 0 ∧ 1 < 1 + ⟪z0, unitize y⟫_ℝ := by
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg, hz0] at hy; linarith
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hsq : ‖y - z0‖ ^ 2 < 1 := by nlinarith [norm_nonneg (y - z0)]
  have h2 : ‖y - z0‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, z0⟫_ℝ + 1 := by rw [norm_sub_sq_real, hz0]; ring
  have hinn : 0 < ⟪z0, unitize y⟫_ℝ := by
    dsimp only [unitize]; rw [real_inner_smul_right, real_inner_comm]
    exact mul_pos (inv_pos.mpr hy_pos) (by nlinarith [sq_pos_of_pos hy_pos])
  exact ⟨hy_ne, by linarith⟩

lemma smoothFrame_ortho {d : ℕ} {z0 : Amb d} (hz0 : ‖z0‖ = 1) {U0 : Ed d →ₗᵢ[ℝ] Amb d}
    (_hU0 : ∀ u, ⟪U0 u, z0⟫_ℝ = 0) {y : Amb d} (hy : ‖y - z0‖ < 1) (u : Ed d) :
    ⟪smoothFrame z0 U0 y u, unitize y⟫_ℝ = 0 := by
  obtain ⟨hy_ne, hden⟩ := one_add_inner_unitize_pos hz0 hy
  rw [smoothFrame_apply, inner_sub_left, real_inner_smul_left, inner_add_left,
    real_inner_self_eq_norm_sq, unitize_norm hy_ne, one_pow, add_comm ⟪z0, unitize y⟫_ℝ 1]
  field_simp [(show 1 + ⟪z0, unitize y⟫_ℝ ≠ 0 by linarith).symm.symm]; ring

lemma smoothFrame_norm {d : ℕ} {z0 : Amb d} (hz0 : ‖z0‖ = 1) {U0 : Ed d →ₗᵢ[ℝ] Amb d}
    (hU0 : ∀ u, ⟪U0 u, z0⟫_ℝ = 0) {y : Amb d} (hy : ‖y - z0‖ < 1) (u : Ed d) :
    ‖smoothFrame z0 U0 y u‖ = ‖u‖ := by
  obtain ⟨hy_ne, hden⟩ := one_add_inner_unitize_pos hz0 hy
  have hden_ne : 1 + ⟪z0, unitize y⟫_ℝ ≠ 0 := by linarith
  have hnsq : ‖z0 + unitize y‖ ^ 2 = 2 * (1 + ⟪z0, unitize y⟫_ℝ) := by
    rw [norm_add_sq_real, hz0, unitize_norm hy_ne]; ring
  have hsq : ‖smoothFrame z0 U0 y u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [smoothFrame_apply, norm_sub_sq_real, U0.norm_map, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnsq,
      real_inner_smul_right, inner_add_right, hU0 u, zero_add]
    field_simp [hden_ne]; ring
  nlinarith [norm_nonneg (smoothFrame z0 U0 y u), norm_nonneg u]

noncomputable def smoothFrameLI {d : ℕ} {z0 : Amb d} (hz0 : ‖z0‖ = 1) {U0 : Ed d →ₗᵢ[ℝ] Amb d}
    (hU0 : ∀ u, ⟪U0 u, z0⟫_ℝ = 0) {y : Amb d} (hy : ‖y - z0‖ < 1) : Ed d →ₗᵢ[ℝ] Amb d :=
  { toLinearMap := (smoothFrame z0 U0 y).toLinearMap
    norm_map' := smoothFrame_norm hz0 hU0 hy }

lemma smoothFrameLI_toCLM {d : ℕ} {z0 : Amb d} (hz0 : ‖z0‖ = 1) {U0 : Ed d →ₗᵢ[ℝ] Amb d}
    (hU0 : ∀ u, ⟪U0 u, z0⟫_ℝ = 0) {y : Amb d} (hy : ‖y - z0‖ < 1) :
    (smoothFrameLI hz0 hU0 hy).toContinuousLinearMap = smoothFrame z0 U0 y :=
  ContinuousLinearMap.ext fun _ => rfl

lemma smoothFrame_contDiffOn {d : ℕ} {z0 : Amb d} (hz0 : ‖z0‖ = 1) (U0 : Ed d →ₗᵢ[ℝ] Amb d) :
    ContDiffOn ℝ ∞ (smoothFrame z0 U0) {y : Amb d | ‖y - z0‖ < 1} := by
  have hu_cd : ContDiffOn ℝ ∞ (unitize (d := d)) {y : Amb d | ‖y - z0‖ < 1} :=
    unitize_contDiffOn.mono fun y hy => (one_add_inner_unitize_pos hz0 hy).1
  have hden_cd : ContDiffOn ℝ ∞ (fun y : Amb d => (1 + ⟪z0, unitize y⟫_ℝ)⁻¹) {y : Amb d | ‖y - z0‖ < 1} :=
    (contDiffOn_const.add (contDiffOn_const.inner ℝ hu_cd)).inv fun y hy => by
      linarith [(one_add_inner_unitize_pos hz0 hy).2]
  have hlin_cd : ContDiffOn ℝ ∞ (fun y : Amb d => (innerSL ℝ (unitize y)).comp U0.toContinuousLinearMap)
      {y : Amb d | ‖y - z0‖ < 1} :=
    ((innerSL ℝ : Amb d →L[ℝ] Amb d →L[ℝ] ℝ).contDiff.comp_contDiffOn hu_cd).clm_comp contDiffOn_const
  have hsmulR : IsBoundedBilinearMap ℝ (fun p : (Ed d →L[ℝ] ℝ) × Amb d => p.1.smulRight p.2) :=
    ⟨fun _ _ _ => ContinuousLinearMap.ext fun _ => by simp [add_smul],
     fun _ _ _ => ContinuousLinearMap.ext fun _ => by simp [smul_smul],
     fun _ _ _ => ContinuousLinearMap.ext fun _ => by simp [smul_add],
     fun _ _ _ => ContinuousLinearMap.ext fun _ => by rw [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_comm],
     ⟨1, zero_lt_one, fun c f => by rw [one_mul, ContinuousLinearMap.norm_smulRight_apply]⟩⟩
  exact contDiffOn_const.sub (hsmulR.contDiff.comp_contDiffOn ((hden_cd.smul hlin_cd).prodMk (contDiffOn_const.add hu_cd)))

lemma smoothFrame_equivariant {d : ℕ} (z0 : Amb d) (U0 : Ed d →ₗᵢ[ℝ] Amb d)
    (J : Amb d ≃ₗᵢ[ℝ] Amb d) (y : Amb d) :
    smoothFrame (J z0) (J.toLinearIsometry.comp U0) (J y) =
      J.toContinuousLinearMap.comp (smoothFrame z0 U0 y) := by
  have hJc : ∀ v : Amb d, J.toContinuousLinearMap v = J v := fun _ => rfl
  ext u
  have hunit : unitize (J y) = J (unitize y) := by simp [unitize, J.norm_map, map_smul]
  rw [smoothFrame_apply, ContinuousLinearMap.comp_apply, hJc,
    smoothFrame_apply, hunit, map_sub, map_smul, map_add]
  simp only [LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry, J.inner_map_map]

noncomputable def radExt {d : ℕ} (R : ℝ) (x0 : Amb d) (T : ℝ)
    (A : Amb d → (Amb d →L[ℝ] Amb d)) (x : Amb d) : Amb d →L[ℝ] Amb d :=
  if x = 0 then 0 else stressChi (‖x - x0‖ / (2 * T)) • A ((R / ‖x‖) • x)

lemma radExt_eq_on_sphere {d : ℕ} {R T : ℝ} {x0 : Amb d} {A : Amb d → (Amb d →L[ℝ] Amb d)}
    (hR : 0 < R) (hT : 0 < T) (hA_supp : ∀ y, T < ‖y - x0‖ → A y = 0)
    {x : Amb d} (hx : ‖x‖ = R) :
    radExt R x0 T A x = A x := by
  have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; linarith
  simp only [radExt, hx0, ite_false, hx, div_self hR.ne', one_smul]
  by_cases hle : ‖x - x0‖ ≤ T
  · rw [stressChi_one_of_Icc (by positivity) (by rw [div_le_one (by positivity)]; linarith), one_smul]
  · push Not at hle; ext u; simp [hA_supp x hle]

noncomputable def eaBall (d : ℕ) (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d) (R W : ℝ) : Set (Amb d) :=
  eaChart d z U R '' Metric.closedBall (0 : Ed d) W

private lemma alpha_ea_strictAntiOn (d : ℕ) (hd : 2 ≤ d) :
    StrictAntiOn (α_ea d) (Set.Ico 0 (δ_ea d)) := by
  have h := delta_ea_spec d hd
  have hphi_sm : StrictMonoOn (eaPhi d) (Set.Ico 0 (δ_ea d)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 (δ_ea d))
      (h.phi_cd.continuousOn.mono fun τ hτ => ⟨by linarith [hτ.1, h.δ_pos], hτ.2⟩) fun τ hτ => ?_
    rw [interior_Ico] at hτ
    linarith [(h.dphi_bd τ ⟨by linarith [hτ.1, h.δ_pos], hτ.2⟩).1]
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have hmem : ∀ τ ∈ Set.Ico 0 (δ_ea d), 0 ≤ eaPhi d τ ∧ Real.sqrt (eaPhi d τ) ∈ Set.Icc 0 Real.pi := fun τ hτ => by
    have hm : τ ∈ Set.Ioo (-δ_ea d) (δ_ea d) := ⟨by linarith [hτ.1, h.δ_pos], hτ.2⟩
    have hnn : 0 ≤ eaPhi d τ := by rw [← h.q_mul τ hm]; nlinarith [hτ.1, h.q_ge τ hm]
    have hlt1 : Real.sqrt (eaPhi d τ) < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt hnn (abs_lt.mp (h.phi_lt1 τ hm)).2
    exact ⟨hnn, Real.sqrt_nonneg _, by linarith [Real.pi_gt_three]⟩
  have heq : ∀ τ ∈ Set.Ico 0 (δ_ea d), α_ea d τ = Real.cos (Real.sqrt (eaPhi d τ)) := fun τ hτ => by
    conv_lhs => rw [α_ea, ← Real.sq_sqrt (hmem τ hτ).1, cosSq_sq]
  rw [heq τ₁ hτ₁, heq τ₂ hτ₂]
  exact Real.strictAntiOn_cos (hmem τ₁ hτ₁).2 (hmem τ₂ hτ₂).2
    (Real.strictMonoOn_sqrt (hmem τ₁ hτ₁).1 (hmem τ₂ hτ₂).1 (hphi_sm hτ₁ hτ₂ hlt))

theorem eaBall_eq_chord_cap (d : ℕ) (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R W : ℝ} (hR : 0 < R)
    (hW0 : 0 ≤ W) (hW : W < c_ea d * R) :
    eaBall d z U R W =
      {x : Amb d | ‖x‖ = R ∧ ‖x - R • z‖ ≤ R * Real.sqrt (2 * (1 - α_ea d (W ^ 2 / R ^ 2)))} := by
  have h := delta_ea_spec d hd
  have hW_sq_lt : W ^ 2 / R ^ 2 < δ_ea d := by
    rw [div_lt_iff₀ (sq_pos_of_pos hR)]
    have hc2 : (c_ea d) ^ 2 = δ_ea d / 4 := by simp only [c_ea, div_pow, Real.sq_sqrt h.δ_pos.le]; ring
    calc W ^ 2 < (c_ea d * R) ^ 2 := by nlinarith [mul_pos (c_ea_pos d hd) hR]
      _ = δ_ea d / 4 * R ^ 2 := by rw [mul_pow, hc2]
      _ < δ_ea d * R ^ 2 := by nlinarith [h.δ_pos, sq_pos_of_pos hR]
  have hc_lt_sqrt : c_ea d * R < Real.sqrt (δ_ea d) * R := by unfold c_ea; nlinarith [Real.sqrt_pos.mpr h.δ_pos]
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩
    have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hu_lt : ‖u‖ < Real.sqrt (δ_ea d) * R := by linarith
    refine ⟨eaChart_norm d hd hz hUz hR hu_lt, ?_⟩
    rw [eaChart_chord_dist d hd hz hUz hR hu_lt]
    have hτ_le : ‖u‖ ^ 2 / R ^ 2 ≤ W ^ 2 / R ^ 2 := div_le_div_of_nonneg_right (by nlinarith [norm_nonneg u]) (sq_nonneg R)
    have hα_ge : α_ea d (W ^ 2 / R ^ 2) ≤ α_ea d (‖u‖ ^ 2 / R ^ 2) :=
      (alpha_ea_strictAntiOn d hd).antitoneOn ⟨by positivity, lt_of_le_of_lt hτ_le hW_sq_lt⟩ ⟨by positivity, hW_sq_lt⟩ hτ_le
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hR.le
  · rintro ⟨hx_norm, hchord⟩
    set c : ℝ := ⟪x, z⟫_ℝ / R
    have hsub_sq : ‖x - R • z‖ ^ 2 = R ^ 2 * (2 * (1 - c)) := by
      rw [norm_sub_sq_real, hx_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hz, mul_one, inner_smul_right]
      dsimp only [c]; field_simp [hR.ne']; ring
    have h1mc : 0 ≤ 2 * (1 - α_ea d (W ^ 2 / R ^ 2)) := by
      have hsq := alpha_beta_ea_sq_sum d hd ⟨by positivity, hW_sq_lt⟩
      have hα1 : α_ea d (W ^ 2 / R ^ 2) ≤ 1 := by nlinarith [sq_nonneg (α_ea d (W ^ 2 / R ^ 2)), show 0 ≤ W ^ 2 / R ^ 2 * (β_ea d (W ^ 2 / R ^ 2)) ^ 2 by positivity]
      linarith
    have hc_ge : α_ea d (W ^ 2 / R ^ 2) ≤ c := by
      have hsq_le : ‖x - R • z‖ ^ 2 ≤ (R * Real.sqrt (2 * (1 - α_ea d (W ^ 2 / R ^ 2)))) ^ 2 := by nlinarith [norm_nonneg (x - R • z)]
      rw [hsub_sq, mul_pow, Real.sq_sqrt h1mc] at hsq_le
      nlinarith [sq_pos_of_pos hR]
    have hc_le : c ≤ 1 := by
      dsimp only [c]; rw [div_le_one hR]
      calc ⟪x, z⟫_ℝ ≤ |⟪x, z⟫_ℝ| := le_abs_self _
        _ ≤ ‖x‖ * ‖z‖ := abs_real_inner_le_norm x z
        _ = R := by rw [hx_norm, hz, mul_one]
    have hcont : ContinuousOn (fun t : ℝ => α_ea d (t ^ 2 / R ^ 2)) (Set.Icc 0 W) :=
      (alpha_ea_contDiffOn d hd).continuousOn.comp ((continuousOn_id.pow 2).div_const (R ^ 2)) fun t ht =>
        ⟨by linarith [h.δ_pos, show 0 ≤ t ^ 2 / R ^ 2 by positivity],
         lt_of_le_of_lt (div_le_div_of_nonneg_right (by nlinarith [ht.1, ht.2]) (sq_nonneg R)) hW_sq_lt⟩
    have hmem_c : c ∈ Set.Icc (α_ea d (W ^ 2 / R ^ 2)) (α_ea d (0 ^ 2 / R ^ 2)) := by
      rw [zero_pow two_ne_zero, zero_div, alpha_ea_zero d hd]; exact ⟨hc_ge, hc_le⟩
    obtain ⟨t, ht_Icc, hαt⟩ := intermediate_value_Icc' hW0 hcont hmem_c
    have ht_lt : t ^ 2 / R ^ 2 < δ_ea d := lt_of_le_of_lt (div_le_div_of_nonneg_right (by nlinarith [ht_Icc.1, ht_Icc.2]) (sq_nonneg R)) hW_sq_lt
    set w : Ed d := ContinuousLinearMap.adjoint U.toContinuousLinearMap x
    have hdecomp := orth_decomp_amb z hz U hUz x
    have hw_sq : ‖w‖ ^ 2 = (t * β_ea d (t ^ 2 / R ^ 2)) ^ 2 := by
      have hnorm_d : ‖x‖ ^ 2 = ⟪x, z⟫_ℝ ^ 2 + ‖w‖ ^ 2 := by
        conv_lhs => rw [hdecomp]
        rw [norm_add_sq_real, norm_smul, hz, mul_one, Real.norm_eq_abs, sq_abs, U.norm_map,
          inner_smul_left, real_inner_comm (U w) z, hUz w, mul_zero, mul_zero, add_zero]
      have hxz : ⟪x, z⟫_ℝ = R * c := by dsimp only [c]; field_simp [hR.ne']
      have hαβ := alpha_beta_ea_sq_sum d hd ⟨by positivity, ht_lt⟩
      rw [hx_norm, hxz, ← hαt] at hnorm_d
      have hR2 : R ^ 2 * (t ^ 2 / R ^ 2 * (β_ea d (t ^ 2 / R ^ 2)) ^ 2) = (t * β_ea d (t ^ 2 / R ^ 2)) ^ 2 := by
        field_simp [(sq_pos_of_pos hR).ne']
      linear_combination -hnorm_d - R ^ 2 * hαβ + hR2
    have hβ_pos : 0 < β_ea d (t ^ 2 / R ^ 2) := beta_ea_pos d hd ⟨by positivity, ht_lt⟩
    have hw_eq : ‖w‖ = t * β_ea d (t ^ 2 / R ^ 2) := by nlinarith [norm_nonneg w, mul_nonneg ht_Icc.1 hβ_pos.le]
    set u : Ed d := (β_ea d (t ^ 2 / R ^ 2))⁻¹ • w
    have hu_norm : ‖u‖ = t := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ_pos), hw_eq]
      field_simp [hβ_pos.ne']
    refine ⟨u, by rw [Metric.mem_closedBall, dist_zero_right, hu_norm]; exact ht_Icc.2, ?_⟩
    dsimp only at hαt
    dsimp only [eaChart]; rw [hu_norm, hαt, show R * c = ⟪x, z⟫_ℝ by dsimp only [c]; field_simp [hR.ne']]
    dsimp only [u]; rw [map_smul, smul_smul, mul_inv_cancel₀ hβ_pos.ne', one_smul]; exact hdecomp.symm

lemma eaBall_frame_indep (d : ℕ) (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U₁ U₂ : Ed d →ₗᵢ[ℝ] Amb d} (hU₁ : ∀ u, ⟪U₁ u, z⟫_ℝ = 0) (hU₂ : ∀ u, ⟪U₂ u, z⟫_ℝ = 0)
    {R W : ℝ} (hR : 0 < R) (hW0 : 0 ≤ W) (hW : W < c_ea d * R) :
    eaBall d z U₁ R W = eaBall d z U₂ R W := by
  rw [eaBall_eq_chord_cap d hd hz hU₁ hR hW0 hW, eaBall_eq_chord_cap d hd hz hU₂ hR hW0 hW]

lemma eaBall_symm (d : ℕ) (hd : 2 ≤ d) {R W : ℝ} {x z : Amb d} (hx : ‖x‖ = R) (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {U' : Ed d →ₗᵢ[ℝ] Amb d} (hUx : ∀ u, ⟪U' u, R⁻¹ • x⟫_ℝ = 0)
    (hR : 0 < R) (hW0 : 0 ≤ W) (hW : W < c_ea d * R) :
    x ∈ eaBall d z U R W ↔ R • z ∈ eaBall d (R⁻¹ • x) U' R W := by
  have hx1 : ‖R⁻¹ • x‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hx, inv_mul_cancel₀ hR.ne']
  have hRz : ‖R • z‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hz, mul_one]
  rw [eaBall_eq_chord_cap d hd hz hUz hR hW0 hW, eaBall_eq_chord_cap d hd hx1 hUx hR hW0 hW]
  simp only [Set.mem_ofPred_eq, hx, hRz, true_and, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, norm_sub_rev]

noncomputable def c_geom (d : ℕ) : ℝ := c_ea' d / 64

lemma c_geom_pos (d : ℕ) (hd : 2 ≤ d) : 0 < c_geom d := by unfold c_geom; linarith [c_ea'_pos d hd]

lemma c_ea'_le_eighth (d : ℕ) (hd : 2 ≤ d) : c_ea' d ≤ 1 / 8 := by
  unfold c_ea' c_ea
  have h1 : Real.sqrt (δ_ea d) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]; exact Real.sqrt_le_sqrt (delta_ea_le d hd)
  linarith

noncomputable def eaChartCLM (d : ℕ) (z : Amb d) (F : Ed d →L[ℝ] Amb d) (R : ℝ) (u : Ed d) : Amb d :=
  (R * α_ea d (‖u‖ ^ 2 / R ^ 2)) • z + β_ea d (‖u‖ ^ 2 / R ^ 2) • F u

noncomputable def ballAvgOp (d : ℕ) (R : ℝ) (x0 : Amb d) (U0 : Ed d →ₗᵢ[ℝ] Amb d)
    (T W : ℝ) (A : Amb d → (Amb d →L[ℝ] Amb d)) (x : Amb d) : Amb d →L[ℝ] Amb d :=
  if x = 0 then 0 else
    let xhat : Amb d := unitize x
    let F : Ed d →L[ℝ] Amb d := smoothFrame (unitize x0) U0 xhat
    (stressChi (‖x - x0‖ / (2 * T)) * (volume.real (Metric.ball (0 : Ed d) W))⁻¹) •
      ∫ u in Metric.ball (0 : Ed d) W,
        let q : Amb d := eaChartCLM d xhat F 1 (R⁻¹ • u)
        opA d xhat q (A (R • q))

/-! ### Smooth Representation of opA in Standard Frame (z0 d, U0 d) -/

private noncomputable def projEdStd (d : ℕ) : Amb d →L[ℝ] Ed d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y : Amb d => WithLp.toLp 2 (fun i : Fin d => y i.castSucc)
      map_add' := fun _ _ => by ext i; simp
      map_smul' := fun _ _ => by ext i; simp }

noncomputable def stdBasisMat (d : ℕ) (a b : Fin (d + 1)) : Amb d →L[ℝ] Amb d :=
  (innerSL ℝ (EuclideanSpace.single b (1 : ℝ))).smulRight (EuclideanSpace.single a (1 : ℝ))

lemma clm_eq_sum_stdBasisMat {d : ℕ} (M : Amb d →L[ℝ] Amb d) :
    M = ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
      ⟪M (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ • stdBasisMat d a b := by
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
  have hu : u = ∑ b : Fin (d + 1), (u b) • EuclideanSpace.single b (1 : ℝ) := by ext k; simp [EuclideanSpace.single, Pi.single_apply]
  have hv : v = ∑ a : Fin (d + 1), (v a) • EuclideanSpace.single a (1 : ℝ) := by ext k; simp [EuclideanSpace.single, Pi.single_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, stdBasisMat,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sum_inner, real_inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
  conv_lhs => rw [hu, map_sum, sum_inner]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, real_inner_smul_left]
  conv_lhs => rw [hv, inner_sum]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp; ring

private noncomputable def dfStdCol (d : ℕ) (M : Amb d →L[ℝ] Amb d) (k : Fin (d + 1))
    (pq : Amb d × Amb d) : Amb d :=
  let F : Ed d →L[ℝ] Amb d := smoothFrame (z0 d) (U0 d) pq.2
  let Fadj : Amb d →L[ℝ] Ed d := ContinuousLinearMap.adjoint F
  let Jq : Amb d →L[ℝ] Amb d := (EuclideanSpace.proj (Fin.last d) : Amb d →L[ℝ] ℝ).smulRight (unitize pq.2) + F.comp (projEdStd d)
  let w : Ed d := Fadj pq.1
  let hk : Ed d := Fadj (EuclideanSpace.single k 1)
  Jq (((fderiv ℝ (modelFDeriv d) w) hk) (Fadj (M (F (modelInv d w)))) +
      modelFDeriv d w (Fadj (M (F ((fderiv ℝ (modelInv d) w) hk)))))

private noncomputable def dfStdSmooth (d : ℕ) (M : Amb d →L[ℝ] Amb d) (pq : Amb d × Amb d) :
    Amb d →L[ℝ] Amb d :=
  ∑ k : Fin (d + 1), (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).smulRight (dfStdCol d M k pq)

private noncomputable def opLStdSmooth (d : ℕ) (M : Amb d →L[ℝ] Amb d) (pq : Amb d × Amb d) :
    Amb d →L[ℝ] Amb d :=
  let D : Amb d →L[ℝ] Amb d := dfStdSmooth d M pq
  (1 / 2 : ℝ) • ((tanId 1 pq.1).comp (D.comp (tanId 1 pq.1)) +
    (tanId 1 pq.1).comp ((ContinuousLinearMap.adjoint D).comp (tanId 1 pq.1)))

noncomputable def opAStdSmooth (d : ℕ) (M : Amb d →L[ℝ] Amb d) (pq : Amb d × Amb d) :
    Amb d →L[ℝ] Amb d :=
  opLStdSmooth d M pq - (tensorTrace M / (d : ℝ)) • opLStdSmooth d (ContinuousLinearMap.id ℝ (Amb d)) pq +
    (tensorTrace M / (d : ℝ)) • tanId 1 pq.1

lemma opAStdSmooth_contDiffOn (d : ℕ) (hd : 2 ≤ d) (M : Amb d →L[ℝ] Amb d) :
    ContDiffOn ℝ ∞ (opAStdSmooth d M) (Metric.ball (z0 d) (c_ea' d / 4) ×ˢ Metric.ball (z0 d) (c_ea' d / 4)) := by
  set D_std : Set (Amb d × Amb d) := Metric.ball (z0 d) (c_ea' d / 4) ×ˢ Metric.ball (z0 d) (c_ea' d / 4)
  have hc'_le := c_ea'_le_eighth d hd
  have hq_sub : Set.MapsTo Prod.snd D_std {y : Amb d | ‖y - z0 d‖ < 1} := fun pq hpq => by
    have : ‖pq.2 - z0 d‖ < c_ea' d / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hpq.2
    show ‖pq.2 - z0 d‖ < 1; linarith
  have hF_cd : ContDiffOn ℝ ∞ (fun pq : Amb d × Amb d => smoothFrame (z0 d) (U0 d) pq.2) D_std :=
    (smoothFrame_contDiffOn (z0_norm d) (U0 d)).comp contDiffOn_snd hq_sub
  have hFadj_cd : ContDiffOn ℝ ∞ (fun pq : Amb d × Amb d => ContinuousLinearMap.adjoint (smoothFrame (z0 d) (U0 d) pq.2)) D_std :=
    (ContinuousLinearMap.adjoint : (Ed d →L[ℝ] Amb d) ≃ₗᵢ[ℝ] (Amb d →L[ℝ] Ed d)).toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn hF_cd
  have huq_cd : ContDiffOn ℝ ∞ (fun pq : Amb d × Amb d => unitize pq.2) D_std :=
    unitize_contDiffOn.comp contDiffOn_snd fun pq hpq => (one_add_inner_unitize_pos (z0_norm d) (hq_sub hpq)).1
  have hJq_cd : ContDiffOn ℝ ∞ (fun pq : Amb d × Amb d =>
      (EuclideanSpace.proj (Fin.last d) : Amb d →L[ℝ] ℝ).smulRight (unitize pq.2) +
      (smoothFrame (z0 d) (U0 d) pq.2).comp (projEdStd d)) D_std := by
    have hsm1 : ContDiff ℝ ∞ (fun v : Amb d => (EuclideanSpace.proj (Fin.last d) : Amb d →L[ℝ] ℝ).smulRight v) :=
      ((ContinuousLinearMap.smulRightL ℝ (Amb d) (Amb d) (EuclideanSpace.proj (Fin.last d) : Amb d →L[ℝ] ℝ)).contDiff)
    exact (hsm1.comp_contDiffOn huq_cd).add (hF_cd.clm_comp contDiffOn_const)
  have hw_cd : ContDiffOn ℝ ∞ (fun pq : Amb d × Amb d => ContinuousLinearMap.adjoint (smoothFrame (z0 d) (U0 d) pq.2) pq.1) D_std :=
    hFadj_cd.clm_apply contDiffOn_fst
  have hw_maps : Set.MapsTo (fun pq : Amb d × Amb d => ContinuousLinearMap.adjoint (smoothFrame (z0 d) (U0 d) pq.2) pq.1)
      D_std (Metric.ball (0 : Ed d) (c_ea' d)) := fun pq hpq => by
    have hp : ‖pq.1 - z0 d‖ < c_ea' d / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hpq.1
    have hq : ‖pq.2 - z0 d‖ < c_ea' d / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hpq.2
    have hq1 : ‖pq.2 - z0 d‖ < 1 := hq_sub hpq
    have hq_ne : pq.2 ≠ 0 := (one_add_inner_unitize_pos (z0_norm d) hq1).1
    let FLI := smoothFrameLI (z0_norm d) (U0_orth_z0 d) hq1
    have hF_eq : smoothFrame (z0 d) (U0 d) pq.2 = FLI.toContinuousLinearMap := rfl
    have h0 : ContinuousLinearMap.adjoint FLI.toContinuousLinearMap (unitize pq.2) = 0 :=
      adjoint_U_apply_z (unitize pq.2) FLI (smoothFrame_ortho (z0_norm d) (U0_orth_z0 d) hq1)
    rw [Metric.mem_ball, dist_zero_right]; dsimp only
    rw [hF_eq, show ContinuousLinearMap.adjoint FLI.toContinuousLinearMap pq.1 =
        ContinuousLinearMap.adjoint FLI.toContinuousLinearMap (pq.1 - unitize pq.2) by rw [map_sub, h0, sub_zero]]
    have hadj_n : ‖ContinuousLinearMap.adjoint FLI.toContinuousLinearMap‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact FLI.norm_toContinuousLinearMap_le
    have htri : ‖pq.1 - unitize pq.2‖ ≤ ‖pq.1 - z0 d‖ + ‖unitize pq.2 - z0 d‖ := by
      have := norm_add_le (pq.1 - z0 d) (z0 d - unitize pq.2); rw [norm_sub_rev (z0 d)] at this; simpa [sub_add_sub_cancel] using this
    have hu_bd := unitize_sub_norm_le (z0_norm d) hq_ne
    calc ‖ContinuousLinearMap.adjoint FLI.toContinuousLinearMap (pq.1 - unitize pq.2)‖
        ≤ 1 * ‖pq.1 - unitize pq.2‖ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hadj_n (norm_nonneg _))
      _ < c_ea' d := by linarith [c_ea'_pos d hd]
  have hfd_mf : ContDiffOn ℝ ∞ (fderiv ℝ (modelFDeriv d)) (Metric.ball (0 : Ed d) (c_ea' d)) :=
    ((modelFDeriv_contDiffOn hd).fderivWithin Metric.isOpen_ball.uniqueDiffOn (by simp)).congr
      fun w hw => (fderivWithin_of_isOpen Metric.isOpen_ball hw).symm
  have hfd_mi : ContDiffOn ℝ ∞ (fderiv ℝ (modelInv d)) (Metric.ball (0 : Ed d) (c_ea' d)) :=
    ((modelInv_contDiffOn hd).fderivWithin Metric.isOpen_ball.uniqueDiffOn (by simp)).congr
      fun w hw => (fderivWithin_of_isOpen Metric.isOpen_ball hw).symm
  have hopL_cd : ∀ N : Amb d →L[ℝ] Amb d, ContDiffOn ℝ ∞ (opLStdSmooth d N) D_std := fun N => by
    have hdf_cd : ContDiffOn ℝ ∞ (dfStdSmooth d N) D_std := by
      refine ContDiffOn.sum fun k _ => ?_
      have hcol : ContDiffOn ℝ ∞ (dfStdCol d N k) D_std := by
        have hhk := hFadj_cd.clm_apply (contDiffOn_const (c := (EuclideanSpace.single k (1 : ℝ) : Amb d)))
        have hinv_w := (modelInv_contDiffOn hd).comp hw_cd hw_maps
        have ht1 := ((hfd_mf.comp hw_cd hw_maps).clm_apply hhk).clm_apply
          (hFadj_cd.clm_apply (N.contDiff.comp_contDiffOn (hF_cd.clm_apply hinv_w)))
        have ht2 := ((modelFDeriv_contDiffOn hd).comp hw_cd hw_maps).clm_apply
          (hFadj_cd.clm_apply (N.contDiff.comp_contDiffOn (hF_cd.clm_apply ((hfd_mi.comp hw_cd hw_maps).clm_apply hhk))))
        exact hJq_cd.clm_apply (ht1.add ht2)
      exact (ContinuousLinearMap.smulRightL ℝ (Amb d) (Amb d) (innerSL ℝ (EuclideanSpace.single k (1 : ℝ)))).contDiff.comp_contDiffOn hcol
    have htan_p : ContDiffOn ℝ ∞ (fun pq : Amb d × Amb d => tanId 1 pq.1) D_std :=
      (tanId_contDiff 1).comp_contDiffOn contDiffOn_fst
    have hadj_df : ContDiffOn ℝ ∞ (fun pq => ContinuousLinearMap.adjoint (dfStdSmooth d N pq)) D_std :=
      (ContinuousLinearMap.adjoint : (Amb d →L[ℝ] Amb d) ≃ₗᵢ[ℝ] (Amb d →L[ℝ] Amb d)).toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn hdf_cd
    exact ((htan_p.clm_comp (hdf_cd.clm_comp htan_p)).add (htan_p.clm_comp (hadj_df.clm_comp htan_p))).const_smul (1 / 2 : ℝ)
  exact ((hopL_cd M).sub ((hopL_cd (ContinuousLinearMap.id ℝ (Amb d))).const_smul _)).add
    (((tanId_contDiff 1).comp_contDiffOn contDiffOn_fst).const_smul _)

lemma opAStdSmooth_eq_opA (d : ℕ) (hd : 2 ≤ d) (M : Amb d →L[ℝ] Amb d)
    {p q : Amb d} (hq : ‖q‖ = 1) (hp_mem : ‖p - z0 d‖ < c_ea' d / 4) (hq_mem : ‖q - z0 d‖ < c_ea' d / 4) :
    opAStdSmooth d M (p, q) = opA d p q M := by
  have hc'_le := c_ea'_le_eighth d hd
  have hq1 : ‖q - z0 d‖ < 1 := by linarith
  have hpq : ‖p - q‖ < c_ea' d := by
    have := norm_add_le (p - z0 d) (z0 d - q); rw [norm_sub_rev (z0 d)] at this; simp only [sub_add_sub_cancel] at this
    linarith [c_ea'_pos d hd]
  let FLI := smoothFrameLI (z0_norm d) (U0_orth_z0 d) hq1
  have hFLI_orth : ∀ u, ⟪FLI u, q⟫_ℝ = 0 := fun u => by
    change ⟪smoothFrame (z0 d) (U0 d) q u, q⟫_ℝ = 0
    simpa [unitize_of_norm_one hq] using smoothFrame_ortho (z0_norm d) (U0_orth_z0 d) hq1 u
  have hopL_eq : ∀ N : Amb d →L[ℝ] Amb d, opLStdSmooth d N (p, q) = opL d p q N := fun N => by
    rw [opL_eq_symTanDiff_anyFrame hd hq hFLI_orth N hpq]
    have hdf_eq : dfStdSmooth d N (p, q) = fderiv ℝ (eaDeformVec d q FLI 1 N) p := by
      let J := frameIso d q hq FLI hFLI_orth
      let A : Amb d →L[ℝ] Ed d := ContinuousLinearMap.adjoint FLI.toContinuousLinearMap
      let L_N : Ed d →L[ℝ] Ed d := A.comp (N.comp FLI.toContinuousLinearMap)
      have hev : eaDeformVec d q FLI 1 N =ᶠ[𝓝 p] fun y => J (modelFDeriv d (A y) (L_N (modelInv d (A y)))) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hpq))
          fun y hy => by simpa [J, A, L_N] using eaDeformVec_eq_model hd hq hFLI_orth one_pos N (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
      have hAp_ball : A p ∈ Metric.ball (0 : Ed d) (c_ea' d) := by
        rw [Metric.mem_ball, dist_zero_right, show A p = A (p - q) by dsimp only [A]; rw [map_sub, adjoint_U_apply_z q FLI hFLI_orth, sub_zero]]
        have hadj_n : ‖A‖ ≤ 1 := by dsimp only [A]; rw [LinearIsometryEquiv.norm_map]; exact FLI.norm_toContinuousLinearMap_le
        exact ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hadj_n (norm_nonneg _))).trans_lt (by simpa using hpq)
      have hdmf := ((modelFDeriv_contDiffOn hd).contDiffAt (Metric.isOpen_ball.mem_nhds hAp_ball)).differentiableAt (by simp)
      have hdmi := ((modelInv_contDiffOn hd).contDiffAt (Metric.isOpen_ball.mem_nhds hAp_ball)).differentiableAt (by simp)
      have hprod := hdmf.hasFDerivAt.clm_apply (L_N.hasFDerivAt.comp (A p) hdmi.hasFDerivAt)
      have hfd_p := (J.toContinuousLinearMap.hasFDerivAt.comp p (hprod.comp p A.hasFDerivAt)).fderiv
      rw [hev.fderiv_eq]
      change dfStdSmooth d N (p, q) =
        fderiv ℝ (⇑J.toContinuousLinearMap ∘ (fun y => modelFDeriv d y ((⇑L_N ∘ modelInv d) y)) ∘ ⇑A) p
      rw [hfd_p]
      refine ContinuousLinearMap.ext fun u => ?_
      have hu : u = ∑ k : Fin (d + 1), (u k) • EuclideanSpace.single k (1 : ℝ) := by ext j; simp [EuclideanSpace.single, Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp only [dfStdSmooth, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, EuclideanSpace.inner_single_left, one_mul, starRingEnd_apply, star_trivial]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]; congr 1
      change dfStdCol d N k (p, q) = J (modelFDeriv d (A p) (L_N ((fderiv ℝ (modelInv d) (A p)) (A (EuclideanSpace.single k 1)))) +
        ((fderiv ℝ (modelFDeriv d) (A p)) (A (EuclideanSpace.single k 1))) (L_N (modelInv d (A p))))
      dsimp only [dfStdCol]
      have hJq_eq : ∀ v : Amb d, ((EuclideanSpace.proj (Fin.last d) : Amb d →L[ℝ] ℝ).smulRight (unitize q) +
          (smoothFrame (z0 d) (U0 d) q).comp (projEdStd d)) v = J v := fun v => by
        simp [J, frameIso, unitize_of_norm_one hq, projEdStd, FLI, smoothFrameLI]
      rw [hJq_eq]; congr 1; exact add_comm _ _
    dsimp only [opLStdSmooth, symTanDiff]; rw [hdf_eq]
  have h1 : M - (tensorTrace M / (d : ℝ)) • tanId 1 q = M + (-(tensorTrace M / (d : ℝ))) • tanId 1 q :=
    ContinuousLinearMap.ext fun _ => by simp [sub_eq_add_neg, neg_smul]
  rw [opAStdSmooth, hopL_eq M, hopL_eq (ContinuousLinearMap.id ℝ (Amb d)), ← opL_tanId_eq_id hd hq hpq,
    opA, h1, (opL_linear_M hd hq hpq).1, (opL_linear_M hd hq hpq).2]
  ext u; simp [sub_eq_add_neg, neg_smul]

lemma opA_eq_sum_stdBasisMat (d : ℕ) (hd : 2 ≤ d) {p q : Amb d} (hq : ‖q‖ = 1)
    (hp_mem : ‖p - z0 d‖ < c_ea' d / 4) (hq_mem : ‖q - z0 d‖ < c_ea' d / 4) (M : Amb d →L[ℝ] Amb d) :
    opA d p q M = ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
      ⟪M (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ •
        opAStdSmooth d (stdBasisMat d a b) (p, q) := by
  have hpq : ‖p - q‖ < c_ea' d := by
    have := norm_add_le (p - z0 d) (z0 d - q); rw [norm_sub_rev (z0 d)] at this; simp only [sub_add_sub_cancel] at this
    linarith [c_ea'_pos d hd]
  have hlin := opA_linear_M hd hq hpq
  have hsum_op : ∀ {ι : Type} (s : Finset ι) (g : ι → (Amb d →L[ℝ] Amb d)),
      opA d p q (∑ i ∈ s, g i) = ∑ i ∈ s, opA d p q (g i) := by
    intro ι s g; classical induction s using Finset.induction with
    | empty => simp [opA_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin.1, ih]
  conv_lhs => rw [clm_eq_sum_stdBasisMat M]
  rw [hsum_op]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [hsum_op]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [hlin.2, ← opAStdSmooth_eq_opA d hd (stdBasisMat d a b) hq hp_mem hq_mem]

lemma continuousOn_sum_geom {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {s : Set α} (t : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) : ContinuousOn (fun x => ∑ i ∈ t, f i x) s := by
  classical induction t using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    rw [show (fun x => ∑ i ∈ insert a t, f i x) = f a + fun x => ∑ i ∈ t, f i x from
      funext fun x => Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma completeSpace_clm_amb (d : ℕ) : CompleteSpace (Amb d →L[ℝ] Amb d) :=
  FiniteDimensional.completeSpace ℝ (Amb d →L[ℝ] Amb d)

lemma contDiffOn_partial_fst {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set E} {t : Set F} {Φ : E × F → G} {N : ℕ∞ω}
    (hΦ : ContDiffOn ℝ N Φ (s ×ˢ t)) {u : F} (hu : u ∈ t) :
    ContDiffOn ℝ N (fun y => Φ (y, u)) s :=
  hΦ.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hy => ⟨hy, hu⟩

lemma continuousOn_partial_snd {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {s : Set E} {t : Set F} {Φ : E × F → G}
    (hΦ : ContinuousOn Φ (s ×ˢ t)) {y : E} (hy : y ∈ s) :
    ContinuousOn (fun u => Φ (y, u)) t :=
  hΦ.comp (continuousOn_const.prodMk continuousOn_id) fun _ hu => ⟨hy, hu⟩

lemma continuousOn_partial_fst_iteratedFDeriv {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set E} {t : Set F} (hs : IsOpen s) (ht : IsOpen t)
    {Φ : E × F → G} {N : ℕ∞ω} (hΦ : ContDiffOn ℝ N Φ (s ×ˢ t))
    {j : ℕ} (hj : (j : ℕ∞ω) ≤ N) :
    ContinuousOn (fun xy : E × F => iteratedFDeriv ℝ j (fun x => Φ (x, xy.2)) xy.1) (s ×ˢ t) := by
  let inl1 := ContinuousLinearMap.inl ℝ E F
  let Ψ : ContinuousMultilinearMap ℝ (fun _ : Fin j => E × F) G →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j => E) G :=
    ContinuousMultilinearMap.compContinuousLinearMapL (F := G) (fun _ : Fin j => inl1)
  have h1 : ContinuousOn (fun xy : E × F => Ψ (iteratedFDeriv ℝ j Φ xy)) (s ×ˢ t) :=
    Ψ.continuous.comp_continuousOn ((hΦ.continuousOn_iteratedFDerivWithin (m := j) hj
      (hs.prod ht).uniqueDiffOn).congr fun xy hxy =>
      (iteratedFDerivWithin_of_isOpen j (hs.prod ht) hxy).symm)
  exact h1.congr fun xy hxy => by
    dsimp only
    simpa [inl1, Ψ] using iteratedFDeriv_comp_add_clm_of_open (hs.prod ht) hΦ
      ((0 : E), xy.2) inl1 (x := xy.1) (by simpa [inl1] using hxy) hj

/-! ### Auxiliary Rescaled Composition and Product Lemmas for §S8 -/

private lemma norm_iteratedFDeriv_comp_unit_scale_vec {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {s : Set E} {u : Set F} {x : E} {n : ℕ} {N : ℕ∞ω}
    (hs : IsOpen s) (hu : IsOpen u) (hst : Set.MapsTo f s u) (hx : x ∈ s)
    (hg : ContDiffOn ℝ N g u) (hf : ContDiffOn ℝ N f s) (hn : (n : ℕ∞ω) ≤ N)
    {t C D : ℝ} (ht : 0 < t) (hD_ge : 1 ≤ D)
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D * t ^ (-(i : ℝ))) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ (n.factorial : ℝ) * C * D ^ n * t ^ (-(n : ℝ)) := by
  have hmain := norm_iteratedFDerivWithin_comp_le hg hf hn hu.uniqueDiffOn hs.uniqueDiffOn
    hst hx (C := C) (D := D * t⁻¹)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hu (hst hx)]; exact hC i hi)
    (fun i hi1 hin => by
      rw [iteratedFDerivWithin_of_isOpen i hs hx, mul_pow, inv_pow, ← Real.rpow_natCast t i, ← Real.rpow_neg ht.le]
      exact (hD i hi1 hin).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hD_ge (by omega)) (by positivity)))
  rw [iteratedFDerivWithin_of_isOpen n hs hx] at hmain
  exact hmain.trans_eq (by rw [mul_pow, inv_pow, ← Real.rpow_natCast t n, ← Real.rpow_neg ht.le]; ring)

private lemma norm_iteratedFDeriv_prodMk_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {x : E} {n : ℕ} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun y => (f y, g y)) x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n g x‖ := by
  let inl := ContinuousLinearMap.inl ℝ F G
  let inr := ContinuousLinearMap.inr ℝ F G
  have hinl : ‖inl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [inl, Prod.norm_def]
  have hinr : ‖inr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [inr, Prod.norm_def]
  have heq : (fun y => (f y, g y)) = (⇑inl ∘ f) + (⇑inr ∘ g) := funext fun y => by simp [inl, inr]
  rw [heq, iteratedFDeriv_add_apply (inl.contDiff.contDiffAt.comp x hf) (inr.contDiff.contDiffAt.comp x hg),
    inl.iteratedFDeriv_comp_left hf (i := n) le_rfl, inr.iteratedFDeriv_comp_left hg (i := n) le_rfl]
  have h1 := (inl.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ n f x)).trans
    ((mul_le_mul_of_nonneg_right hinl (norm_nonneg (iteratedFDeriv ℝ n f x))).trans_eq (one_mul _))
  have h2 := (inr.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ n g x)).trans
    ((mul_le_mul_of_nonneg_right hinr (norm_nonneg (iteratedFDeriv ℝ n g x))).trans_eq (one_mul _))
  linarith [norm_add_le (inl.compContinuousMultilinearMap (iteratedFDeriv ℝ n f x))
    (inr.compContinuousMultilinearMap (iteratedFDeriv ℝ n g x))]

lemma unitize_iteratedFDeriv_bound (d k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {R : ℝ} {x : Amb d}, 0 < R → ‖x - R • z0 d‖ ≤ R / 4 →
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (unitize (d := d)) x‖ ≤ C * R ^ (-(j : ℝ)) := by
  have hsub : Metric.closedBall (z0 d) (1 / 4) ⊆ {y : Amb d | y ≠ 0} := fun y hy => by
    have : ‖y - z0 d‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    intro h0; rw [h0, zero_sub, norm_neg, z0_norm] at this; linarith
  have hex : ∀ j : ℕ, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ y ∈ Metric.closedBall (z0 d) (1 / 4),
      ‖iteratedFDeriv ℝ j (unitize (d := d)) y‖ ≤ Mj := fun j => by
    have hcont : ContinuousOn (fun y => ‖iteratedFDeriv ℝ j (unitize (d := d)) y‖) (Metric.closedBall (z0 d) (1 / 4)) :=
      ((unitize_contDiffOn.continuousOn_iteratedFDerivWithin (m := j) (by simp) isOpen_ne.uniqueDiffOn).mono hsub).norm.congr
        fun y hy => by dsimp only; rw [iteratedFDerivWithin_of_isOpen j isOpen_ne (hsub hy)]
    obtain ⟨y0, _, hy0⟩ := (isCompact_closedBall (z0 d) (1 / 4)).exists_isMaxOn ⟨z0 d, Metric.mem_closedBall_self (by norm_num)⟩ hcont
    exact ⟨‖iteratedFDeriv ℝ j (unitize (d := d)) y0‖, norm_nonneg _, fun y hy => hy0 hy⟩
  choose M hM_nn hM using hex
  set C : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), M i
  refine ⟨C, by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (k + 1)) => hM_nn i)], fun {R x} hR hx j hj => ?_⟩
  have hmem : R⁻¹ • x ∈ Metric.closedBall (z0 d) (1 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show R⁻¹ • x - z0 d = R⁻¹ • (x - R • z0 d) by rw [smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_le_iff₀ hR]; linarith
  have hsc : unitize (d := d) = unitize ∘ (R⁻¹ • ContinuousLinearMap.id ℝ (Amb d)) :=
    funext fun y => (unitize_smul_pos (inv_pos.mpr hR) y).symm
  rw [hsc]
  have hL_n : ‖R⁻¹ • ContinuousLinearMap.id ℝ (Amb d)‖ ≤ R⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Amb d); nlinarith [inv_pos.mpr hR]
  have hcomp := norm_iteratedFDeriv_comp_clm_le_of_open isOpen_ne unitize_contDiffOn
    (R⁻¹ • ContinuousLinearMap.id ℝ (Amb d)) hL_n (x := x) (hsub hmem) (k := j) (by simp)
  have hMj : M j ≤ C := by
    have := Finset.single_le_sum (fun i _ => hM_nn i) (Finset.mem_range.mpr (by omega) : j ∈ Finset.range (k + 1)); dsimp only [C]; linarith
  rw [show (R⁻¹) ^ j = R ^ (-(j : ℝ)) by rw [Real.rpow_neg hR.le, Real.rpow_natCast, inv_pow]] at hcomp
  exact hcomp.trans (mul_le_mul_of_nonneg_right ((hM j _ hmem).trans hMj) (by positivity))


private noncomputable def eaPhiStd (d : ℕ) (pv : Amb d × Ed d) : Amb d :=
  α_ea d (‖pv.2‖ ^ 2) • pv.1 + β_ea d (‖pv.2‖ ^ 2) • smoothFrame (z0 d) (U0 d) pv.1 pv.2

private lemma eaPhiStd_contDiffOn {d : ℕ} (hd : 2 ≤ d) :
    ContDiffOn ℝ ∞ (eaPhiStd d) (Metric.ball (z0 d) (c_ea' d / 4) ×ˢ Metric.ball (0 : Ed d) (c_ea' d / 2)) := by
  have hc'_le := c_ea'_le_eighth d hd
  set S_ea : Set (Amb d × Ed d) := Metric.ball (z0 d) (c_ea' d / 4) ×ˢ Metric.ball (0 : Ed d) (c_ea' d / 2)
  have hnsq_maps : Set.MapsTo (fun pv : Amb d × Ed d => ‖pv.2‖ ^ 2) S_ea (Set.Ioo (-δ_ea d) (δ_ea d)) := fun pv hpv => by
    have hv : ‖pv.2‖ < c_ea' d / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hpv.2
    have hsq : (c_ea' d) ^ 2 = δ_ea d / 16 := by simp only [c_ea', c_ea, div_pow, Real.sq_sqrt (delta_ea_pos d hd).le]; ring
    exact ⟨by linarith [delta_ea_pos d hd, sq_nonneg ‖pv.2‖], by nlinarith [norm_nonneg pv.2, delta_ea_pos d hd]⟩
  have hF_cd : ContDiffOn ℝ ∞ (fun pv : Amb d × Ed d => smoothFrame (z0 d) (U0 d) pv.1) S_ea :=
    (smoothFrame_contDiffOn (z0_norm d) (U0 d)).comp contDiffOn_fst fun pv hpv => by
      have : ‖pv.1 - z0 d‖ < c_ea' d / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hpv.1
      show ‖pv.1 - z0 d‖ < 1; linarith
  exact (((alpha_ea_contDiffOn d hd).comp ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffOn hnsq_maps).smul contDiffOn_fst).add
    (((beta_ea_contDiffOn d hd).comp ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffOn hnsq_maps).smul (hF_cd.clm_apply contDiffOn_snd))

private lemma ballAvgOp_std_constants {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ C_ea_raw B_K : ℝ, 1 ≤ C_ea_raw ∧ 1 ≤ B_K ∧
      (∀ i ≤ m, ∀ pv ∈ Metric.closedBall (z0 d) (3 * c_ea' d / 16) ×ˢ Metric.closedBall (0 : Ed d) (c_ea' d / 4),
        ‖iteratedFDeriv ℝ i (fun p => eaPhiStd d (p, pv.2)) pv.1‖ ≤ C_ea_raw) ∧
      (∀ a b : Fin (d + 1), ∀ i ≤ max m 1,
        ∀ pq ∈ Metric.closedBall (z0 d) (3 * c_ea' d / 16) ×ˢ Metric.closedBall (z0 d) (3 * c_ea' d / 16),
          ‖iteratedFDeriv ℝ i (opAStdSmooth d (stdBasisMat d a b)) pq‖ ≤ B_K) := by
  have hc'_pos := c_ea'_pos d hd
  set K_ea : Set (Amb d × Ed d) := Metric.closedBall (z0 d) (3 * c_ea' d / 16) ×ˢ Metric.closedBall (0 : Ed d) (c_ea' d / 4)
  have hK_ea_sub : K_ea ⊆ Metric.ball (z0 d) (c_ea' d / 4) ×ˢ Metric.ball (0 : Ed d) (c_ea' d / 2) :=
    Set.prod_mono (Metric.closedBall_subset_ball (by linarith)) (Metric.closedBall_subset_ball (by linarith))
  have hex_ea : ∀ j : ℕ, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ pv ∈ K_ea, ‖iteratedFDeriv ℝ j (fun p => eaPhiStd d (p, pv.2)) pv.1‖ ≤ Mj := fun j => by
    have hcont : ContinuousOn (fun pv : Amb d × Ed d => ‖iteratedFDeriv ℝ j (fun p => eaPhiStd d (p, pv.2)) pv.1‖) K_ea :=
      ((continuousOn_partial_fst_iteratedFDeriv Metric.isOpen_ball Metric.isOpen_ball (eaPhiStd_contDiffOn hd) (j := j) (by simp)).mono hK_ea_sub).norm
    obtain ⟨pv0, _, hpv0⟩ := ((isCompact_closedBall (z0 d) (3 * c_ea' d / 16)).prod (isCompact_closedBall (0 : Ed d) (c_ea' d / 4))).exists_isMaxOn
      ⟨(z0 d, 0), Metric.mem_closedBall_self (by positivity), Metric.mem_closedBall_self (by positivity)⟩ hcont
    exact ⟨‖iteratedFDeriv ℝ j (fun p => eaPhiStd d (p, pv0.2)) pv0.1‖, norm_nonneg _, fun pv hpv => hpv0 hpv⟩
  choose M_ea hMea_nn hMea using hex_ea
  set C_ea_raw : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), M_ea i
  have hCea_ge1 : 1 ≤ C_ea_raw := by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (m + 1)) => hMea_nn i)]
  set K_std : Set (Amb d × Amb d) := Metric.closedBall (z0 d) (3 * c_ea' d / 16) ×ˢ Metric.closedBall (z0 d) (3 * c_ea' d / 16)
  have hK_std_sub : K_std ⊆ Metric.ball (z0 d) (c_ea' d / 4) ×ˢ Metric.ball (z0 d) (c_ea' d / 4) :=
    Set.prod_mono (Metric.closedBall_subset_ball (by linarith)) (Metric.closedBall_subset_ball (by linarith))
  have hex_K : ∀ (a b : Fin (d + 1)) (j : ℕ), ∃ Mj : ℝ, 0 ≤ Mj ∧
      ∀ pq ∈ K_std, ‖iteratedFDeriv ℝ j (opAStdSmooth d (stdBasisMat d a b)) pq‖ ≤ Mj := fun a b j => by
    have hcont : ContinuousOn (fun pq => ‖iteratedFDeriv ℝ j (opAStdSmooth d (stdBasisMat d a b)) pq‖) K_std :=
      (((opAStdSmooth_contDiffOn d hd (stdBasisMat d a b)).continuousOn_iteratedFDerivWithin (m := j) (by simp)
        (Metric.isOpen_ball.prod Metric.isOpen_ball).uniqueDiffOn).mono hK_std_sub).norm.congr fun pq hpq => by
          dsimp only; rw [iteratedFDerivWithin_of_isOpen j (Metric.isOpen_ball.prod Metric.isOpen_ball) (hK_std_sub hpq)]
    obtain ⟨pq0, _, hpq0⟩ := ((isCompact_closedBall (z0 d) (3 * c_ea' d / 16)).prod
      (isCompact_closedBall (z0 d) (3 * c_ea' d / 16))).exists_isMaxOn
      ⟨(z0 d, z0 d), Metric.mem_closedBall_self (by positivity), Metric.mem_closedBall_self (by positivity)⟩ hcont
    exact ⟨‖iteratedFDeriv ℝ j (opAStdSmooth d (stdBasisMat d a b)) pq0‖, norm_nonneg _, fun pq hpq => hpq0 hpq⟩
  choose M_K hMK_nn hMK using hex_K
  set B_K : ℝ := 1 + ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), ∑ i ∈ Finset.range (max m 1 + 1), M_K a b i
  have hBK_ge1 : 1 ≤ B_K := by
    have hnn : 0 ≤ ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), ∑ i ∈ Finset.range (max m 1 + 1), M_K a b i :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun i _ => hMK_nn a b i
    linarith
  refine ⟨C_ea_raw, B_K, hCea_ge1, hBK_ge1, fun i hi pv hpv => (hMea i pv hpv).trans ?_,
    fun a b i hi pq hpq => (hMK a b i pq hpq).trans ?_⟩
  · have := Finset.single_le_sum (fun l' _ => hMea_nn l') (Finset.mem_range.mpr (by omega) : i ∈ Finset.range (m + 1))
    dsimp only [C_ea_raw]; linarith
  · have h1 : M_K a b i ≤ ∑ l ∈ Finset.range (max m 1 + 1), M_K a b l :=
      Finset.single_le_sum (fun l _ => hMK_nn a b l) (Finset.mem_range.mpr (by omega))
    have h2 : (∑ l ∈ Finset.range (max m 1 + 1), M_K a b l) ≤
        ∑ b' : Fin (d + 1), ∑ l ∈ Finset.range (max m 1 + 1), M_K a b' l :=
      Finset.single_le_sum (fun b' _ => Finset.sum_nonneg fun l _ => hMK_nn a b' l) (Finset.mem_univ b)
    have h3 : (∑ b' : Fin (d + 1), ∑ l ∈ Finset.range (max m 1 + 1), M_K a b' l) ≤
        ∑ a' : Fin (d + 1), ∑ b' : Fin (d + 1), ∑ l ∈ Finset.range (max m 1 + 1), M_K a' b' l :=
      Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun l _ => hMK_nn a' b' l) (Finset.mem_univ a)
    dsimp only [B_K]; linarith

private lemma ballAvgOp_std_G_bounds {d : ℕ} (hd : 2 ≤ d) (m : ℕ)
    {Cu C_ea_raw B_K : ℝ} (hCu1 : 1 ≤ Cu) (hCea1 : 1 ≤ C_ea_raw) (hBK1 : 1 ≤ B_K)
    (hu_bd : ∀ {R : ℝ} {x : Amb d}, 0 < R → ‖x - R • z0 d‖ ≤ R / 4 → ∀ j ≤ m, ‖iteratedFDeriv ℝ j (unitize (d := d)) x‖ ≤ Cu * R ^ (-(j : ℝ)))
    (hMea : ∀ i ≤ m, ∀ pv ∈ Metric.closedBall (z0 d) (3 * c_ea' d / 16) ×ˢ Metric.closedBall (0 : Ed d) (c_ea' d / 4),
      ‖iteratedFDeriv ℝ i (fun p => eaPhiStd d (p, pv.2)) pv.1‖ ≤ C_ea_raw)
    (hMK : ∀ a b : Fin (d + 1), ∀ i ≤ max m 1,
      ∀ pq ∈ Metric.closedBall (z0 d) (3 * c_ea' d / 16) ×ˢ Metric.closedBall (z0 d) (3 * c_ea' d / 16),
        ‖iteratedFDeriv ℝ i (opAStdSmooth d (stdBasisMat d a b)) pq‖ ≤ B_K)
    {R T W B : ℝ} {A : Amb d → (Amb d →L[ℝ] Amb d)}
    (hR : 0 < R) (hW1 : 1 ≤ W) (hWT : 4 * W ≤ T) (hTR : T ≤ c_geom d * R) (hB : 0 ≤ B)
    (hA_cd : ContDiff ℝ ((m : ℕ) : ℕ∞) A)
    (hA_bd : ∀ j ≤ m, ∀ y : Amb d, ‖iteratedFDeriv ℝ j A y‖ ≤ B * T ^ (-(j : ℝ))) :
    let C_q : ℝ := (m.factorial : ℝ) * C_ea_raw * Cu ^ m
    let C_G : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2 * ((2 ^ m : ℝ) * ((m.factorial : ℝ) * C_q ^ m) * ((m.factorial : ℝ) * B_K * (Cu + C_q) ^ m))
    let Ω : Set (Amb d) := Metric.ball (R • z0 d) (5 * T)
    let G_raw : Amb d × Ed d → (Amb d →L[ℝ] Amb d) := fun yu =>
      ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
        ⟪A (R • eaPhiStd d (unitize yu.1, R⁻¹ • yu.2)) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ •
          opAStdSmooth d (stdBasisMat d a b) (unitize yu.1, eaPhiStd d (unitize yu.1, R⁻¹ • yu.2))
    ContDiffOn ℝ ((m : ℕ) : ℕ∞) G_raw (Ω ×ˢ Metric.ball (0 : Ed d) W) ∧
    (∀ y ∈ Ω, y ≠ 0 ∧ unitize y ∈ Metric.closedBall (z0 d) (3 * c_ea' d / 16)) ∧
    (∀ y ∈ Ω, ∀ u ∈ Metric.ball (0 : Ed d) W,
      let q := eaPhiStd d (unitize y, R⁻¹ • u)
      q = eaChartCLM d (unitize y) (smoothFrame (z0 d) (U0 d) (unitize y)) 1 (R⁻¹ • u) ∧
      ‖q‖ = 1 ∧ ‖q - unitize y‖ ≤ 2 * (W / R) ∧ q ∈ Metric.closedBall (z0 d) (3 * c_ea' d / 16) ∧
      G_raw (y, u) = opA d (unitize y) q (A (R • q))) ∧
    (∀ u ∈ Metric.ball (0 : Ed d) W, ∀ y ∈ Ω, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (fun z => G_raw (z, u)) y‖ ≤ (C_G * B) * T ^ (-(j : ℝ))) := by
  classical
  have hc'_pos := c_ea'_pos d hd
  have hc'_le := c_ea'_le_eighth d hd
  have hW_pos : 0 < W := by linarith
  have hT_pos : 0 < T := by linarith
  have hTR1 : T ≤ R := by unfold c_geom at hTR; nlinarith
  have h5T_R4 : 5 * T ≤ R / 4 := by unfold c_geom at hTR; nlinarith
  set C_q : ℝ := (m.factorial : ℝ) * C_ea_raw * Cu ^ m
  have hCq_ge1 : 1 ≤ C_q := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos m) hCea1) (one_le_pow₀ hCu1)
  set C_G : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2 * ((2 ^ m : ℝ) * ((m.factorial : ℝ) * C_q ^ m) * ((m.factorial : ℝ) * B_K * (Cu + C_q) ^ m))
  set Ω : Set (Amb d) := Metric.ball (R • z0 d) (5 * T)
  set D_std : Set (Amb d × Amb d) := Metric.ball (z0 d) (c_ea' d / 4) ×ˢ Metric.ball (z0 d) (c_ea' d / 4)
  have hΩ_ne : ∀ y ∈ Ω, y ≠ 0 := fun y hy => by
    have h1 : ‖y - R • z0 d‖ < 5 * T := by simpa [Ω, Metric.mem_ball, dist_eq_norm] using hy
    intro h0; rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hR, z0_norm, mul_one] at h1; linarith
  have hΩ_u_cb : ∀ y ∈ Ω, unitize y ∈ Metric.closedBall (z0 d) (3 * c_ea' d / 16) := fun y hy => by
    have h1 : ‖y - R • z0 d‖ < 5 * T := by simpa [Ω, Metric.mem_ball, dist_eq_norm] using hy
    rw [Metric.mem_closedBall, dist_eq_norm, ← unitize_smul_pos (inv_pos.mpr hR) y]
    have h2 : ‖R⁻¹ • y - z0 d‖ < 5 * T / R := by
      rw [show R⁻¹ • y - z0 d = R⁻¹ • (y - R • z0 d) by rw [smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_div_iff_of_pos_right hR]; exact h1
    have h3 := unitize_sub_norm_le (z0_norm d) (smul_ne_zero (inv_ne_zero hR.ne') (hΩ_ne y hy))
    have h5T_c : 10 * T ≤ (3 * c_ea' d / 16) * R := by unfold c_geom at hTR; linarith
    have : 2 * (5 * T / R) ≤ 3 * c_ea' d / 16 := by rw [← mul_div_assoc, div_le_iff₀ hR]; linarith
    linarith
  have hBW_v : ∀ u ∈ Metric.ball (0 : Ed d) W, ‖R⁻¹ • u‖ < c_ea' d / 256 := fun u hu => by
    have huW : ‖u‖ < W := by simpa [Metric.mem_ball, dist_zero_right] using hu
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_iff₀ hR]
    unfold c_geom at hTR; linarith
  have hq_props : ∀ y ∈ Ω, ∀ u ∈ Metric.ball (0 : Ed d) W,
      let q := eaPhiStd d (unitize y, R⁻¹ • u)
      q = eaChartCLM d (unitize y) (smoothFrame (z0 d) (U0 d) (unitize y)) 1 (R⁻¹ • u) ∧
      ‖q‖ = 1 ∧ ‖q - unitize y‖ ≤ 2 * (W / R) ∧ q ∈ Metric.closedBall (z0 d) (3 * c_ea' d / 16) := fun y hy u hu => by
    have hup := hΩ_u_cb y hy
    have hup_lt1 : ‖unitize y - z0 d‖ < 1 := by
      have : ‖unitize y - z0 d‖ ≤ 3 * c_ea' d / 16 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hup
      linarith
    have hu1 : ‖unitize y‖ = 1 := unitize_norm (hΩ_ne y hy)
    let FLI := smoothFrameLI (z0_norm d) (U0_orth_z0 d) hup_lt1
    have hFLI_o : ∀ w, ⟪FLI w, unitize y⟫_ℝ = 0 := fun w => by
      change ⟪smoothFrame (z0 d) (U0 d) (unitize y) w, unitize y⟫_ℝ = 0
      simpa [unitize_of_norm_one hu1] using smoothFrame_ortho (z0_norm d) (U0_orth_z0 d) hup_lt1 w
    have hv_lt : ‖R⁻¹ • u‖ < c_ea' d / 256 := hBW_v u hu
    have hv_lt_c : ‖R⁻¹ • u‖ ≤ c_ea d * 1 := by unfold c_ea' at hv_lt; linarith [c_ea_pos d hd]
    have hq_eq_chart : eaPhiStd d (unitize y, R⁻¹ • u) = eaChart d (unitize y) FLI 1 (R⁻¹ • u) := by
      simp [eaPhiStd, eaChart, FLI, smoothFrameLI]
    have hqn : ‖eaPhiStd d (unitize y, R⁻¹ • u)‖ = 1 := by
      rw [hq_eq_chart]; exact eaChart_norm d hd hu1 hFLI_o one_pos
        (by unfold c_ea at hv_lt_c; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)])
    have hbil := (eaChart_bilipschitz d hd hu1 hFLI_o one_pos
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hv_lt_c)
      (Metric.mem_closedBall_self (by linarith [c_ea_pos d hd]))).2
    rw [sub_zero, eaChart_zero d hd, one_smul, ← hq_eq_chart] at hbil
    have hq_dist : ‖eaPhiStd d (unitize y, R⁻¹ • u) - unitize y‖ ≤ 2 * (W / R) := by
      have huW : ‖u‖ < W := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hvn : ‖R⁻¹ • u‖ ≤ W / R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right huW.le hR.le
      linarith
    have hq_cb : eaPhiStd d (unitize y, R⁻¹ • u) ∈ Metric.closedBall (z0 d) (3 * c_ea' d / 16) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have htri : ‖eaPhiStd d (unitize y, R⁻¹ • u) - z0 d‖ ≤ ‖eaPhiStd d (unitize y, R⁻¹ • u) - unitize y‖ + ‖unitize y - z0 d‖ := by
        have := norm_add_le (eaPhiStd d (unitize y, R⁻¹ • u) - unitize y) (unitize y - z0 d); simpa [sub_add_sub_cancel] using this
      have hy_d : ‖unitize y - z0 d‖ ≤ 5 * c_ea' d / 32 := by
        rw [← unitize_smul_pos (inv_pos.mpr hR) y]
        have h1 : ‖y - R • z0 d‖ < 5 * T := by simpa [Ω, Metric.mem_ball, dist_eq_norm] using hy
        have h2 : ‖R⁻¹ • y - z0 d‖ < 5 * T / R := by
          rw [show R⁻¹ • y - z0 d = R⁻¹ • (y - R • z0 d) by rw [smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul],
            norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_div_iff_of_pos_right hR]; exact h1
        have h3 := unitize_sub_norm_le (z0_norm d) (smul_ne_zero (inv_ne_zero hR.ne') (hΩ_ne y hy))
        have h4 : 2 * (5 * T / R) ≤ 5 * c_ea' d / 32 := by rw [← mul_div_assoc, div_le_iff₀ hR]; unfold c_geom at hTR; linarith
        linarith
      have h5 : 2 * (W / R) ≤ c_ea' d / 128 := by rw [← mul_div_assoc, div_le_iff₀ hR]; unfold c_geom at hTR; linarith
      linarith
    exact ⟨by simp [eaPhiStd, eaChartCLM], hqn, hq_dist, hq_cb⟩
  have hΦ_cd := eaPhiStd_contDiffOn hd
  have hG_joint : ContDiffOn ℝ ((m : ℕ) : ℕ∞)
      (fun yu : Amb d × Ed d => ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
        ⟪A (R • eaPhiStd d (unitize yu.1, R⁻¹ • yu.2)) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ •
          opAStdSmooth d (stdBasisMat d a b) (unitize yu.1, eaPhiStd d (unitize yu.1, R⁻¹ • yu.2)))
      (Ω ×ˢ Metric.ball (0 : Ed d) W) := by
    have hu_j : ContDiffOn ℝ ∞ (fun yu : Amb d × Ed d => unitize yu.1) (Ω ×ˢ Metric.ball (0 : Ed d) W) :=
      unitize_contDiffOn.comp contDiffOn_fst fun yu hyu => hΩ_ne yu.1 hyu.1
    have hq_j : ContDiffOn ℝ ∞ (fun yu : Amb d × Ed d => eaPhiStd d (unitize yu.1, R⁻¹ • yu.2)) (Ω ×ˢ Metric.ball (0 : Ed d) W) :=
      hΦ_cd.comp (hu_j.prodMk (contDiffOn_snd.const_smul R⁻¹)) fun yu hyu =>
        ⟨Metric.closedBall_subset_ball (by linarith) (hΩ_u_cb yu.1 hyu.1),
         by rw [Metric.mem_ball, dist_zero_right]; linarith [hBW_v yu.2 hyu.2]⟩
    have hA_j : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun yu : Amb d × Ed d => A (R • eaPhiStd d (unitize yu.1, R⁻¹ • yu.2))) (Ω ×ˢ Metric.ball (0 : Ed d) W) :=
      hA_cd.contDiffOn.comp ((hq_j.const_smul R).of_le (by exact_mod_cast le_top)) (Set.mapsTo_univ _ _)
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
    have hcoeff : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun yu : Amb d × Ed d =>
        ⟪A (R • eaPhiStd d (unitize yu.1, R⁻¹ • yu.2)) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ)
        (Ω ×ˢ Metric.ball (0 : Ed d) W) :=
      (hA_j.clm_apply contDiffOn_const).inner ℝ contDiffOn_const
    have hK_j : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun yu : Amb d × Ed d =>
        opAStdSmooth d (stdBasisMat d a b) (unitize yu.1, eaPhiStd d (unitize yu.1, R⁻¹ • yu.2)))
        (Ω ×ˢ Metric.ball (0 : Ed d) W) :=
      ((opAStdSmooth_contDiffOn d hd (stdBasisMat d a b)).of_le (by exact_mod_cast le_top)).comp
        ((hu_j.prodMk hq_j).of_le (by exact_mod_cast le_top)) fun yu hyu =>
          ⟨Metric.closedBall_subset_ball (by linarith) (hΩ_u_cb yu.1 hyu.1),
           Metric.closedBall_subset_ball (by linarith) (hq_props yu.1 hyu.1 yu.2 hyu.2).2.2.2⟩
    exact hcoeff.smul hK_j
  refine ⟨hG_joint, fun y hy => ⟨hΩ_ne y hy, hΩ_u_cb y hy⟩, fun y hy u hu => ?_, fun u hu y hy j hj => ?_⟩
  · obtain ⟨hq_eq, hqn, hqd, hq_cb⟩ := hq_props y hy u hu
    have hp_lt : ‖unitize y - z0 d‖ < c_ea' d / 4 := by
      have : ‖unitize y - z0 d‖ ≤ 3 * c_ea' d / 16 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hΩ_u_cb y hy
      linarith
    have hq_lt : ‖eaPhiStd d (unitize y, R⁻¹ • u) - z0 d‖ < c_ea' d / 4 := by
      have : ‖eaPhiStd d (unitize y, R⁻¹ • u) - z0 d‖ ≤ 3 * c_ea' d / 16 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq_cb
      linarith
    exact ⟨hq_eq, hqn, hqd, hq_cb, (opA_eq_sum_stdBasisMat d hd hqn hp_lt hq_lt _).symm⟩
  · have hy_le : ‖y - R • z0 d‖ ≤ R / 4 :=
      ((by simpa [Ω, Metric.mem_ball, dist_eq_norm] using hy : ‖y - R • z0 d‖ < 5 * T).le).trans h5T_R4
    have hu_cd : ContDiffOn ℝ ∞ (unitize (d := d)) Ω := unitize_contDiffOn.mono hΩ_ne
    have hΦp_cd : ContDiffOn ℝ ∞ (fun p => eaPhiStd d (p, R⁻¹ • u)) (Metric.ball (z0 d) (c_ea' d / 4)) :=
      contDiffOn_partial_fst hΦ_cd (by rw [Metric.mem_ball, dist_zero_right]; linarith [hBW_v u hu])
    have hmaps_u : Set.MapsTo (unitize (d := d)) Ω (Metric.ball (z0 d) (c_ea' d / 4)) := fun z hz =>
      Metric.closedBall_subset_ball (by linarith) (hΩ_u_cb z hz)
    have hq_cd : ContDiffOn ℝ ∞ (fun z => eaPhiStd d (unitize z, R⁻¹ • u)) Ω := hΦp_cd.comp hu_cd hmaps_u
    have hq_bd : ∀ r, 1 ≤ r → r ≤ m → ‖iteratedFDeriv ℝ r (fun z => eaPhiStd d (unitize z, R⁻¹ • u)) y‖ ≤ C_q * R ^ (-(r : ℝ)) := fun r hr1 hrm => by
      have hcomp := norm_iteratedFDeriv_comp_unit_scale_vec Metric.isOpen_ball Metric.isOpen_ball hmaps_u hy
        hΦp_cd hu_cd (n := r) (by simp) hR hCu1 (C := C_ea_raw)
        (fun l hl => hMea l (by omega) (unitize y, R⁻¹ • u) ⟨hΩ_u_cb y hy,
          by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hBW_v u hu]⟩)
        (fun l _ hlr => hu_bd hR hy_le l (by omega))
      refine hcomp.trans ?_
      have hfac : (r.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hrm
      have hpow : Cu ^ r ≤ Cu ^ m := pow_le_pow_right₀ hCu1 hrm
      dsimp only [C_q]; gcongr
    have hAq_cd : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun z => A (R • eaPhiStd d (unitize z, R⁻¹ • u))) Ω :=
      hA_cd.contDiffOn.comp ((hq_cd.const_smul R).of_le (by exact_mod_cast le_top)) (Set.mapsTo_univ _ _)
    have hAq_bd : ∀ r ≤ m, ‖iteratedFDeriv ℝ r (fun z => A (R • eaPhiStd d (unitize z, R⁻¹ • u))) y‖ ≤
        ((m.factorial : ℝ) * B * C_q ^ m) * T ^ (-(r : ℝ)) := fun r hr => by
      have hcomp := norm_iteratedFDeriv_comp_rescaled (g := A) (f := fun z => R • eaPhiStd d (unitize z, R⁻¹ • u))
        Metric.isOpen_ball isOpen_univ (Set.mapsTo_univ _ _) hy hA_cd.contDiffOn
        ((hq_cd.const_smul R).of_le (by exact_mod_cast le_top)) (by exact_mod_cast hr) hT_pos hB hCq_ge1
        (fun l hl => hA_bd l (by omega) _) (fun l hl1 hlr => by
          rw [iteratedFDeriv_const_smul_apply' (i := l) (a := R) (x := y)
            ((hq_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le (by simp)),
            norm_smul, Real.norm_eq_abs, abs_of_pos hR]
          have h1 := hq_bd l hl1 (by omega)
          have hRpow : R * R ^ (-(l : ℝ)) = R ^ (1 - (l : ℝ)) := by
            rw [Real.rpow_sub hR, Real.rpow_one, Real.rpow_neg hR.le, div_eq_mul_inv]
          have hRT : R ^ (1 - (l : ℝ)) ≤ T ^ (1 - (l : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hT_pos hTR1 (sub_nonpos.mpr (by exact_mod_cast hl1))
          calc R * ‖iteratedFDeriv ℝ l (fun z => eaPhiStd d (unitize z, R⁻¹ • u)) y‖
              ≤ R * (C_q * R ^ (-(l : ℝ))) := mul_le_mul_of_nonneg_left h1 hR.le
            _ = C_q * R ^ (1 - (l : ℝ)) := by rw [← hRpow]; ring
            _ ≤ C_q * T ^ (1 - (l : ℝ)) := mul_le_mul_of_nonneg_left hRT (by linarith))
      refine hcomp.trans ?_
      have hfac : (r.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hr
      have hpow : C_q ^ r ≤ C_q ^ m := pow_le_pow_right₀ hCq_ge1 hr
      gcongr
    have hterm_bd : ∀ a b : Fin (d + 1),
        ‖iteratedFDeriv ℝ j (fun z =>
          ⟪A (R • eaPhiStd d (unitize z, R⁻¹ • u)) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ •
            opAStdSmooth d (stdBasisMat d a b) (unitize z, eaPhiStd d (unitize z, R⁻¹ • u))) y‖ ≤
        ((2 ^ m : ℝ) * ((m.factorial : ℝ) * B * C_q ^ m) * ((m.factorial : ℝ) * B_K * (Cu + C_q) ^ m)) * T ^ (-(j : ℝ)) := fun a b => by
      let φab : (Amb d →L[ℝ] Amb d) →L[ℝ] ℝ :=
        (innerSL ℝ (EuclideanSpace.single a (1 : ℝ))).comp (ContinuousLinearMap.apply ℝ (Amb d) (EuclideanSpace.single b (1 : ℝ)))
      have hφ_n : ‖φab‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
        rw [one_mul]; change |⟪EuclideanSpace.single a (1 : ℝ), L (EuclideanSpace.single b (1 : ℝ))⟫_ℝ| ≤ ‖L‖
        have h1 : ‖(EuclideanSpace.single a (1 : ℝ) : Amb d)‖ = 1 := by simp
        have h2 : ‖(EuclideanSpace.single b (1 : ℝ) : Amb d)‖ = 1 := by simp
        exact (abs_real_inner_le_norm _ _).trans (by rw [h1, one_mul]; exact (L.le_opNorm _).trans (by rw [h2, mul_one]))
      have hcoeff_cd : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun z =>
          ⟪A (R • eaPhiStd d (unitize z, R⁻¹ • u)) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ) Ω :=
        (hAq_cd.clm_apply contDiffOn_const).inner ℝ contDiffOn_const
      have hcoeff_bd : ∀ r ≤ m, ‖iteratedFDeriv ℝ r (fun z =>
          ⟪A (R • eaPhiStd d (unitize z, R⁻¹ • u)) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ) y‖ ≤
          ((m.factorial : ℝ) * B * C_q ^ m) * T ^ (-(r : ℝ)) := fun r hr => by
        have heq : (fun z => ⟪A (R • eaPhiStd d (unitize z, R⁻¹ • u)) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ) =
            ⇑φab ∘ fun z => A (R • eaPhiStd d (unitize z, R⁻¹ • u)) := funext fun z => by
          dsimp only [φab, Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply]
          exact real_inner_comm _ _
        rw [heq, φab.iteratedFDeriv_comp_left (hAq_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)) (i := r) (by exact_mod_cast hr)]
        exact (φab.norm_compContinuousMultilinearMap_le _).trans
          ((mul_le_mul hφ_n (hAq_bd r hr) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hK_cd : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun z =>
          opAStdSmooth d (stdBasisMat d a b) (unitize z, eaPhiStd d (unitize z, R⁻¹ • u))) Ω :=
        ((opAStdSmooth_contDiffOn d hd (stdBasisMat d a b)).of_le (by exact_mod_cast le_top)).comp
          ((hu_cd.prodMk hq_cd).of_le (by exact_mod_cast le_top)) fun z hz =>
            ⟨Metric.closedBall_subset_ball (by linarith) (hΩ_u_cb z hz),
             Metric.closedBall_subset_ball (by linarith) (hq_props z hz u hu).2.2.2⟩
      have hK_bd : ∀ r ≤ m, ‖iteratedFDeriv ℝ r (fun z =>
          opAStdSmooth d (stdBasisMat d a b) (unitize z, eaPhiStd d (unitize z, R⁻¹ • u))) y‖ ≤
          ((m.factorial : ℝ) * B_K * (Cu + C_q) ^ m) * T ^ (-(r : ℝ)) := fun r hr => by
        have hmaps : Set.MapsTo (fun z => (unitize z, eaPhiStd d (unitize z, R⁻¹ • u))) Ω D_std := fun z hz =>
          ⟨Metric.closedBall_subset_ball (by linarith) (hΩ_u_cb z hz),
           Metric.closedBall_subset_ball (by linarith) (hq_props z hz u hu).2.2.2⟩
        have hcomp := norm_iteratedFDeriv_comp_unit_scale_vec Metric.isOpen_ball
          (Metric.isOpen_ball.prod Metric.isOpen_ball) hmaps hy (opAStdSmooth_contDiffOn d hd (stdBasisMat d a b))
          (hu_cd.prodMk hq_cd) (n := r) (by simp) hT_pos (by linarith : 1 ≤ Cu + C_q) (C := B_K)
          (fun l hl => hMK a b l (by omega) (unitize y, eaPhiStd d (unitize y, R⁻¹ • u)) ⟨hΩ_u_cb y hy, (hq_props y hy u hu).2.2.2⟩)
          (fun l hl1 hlr => by
            have hpr := norm_iteratedFDeriv_prodMk_le (n := l)
              ((hu_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le (by simp))
              ((hq_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le (by simp))
            have h1 := hu_bd hR hy_le l (by omega)
            have h2 := hq_bd l hl1 (by omega)
            have hRT : R ^ (-(l : ℝ)) ≤ T ^ (-(l : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hT_pos hTR1 (neg_nonpos.mpr (Nat.cast_nonneg l))
            calc ‖iteratedFDeriv ℝ l (fun z => (unitize z, eaPhiStd d (unitize z, R⁻¹ • u))) y‖
                ≤ Cu * R ^ (-(l : ℝ)) + C_q * R ^ (-(l : ℝ)) := by linarith
              _ = (Cu + C_q) * R ^ (-(l : ℝ)) := by ring
              _ ≤ (Cu + C_q) * T ^ (-(l : ℝ)) := mul_le_mul_of_nonneg_left hRT (by linarith))
        refine hcomp.trans ?_
        have hfac : (r.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hr
        have hpow : (Cu + C_q) ^ r ≤ (Cu + C_q) ^ m := pow_le_pow_right₀ (by linarith) hr
        gcongr
      have hsm := norm_iteratedFDerivWithin_bilin_rescaled (ContinuousLinearMap.lsmul ℝ ℝ (E := Amb d →L[ℝ] Amb d))
        Metric.isOpen_ball hy hT_pos (by positivity) (by positivity) hcoeff_cd hK_cd hcoeff_bd hK_bd hj
      have hlsm : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Amb d →L[ℝ] Amb d)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L => by rw [one_mul]; simp [norm_smul]
      exact hsm.trans (mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ (2 ^ m : ℝ) * ((m.factorial : ℝ) * B * C_q ^ m) * ((m.factorial : ℝ) * B_K * (Cu + C_q) ^ m) by positivity]) (by positivity))
    have hsum_cd : ∀ a : Fin (d + 1), ∀ b : Fin (d + 1), ContDiffAt ℝ j
        (fun z => ⟪A (R • eaPhiStd d (unitize z, R⁻¹ • u)) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ •
          opAStdSmooth d (stdBasisMat d a b) (unitize z, eaPhiStd d (unitize z, R⁻¹ • u))) y := fun a b =>
      (((hAq_cd.clm_apply contDiffOn_const).inner ℝ contDiffOn_const).smul
        (((opAStdSmooth_contDiffOn d hd (stdBasisMat d a b)).of_le (by exact_mod_cast le_top)).comp
          ((hu_cd.prodMk hq_cd).of_le (by exact_mod_cast le_top)) fun z hz =>
            ⟨Metric.closedBall_subset_ball (by linarith) (hΩ_u_cb z hz),
             Metric.closedBall_subset_ball (by linarith) (hq_props z hz u hu).2.2.2⟩)).contDiffAt
        (Metric.isOpen_ball.mem_nhds hy) |>.of_le (by exact_mod_cast hj)
    have hfin_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Amb d → (Amb d →L[ℝ] Amb d)),
        (∀ i ∈ s, ContDiffAt ℝ j (f i) y) →
        iteratedFDeriv ℝ j (fun z => ∑ i ∈ s, f i z) y = ∑ i ∈ s, iteratedFDeriv ℝ j (f i) y := by
      intro ι s f hf; classical induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        cases j with
        | zero => ext; simp
        | succ j' => exact iteratedFDeriv_const_zero_of_pos (by omega) 0 y
      | insert a s ha ih =>
        have hfa := hf a (Finset.mem_insert_self a s)
        have hfs : ContDiffAt ℝ j (fun z => ∑ i ∈ s, f i z) y := ContDiffAt.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
        have hfun : (fun z => ∑ i ∈ insert a s, f i z) = f a + fun z => ∑ i ∈ s, f i z :=
          funext fun z => by simp [Finset.sum_insert ha]
        rw [hfun, iteratedFDeriv_add_apply hfa hfs, Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    rw [hfin_sum Finset.univ _ (fun a _ => ContDiffAt.sum fun b _ => hsum_cd a b)]
    calc ‖∑ a : Fin (d + 1), iteratedFDeriv ℝ j (fun z => ∑ b : Fin (d + 1), _) y‖
        ≤ ∑ a : Fin (d + 1), ‖iteratedFDeriv ℝ j (fun z => ∑ b : Fin (d + 1), _) y‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin (d + 1), ((d + 1 : ℕ) : ℝ) * (((2 ^ m : ℝ) * ((m.factorial : ℝ) * B * C_q ^ m) * ((m.factorial : ℝ) * B_K * (Cu + C_q) ^ m)) * T ^ (-(j : ℝ))) :=
          Finset.sum_le_sum fun a _ => by
            rw [hfin_sum Finset.univ _ (fun b _ => hsum_cd a b)]
            exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => hterm_bd a b).trans (by simp [Finset.sum_const]))
      _ = (C_G * B) * T ^ (-(j : ℝ)) := by simp [Finset.sum_const, C_G]; ring

private lemma norm_sub_le_of_iteratedFDeriv_one_prod {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × E → F} {s : Set E} {C : ℝ}
    (hs : Convex ℝ s) (hf : ∀ pq ∈ s ×ˢ s, DifferentiableAt ℝ f pq)
    (hbd : ∀ pq ∈ s ×ˢ s, ‖iteratedFDeriv ℝ 1 f pq‖ ≤ C)
    {p q₁ q₂ : E} (hp : p ∈ s) (hq₁ : q₁ ∈ s) (hq₂ : q₂ ∈ s) :
    ‖f (p, q₁) - f (p, q₂)‖ ≤ C * ‖q₁ - q₂‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := C) (s := s ×ˢ s)
    (x := (p, q₂)) (y := (p, q₁))
    hf (fun pq hpq => by rw [← norm_iteratedFDeriv_one]; exact hbd pq hpq) (hs.prod hs) ⟨hp, hq₂⟩ ⟨hp, hq₁⟩
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hbd (p, q₁) ⟨hp, hq₁⟩)))
  rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

private lemma ballAvgOp_std_lip_bound {d : ℕ} (hd : 2 ≤ d) (m : ℕ)
    {R T W B B_K : ℝ} {A : Amb d → (Amb d →L[ℝ] Amb d)} {x : Amb d} {u : Ed d}
    (hBK_ge1 : 1 ≤ B_K)
    (hMK : ∀ a b : Fin (d + 1), ∀ i ≤ max m 1,
      ∀ pq ∈ Metric.closedBall (z0 d) (3 * c_ea' d / 16) ×ˢ Metric.closedBall (z0 d) (3 * c_ea' d / 16),
      ‖iteratedFDeriv ℝ i (opAStdSmooth d (stdBasisMat d a b)) pq‖ ≤ B_K)
    (hR : 0 < R) (hW_pos : 0 < W) (hT_pos : 0 < T) (hTR1 : T ≤ R) (hB : 0 ≤ B)
    (hA_cd : ContDiff ℝ ((m : ℕ) : ℕ∞) A)
    (hA_bd : ∀ j ≤ m, ∀ y : Amb d, ‖iteratedFDeriv ℝ j A y‖ ≤ B * T ^ (-(j : ℝ)))
    (hx_ne : x ≠ 0) (hup : unitize x ∈ Metric.closedBall (z0 d) (3 * c_ea' d / 16))
    (hq_eq : eaPhiStd d (unitize x, R⁻¹ • u) =
      eaChartCLM d (unitize x) (smoothFrame (z0 d) (U0 d) (unitize x)) 1 (R⁻¹ • u))
    (hqn : ‖eaPhiStd d (unitize x, R⁻¹ • u)‖ = 1)
    (hq_dist : ‖eaPhiStd d (unitize x, R⁻¹ • u) - unitize x‖ ≤ 2 * (W / R))
    (hq_cb : eaPhiStd d (unitize x, R⁻¹ • u) ∈ Metric.closedBall (z0 d) (3 * c_ea' d / 16))
    (hsym : IsSymmTan R (R • unitize x) (A (R • unitize x))) (hm1 : 1 ≤ m) :
    ‖A (R • unitize x) -
      opA d (unitize x) (eaChartCLM d (unitize x) (smoothFrame (z0 d) (U0 d) (unitize x)) 1 (R⁻¹ • u))
        (A (R • eaChartCLM d (unitize x) (smoothFrame (z0 d) (U0 d) (unitize x)) 1 (R⁻¹ • u)))‖ ≤
      (4 * ((d + 1 : ℕ) : ℝ) ^ 2 * B_K) * B * (W / T) := by
  have hc'_pos := c_ea'_pos d hd
  set K_std : Set (Amb d × Amb d) := Metric.closedBall (z0 d) (3 * c_ea' d / 16) ×ˢ Metric.closedBall (z0 d) (3 * c_ea' d / 16)
  have hK_std_sub : K_std ⊆ Metric.ball (z0 d) (c_ea' d / 4) ×ˢ Metric.ball (z0 d) (c_ea' d / 4) :=
    Set.prod_mono (Metric.closedBall_subset_ball (by linarith)) (Metric.closedBall_subset_ball (by linarith))
  have hx1 : ‖unitize x‖ = 1 := unitize_norm hx_ne
  have hsym1 : IsSymmTan 1 (unitize x) (A (R • unitize x)) := (isSymmTan_scale_x hR.ne').mp hsym
  have hself := opA_self hd hx1 hsym1
  have hp_lt : ‖unitize x - z0 d‖ < c_ea' d / 4 := by
    have h1 := Metric.mem_closedBall.mp hup; rw [dist_eq_norm] at h1; linarith
  have hq_lt : ‖eaPhiStd d (unitize x, R⁻¹ • u) - z0 d‖ < c_ea' d / 4 := by
    have h1 := Metric.mem_closedBall.mp hq_cb; rw [dist_eq_norm] at h1; linarith
  have hself_sum : A (R • unitize x) = ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
      ⟪A (R • unitize x) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ •
        opAStdSmooth d (stdBasisMat d a b) (unitize x, unitize x) := by
    conv_lhs => rw [← hself]
    exact opA_eq_sum_stdBasisMat d hd hx1 hp_lt hp_lt _
  have hop := opA_eq_sum_stdBasisMat d hd hqn hp_lt hq_lt (A (R • eaPhiStd d (unitize x, R⁻¹ • u)))
  rw [← hq_eq, hself_sum, hop, ← Finset.sum_sub_distrib]
  have hA0 : ‖A (R • unitize x)‖ ≤ B := by simpa [norm_iteratedFDeriv_zero] using hA_bd 0 (Nat.zero_le m) (R • unitize x)
  have hAdiff : ‖A (R • unitize x) - A (R • eaPhiStd d (unitize x, R⁻¹ • u))‖ ≤ 2 * B * (W / T) := by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := A) (C := B * T⁻¹) (s := Set.univ)
      (fun y _ => (hA_cd.of_le (by exact_mod_cast hm1)).differentiable one_ne_zero y)
      (fun y _ => by rw [← norm_iteratedFDeriv_one]; simpa [Real.rpow_neg_one] using hA_bd 1 hm1 y)
      convex_univ (mem_univ (R • eaPhiStd d (unitize x, R⁻¹ • u))) (mem_univ (R • unitize x))
    have hdist : ‖R • unitize x - R • eaPhiStd d (unitize x, R⁻¹ • u)‖ ≤ 2 * W := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, norm_sub_rev]
      calc R * ‖eaPhiStd d (unitize x, R⁻¹ • u) - unitize x‖ ≤ R * (2 * (W / R)) := mul_le_mul_of_nonneg_left hq_dist hR.le
        _ = 2 * W := by field_simp [hR.ne']
    calc ‖A (R • unitize x) - A (R • eaPhiStd d (unitize x, R⁻¹ • u))‖
        ≤ B * T⁻¹ * (2 * W) := hmvt.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
      _ = 2 * B * (W / T) := by rw [div_eq_mul_inv]; ring
  have hterm_diff : ∀ a b : Fin (d + 1),
      ‖⟪A (R • unitize x) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ •
          opAStdSmooth d (stdBasisMat d a b) (unitize x, unitize x) -
        ⟪A (R • eaPhiStd d (unitize x, R⁻¹ • u)) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ •
          opAStdSmooth d (stdBasisMat d a b) (unitize x, eaPhiStd d (unitize x, R⁻¹ • u))‖ ≤
      4 * B_K * B * (W / T) := fun a b => by
    have hsplit : ⟪A (R • unitize x) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ •
          opAStdSmooth d (stdBasisMat d a b) (unitize x, unitize x) -
        ⟪A (R • eaPhiStd d (unitize x, R⁻¹ • u)) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ •
          opAStdSmooth d (stdBasisMat d a b) (unitize x, eaPhiStd d (unitize x, R⁻¹ • u)) =
        ⟪A (R • unitize x) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ •
          (opAStdSmooth d (stdBasisMat d a b) (unitize x, unitize x) -
            opAStdSmooth d (stdBasisMat d a b) (unitize x, eaPhiStd d (unitize x, R⁻¹ • u))) +
        ⟪(A (R • unitize x) - A (R • eaPhiStd d (unitize x, R⁻¹ • u))) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ •
          opAStdSmooth d (stdBasisMat d a b) (unitize x, eaPhiStd d (unitize x, R⁻¹ • u)) := by
      ext v; simp only [sub_apply, add_apply, smul_apply, inner_sub_left, smul_sub, sub_smul]
      exact (sub_add_sub_cancel _ _ _).symm
    rw [hsplit]
    have hK_lip : ‖opAStdSmooth d (stdBasisMat d a b) (unitize x, unitize x) -
        opAStdSmooth d (stdBasisMat d a b) (unitize x, eaPhiStd d (unitize x, R⁻¹ • u))‖ ≤ 2 * B_K * (W / T) := by
      have hmvt := norm_sub_le_of_iteratedFDeriv_one_prod (f := opAStdSmooth d (stdBasisMat d a b)) (C := B_K)
        (convex_closedBall (z0 d) (3 * c_ea' d / 16))
        (fun pq hpq => ((opAStdSmooth_contDiffOn d hd (stdBasisMat d a b)).contDiffAt
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds (hK_std_sub hpq))).differentiableAt (by simp))
        (fun pq hpq => hMK a b 1 (le_max_right m 1) pq hpq) hup hup hq_cb
      have hWR_WT : W / R ≤ W / T := div_le_div_of_nonneg_left hW_pos.le hT_pos hTR1
      calc ‖opAStdSmooth d (stdBasisMat d a b) (unitize x, unitize x) -
            opAStdSmooth d (stdBasisMat d a b) (unitize x, eaPhiStd d (unitize x, R⁻¹ • u))‖
          ≤ B_K * ‖unitize x - eaPhiStd d (unitize x, R⁻¹ • u)‖ := hmvt
        _ ≤ B_K * (2 * (W / R)) := mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hq_dist) (by linarith)
        _ ≤ B_K * (2 * (W / T)) := by gcongr
        _ = 2 * B_K * (W / T) := by ring
    have hK0 : ‖opAStdSmooth d (stdBasisMat d a b) (unitize x, eaPhiStd d (unitize x, R⁻¹ • u))‖ ≤ B_K := by
      have h1 := hMK a b 0 (Nat.zero_le _) (unitize x, eaPhiStd d (unitize x, R⁻¹ • u)) ⟨hup, hq_cb⟩
      rw [norm_iteratedFDeriv_zero] at h1; exact h1
    have he_le : ∀ L : Amb d →L[ℝ] Amb d, |⟪L (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ| ≤ ‖L‖ := fun L => by
      have ha1 : ‖(EuclideanSpace.single a (1 : ℝ) : Amb d)‖ = 1 := by simp
      have hb1 : ‖(EuclideanSpace.single b (1 : ℝ) : Amb d)‖ = 1 := by simp
      exact (abs_real_inner_le_norm _ _).trans (by rw [ha1, mul_one]; exact (L.le_opNorm _).trans (by rw [hb1, mul_one]))
    calc ‖_ + _‖ ≤ ‖⟪A (R • unitize x) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ • _‖ +
          ‖⟪(A (R • unitize x) - A (R • eaPhiStd d (unitize x, R⁻¹ • u))) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ • _‖ := norm_add_le _ _
      _ ≤ B * (2 * B_K * (W / T)) + (2 * B * (W / T)) * B_K := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 := mul_le_mul ((he_le _).trans hA0) hK_lip (norm_nonneg _) hB
          have h2 := mul_le_mul ((he_le _).trans hAdiff) hK0 (norm_nonneg _) (by positivity)
          linarith
      _ = 4 * B_K * B * (W / T) := by ring
  calc ‖∑ a : Fin (d + 1), (∑ b : Fin (d + 1), _ - ∑ b : Fin (d + 1), _)‖
      ≤ ∑ a : Fin (d + 1), ‖∑ b : Fin (d + 1), _ - ∑ b : Fin (d + 1), _‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin (d + 1), ((d + 1 : ℕ) : ℝ) * (4 * B_K * B * (W / T)) := Finset.sum_le_sum fun a _ => by
          rw [← Finset.sum_sub_distrib]
          exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => hterm_diff a b).trans (by simp [Finset.sum_const]))
    _ = (4 * ((d + 1 : ℕ) : ℝ) ^ 2 * B_K) * B * (W / T) := by simp [Finset.sum_const]; ring

lemma ballAvgOp_contDiff_bounds_std {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ C_int C_lip : ℝ, 0 < C_int ∧ 0 < C_lip ∧
      ∀ {R T W B : ℝ} {A : Amb d → (Amb d →L[ℝ] Amb d)},
        0 < R → 1 ≤ W → 4 * W ≤ T → T ≤ c_geom d * R → 0 ≤ B →
        ContDiff ℝ ((m : ℕ) : ℕ∞) A →
        (∀ j ≤ m, ∀ y : Amb d, ‖iteratedFDeriv ℝ j A y‖ ≤ B * T ^ (-(j : ℝ))) →
        ContDiff ℝ ((m : ℕ) : ℕ∞) (ballAvgOp d R (R • z0 d) (U0 d) T W A) ∧
        (∀ j ≤ m, ∀ x : Amb d, ‖iteratedFDeriv ℝ j (ballAvgOp d R (R • z0 d) (U0 d) T W A) x‖ ≤ C_int * B * T ^ (-(j : ℝ))) ∧
        (∀ {x : Amb d}, ‖x - R • z0 d‖ ≤ 4 * T → ∀ {u : Ed d}, u ∈ Metric.ball (0 : Ed d) W →
          let xhat := unitize x
          let q := eaChartCLM d xhat (smoothFrame (z0 d) (U0 d) xhat) 1 (R⁻¹ • u)
          IsSymmTan R (R • xhat) (A (R • xhat)) → 1 ≤ m →
          ‖A (R • xhat) - opA d xhat q (A (R • q))‖ ≤ C_lip * B * (W / T)) := by
  classical
  obtain ⟨Cu, hCu1, hu_bd⟩ := unitize_iteratedFDeriv_bound d m
  obtain ⟨Cchi, hCchi1, hchi_bd⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) m
  obtain ⟨C_ea_raw, B_K, hCea_ge1, hBK_ge1, hMea, hMK⟩ := ballAvgOp_std_constants hd m
  set C_q : ℝ := (m.factorial : ℝ) * C_ea_raw * Cu ^ m
  set C_G : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2 * ((2 ^ m : ℝ) * ((m.factorial : ℝ) * C_q ^ m) * ((m.factorial : ℝ) * B_K * (Cu + C_q) ^ m))
  set C_int : ℝ := (2 ^ m : ℝ) * Cchi * C_G
  set C_lip : ℝ := 4 * ((d + 1 : ℕ) : ℝ) ^ 2 * B_K
  refine ⟨C_int, C_lip, by positivity, by positivity, fun {R T W B A} hR hW1 hWT hTR hB hA_cd hA_bd => ?_⟩
  have hW_pos : 0 < W := by linarith
  have hT_pos : 0 < T := by linarith
  have hTR1 : T ≤ R := by unfold c_geom at hTR; nlinarith [c_ea'_le_eighth d hd]
  set Ω : Set (Amb d) := Metric.ball (R • z0 d) (5 * T)
  obtain ⟨hG_joint, hΩ_info, hq_all, hG_raw_bd⟩ :=
    ballAvgOp_std_G_bounds hd m hCu1 hCea_ge1 hBK_ge1 hu_bd hMea hMK hR hW1 hWT hTR hB hA_cd hA_bd
  let G : Amb d → Ed d → (Amb d →L[ℝ] Amb d) := fun y u =>
    if u ∈ Metric.ball (0 : Ed d) W then
      ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
        ⟪A (R • eaPhiStd d (unitize y, R⁻¹ • u)) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ •
          opAStdSmooth d (stdBasisMat d a b) (unitize y, eaPhiStd d (unitize y, R⁻¹ • u))
    else 0
  have hG_eq_opA : ∀ y ∈ Ω, ∀ u ∈ Metric.ball (0 : Ed d) W,
      G y u = opA d (unitize y) (eaChartCLM d (unitize y) (smoothFrame (z0 d) (U0 d) (unitize y)) 1 (R⁻¹ • u))
        (A (R • eaChartCLM d (unitize y) (smoothFrame (z0 d) (U0 d) (unitize y)) 1 (R⁻¹ • u))) := fun y hy u hu => by
    obtain ⟨hq_eq, _, _, _, hop⟩ := hq_all y hy u hu
    simp only [G, hu, ite_true, ← hq_eq]; exact hop
  have hG_cd : ∀ u : Ed d, ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun y => G y u) Ω := fun u => by
    dsimp only [G]; split_ifs with hu
    · exact contDiffOn_partial_fst hG_joint hu
    · exact contDiffOn_const
  have hG_bd : ∀ u : Ed d, ∀ y ∈ Ω, ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun z => G z u) y‖ ≤ (C_G * B) * T ^ (-(j : ℝ)) := fun u y hy j hj => by
    dsimp only [G]; split_ifs with hu
    · exact hG_raw_bd u hu y hy j hj
    · cases j with
      | zero => simp; positivity
      | succ j' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; positivity
  let μ : Measure (Ed d) := volume.restrict (Metric.ball (0 : Ed d) W)
  have : IsFiniteMeasure μ := ⟨by simp [μ, measure_ball_lt_top]⟩
  have hG_meas : ∀ y ∈ Ω, ∀ i ≤ m, AEStronglyMeasurable (fun u => iteratedFDeriv ℝ i (fun z => G z u) y) μ := fun y hy i hi => by
    have hcont_u := continuousOn_partial_snd
      (continuousOn_partial_fst_iteratedFDeriv Metric.isOpen_ball Metric.isOpen_ball hG_joint (j := i) (by exact_mod_cast hi)) hy
    exact (hcont_u.aestronglyMeasurable measurableSet_ball).congr (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
      have heq_f : (fun z => G z u) = fun z => ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
          ⟪A (R • eaPhiStd d (unitize z, R⁻¹ • u)) (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ •
            opAStdSmooth d (stdBasisMat d a b) (unitize z, eaPhiStd d (unitize z, R⁻¹ • u)) :=
        funext fun z => by simp only [G, hu, ite_true]
      rw [heq_f])
  have : CompleteSpace (Amb d →L[ℝ] Amb d) := completeSpace_clm_amb d
  have hint_main := contDiffOn_integral_finiteMeasure (μ := μ) Metric.isOpen_ball hG_cd hG_meas
    (M := fun i => (C_G * B) * T ^ (-(i : ℝ))) hG_bd
  have hvol_pos : 0 < volume.real (Metric.ball (0 : Ed d) W) := by
    rw [volume_real_ball_ed d 0 hW_pos]; exact mul_pos (pow_pos hW_pos d) (volume_real_unit_ball_ed_pos d)
  have hball_eq_Ω : ∀ y ∈ Ω, ballAvgOp d R (R • z0 d) (U0 d) T W A y =
      stressChi (‖y - R • z0 d‖ / (2 * T)) • ((volume.real (Metric.ball (0 : Ed d) W))⁻¹ • ∫ u, G y u ∂μ) := fun y hy => by
    simp only [ballAvgOp, (hΩ_info y hy).1, ite_false, unitize_smul_pos hR (z0 d), unitize_of_norm_one (z0_norm d), smul_smul]
    congr 1; exact setIntegral_congr_fun measurableSet_ball fun u hu => (hG_eq_opA y hy u hu).symm
  have hchi_cd : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun y : Amb d => stressChi (‖y - R • z0 d‖ / (2 * T))) :=
    (radial_cutoff_contDiff (R • z0 d) (2 * T)).of_le (by exact_mod_cast le_top)
  have hchi_b : ∀ j ≤ m, ∀ y : Amb d, ‖iteratedFDeriv ℝ j (fun z => stressChi (‖z - R • z0 d‖ / (2 * T))) y‖ ≤ Cchi * T ^ (-(j : ℝ)) := fun j hj y => by
    refine (hchi_bd (R • z0 d) (2 * T) (by positivity) j hj y).trans ?_
    have hpow : (2 * T) ^ (-(j : ℝ)) ≤ T ^ (-(j : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hT_pos.le, Real.rpow_natCast, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hT_pos j) (pow_le_pow_left₀ hT_pos.le (by linarith) j)
    exact mul_le_mul_of_nonneg_left hpow (by linarith)
  have hball_cd : ContDiff ℝ ((m : ℕ) : ℕ∞) (ballAvgOp d R (R • z0 d) (U0 d) T W A) := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : ‖x - R • z0 d‖ < 5 * T
    · have hxb : x ∈ Ω := by simpa [Ω, Metric.mem_ball, dist_eq_norm] using hx
      have hev : ballAvgOp d R (R • z0 d) (U0 d) T W A =ᶠ[𝓝 x]
          fun y => stressChi (‖y - R • z0 d‖ / (2 * T)) • ((volume.real (Metric.ball (0 : Ed d) W))⁻¹ • ∫ u, G y u ∂μ) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hxb) hball_eq_Ω
      exact (hchi_cd.contDiffAt.smul ((hint_main.1.contDiffAt (Metric.isOpen_ball.mem_nhds hxb)).const_smul _)).congr_of_eventuallyEq hev
    · push Not at hx
      have hev : ballAvgOp d R (R • z0 d) (U0 d) T W A =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
          (show 4 * T < ‖x - R • z0 d‖ by linarith)) fun y hy => by
          change 4 * T < ‖y - R • z0 d‖ at hy
          dsimp only [ballAvgOp]; split_ifs with h0
          · rfl
          · have h0' : stressChi (‖y - R • z0 d‖ / (2 * T)) = 0 :=
              stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith)
            rw [h0', zero_mul]; ext v; simp
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨hball_cd, fun j hj x => ?_, fun {x} hx {u} hu hsym hm1 => ?_⟩
  · by_cases hx : 4 * T < ‖x - R • z0 d‖
    · have hev : ballAvgOp d R (R • z0 d) (U0 d) T W A =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hx) fun y hy => by
          change 4 * T < ‖y - R • z0 d‖ at hy
          dsimp only [ballAvgOp]; split_ifs with h0
          · rfl
          · have h0' : stressChi (‖y - R • z0 d‖ / (2 * T)) = 0 :=
              stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith)
            rw [h0', zero_mul]; ext v; simp
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => simp; positivity
      | succ j' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; positivity
    · push Not at hx
      have hxb : x ∈ Ω := by dsimp only [Ω]; rw [Metric.mem_ball, dist_eq_norm]; linarith
      have hev : ballAvgOp d R (R • z0 d) (U0 d) T W A =ᶠ[𝓝 x]
          fun y => stressChi (‖y - R • z0 d‖ / (2 * T)) • ((volume.real (Metric.ball (0 : Ed d) W))⁻¹ • ∫ u, G y u ∂μ) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hxb) hball_eq_Ω
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      have havg_bd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun y => (volume.real (Metric.ball (0 : Ed d) W))⁻¹ • ∫ u, G y u ∂μ) x‖ ≤
          (C_G * B) * T ^ (-(i : ℝ)) := fun i hi => by
        rw [iteratedFDeriv_const_smul_apply' (i := i) (a := (volume.real (Metric.ball (0 : Ed d) W))⁻¹) (x := x)
          ((hint_main.1.contDiffAt (Metric.isOpen_ball.mem_nhds hxb)).of_le (by exact_mod_cast hi)),
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvol_pos), hint_main.2 x hxb i hi]
        have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.ball (0 : Ed d) W)
          (C := (C_G * B) * T ^ (-(i : ℝ))) measure_ball_lt_top fun u _ => hG_bd u x hxb i hi
        calc (volume.real (Metric.ball (0 : Ed d) W))⁻¹ * ‖∫ u in Metric.ball (0 : Ed d) W, iteratedFDeriv ℝ i (fun z => G z u) x‖
            ≤ (volume.real (Metric.ball (0 : Ed d) W))⁻¹ * (((C_G * B) * T ^ (-(i : ℝ))) * volume.real (Metric.ball (0 : Ed d) W)) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hvol_pos.le)
          _ = (C_G * B) * T ^ (-(i : ℝ)) := by field_simp [hvol_pos.ne']
      have hsm := norm_iteratedFDerivWithin_bilin_rescaled (ContinuousLinearMap.lsmul ℝ ℝ (E := Amb d →L[ℝ] Amb d))
        Metric.isOpen_ball hxb hT_pos (by linarith) (by positivity) hchi_cd.contDiffOn (hint_main.1.const_smul _)
        (fun i hi => hchi_b i hi x) havg_bd hj
      have hlsm : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Amb d →L[ℝ] Amb d)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L => by rw [one_mul]; simp [norm_smul]
      exact hsm.trans (by
        have hnn : 0 ≤ (2 ^ m : ℝ) * Cchi * (C_G * B) := by positivity
        calc _ ≤ (1 * (2 ^ m : ℝ) * Cchi * (C_G * B)) * T ^ (-(j : ℝ)) :=
              mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          _ = C_int * B * T ^ (-(j : ℝ)) := by dsimp only [C_int]; ring)
  · have hxb : x ∈ Ω := by dsimp only [Ω]; rw [Metric.mem_ball, dist_eq_norm]; linarith
    obtain ⟨hq_eq, hqn, hq_dist, hq_cb, _⟩ := hq_all x hxb u hu
    obtain ⟨hx_ne, hup⟩ := hΩ_info x hxb
    exact ballAvgOp_std_lip_bound hd m hBK_ge1 hMK hR hW_pos hT_pos hTR1 hB hA_cd hA_bd
      hx_ne hup hq_eq hqn hq_dist hq_cb hsym hm1

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bGeomOps
