import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bGeomOpsAux
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bGeomOpsTransport
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bGeomOpsSmooth

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal Classical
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

private lemma continuousOn_smul_amb_clm {d : ℕ} {α : Type*} [TopologicalSpace α]
    {s : Set α} {f : α → ℝ} {g : α → (Amb d →L[ℝ] Amb d)}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x • g x) s := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := ‖g x‖ + 1
  set K : ℝ := |f x| + 1
  have hM : 0 < M := by positivity
  have hK : 0 < K := by positivity
  have hf_ev := Metric.tendsto_nhds.mp (hf x hx) (min 1 (ε / (2 * M))) (lt_min one_pos (by positivity))
  have hg_ev := Metric.tendsto_nhds.mp (hg x hx) (ε / (2 * K)) (by positivity)
  filter_upwards [hf_ev, hg_ev] with y hfy hgy
  rw [Real.dist_eq] at hfy
  rw [dist_eq_norm] at hgy ⊢
  have hfy1 : |f y - f x| < 1 := lt_of_lt_of_le hfy (min_le_left _ _)
  have hfy2 : |f y - f x| < ε / (2 * M) := lt_of_lt_of_le hfy (min_le_right _ _)
  have hfy_le : |f y| ≤ K := by
    have := abs_sub_abs_le_abs_sub (f y) (f x); linarith
  have hsplit : f y • g y - f x • g x = f y • (g y - g x) + (f y - f x) • g x := by
    ext v; simp only [sub_apply, add_apply, smul_apply, smul_sub, sub_smul]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [hsplit]
  calc ‖f y • (g y - g x) + (f y - f x) • g x‖
      ≤ ‖f y • (g y - g x)‖ + ‖(f y - f x) • g x‖ := norm_add_le _ _
    _ = |f y| * ‖g y - g x‖ + |f y - f x| * ‖g x‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ < K * (ε / (2 * K)) + (ε / (2 * M)) * M := by
        have h1 : |f y| * ‖g y - g x‖ < K * (ε / (2 * K)) := by
          calc |f y| * ‖g y - g x‖ ≤ K * ‖g y - g x‖ := mul_le_mul_of_nonneg_right hfy_le (norm_nonneg _)
            _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hgy hK
        have h2 : |f y - f x| * ‖g x‖ < (ε / (2 * M)) * M := by
          calc |f y - f x| * ‖g x‖ ≤ |f y - f x| * M := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hfy2 hM
        linarith
    _ = ε := by field_simp [hK.ne', hM.ne']; ring

private lemma continuousOn_clm_apply_const_geom {α E F : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set α} {f : α → (E →L[ℝ] F)} (hf : ContinuousOn f s) (v : E) :
    ContinuousOn (fun x => f x v) s :=
  (ContinuousLinearMap.apply ℝ F v).continuous.comp_continuousOn hf

private lemma continuousOn_inner_const_geom {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : Set α} {f : α → E}
    (hf : ContinuousOn f s) (w : E) :
    ContinuousOn (fun x => ⟪f x, w⟫_ℝ) s :=
  hf.inner continuousOn_const

private lemma continuousOn_opA_std {d : ℕ} (hd : 2 ≤ d) {α : Type*} [TopologicalSpace α]
    {s : Set α} {p : Amb d} (hp : ‖p - z0 d‖ < c_ea' d / 4)
    {q : α → Amb d} (hq_c : ContinuousOn q s)
    (hq_n : ∀ t ∈ s, ‖q t‖ = 1) (hq_b : ∀ t ∈ s, ‖q t - z0 d‖ < c_ea' d / 4)
    {B : α → (Amb d →L[ℝ] Amb d)} (hB_c : ContinuousOn B s) :
    ContinuousOn (fun t => opA d p (q t) (B t)) s := by
  have hcongr : ∀ t ∈ s, opA d p (q t) (B t) = ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
      ⟪B t (EuclideanSpace.single b (1 : ℝ)), EuclideanSpace.single a (1 : ℝ)⟫_ℝ •
        opAStdSmooth d (stdBasisMat d a b) (p, q t) := fun t ht =>
    opA_eq_sum_stdBasisMat d hd (hq_n t ht) hp (hq_b t ht) (B t)
  refine ContinuousOn.congr ?_ hcongr
  refine continuousOn_sum_geom Finset.univ fun a _ => continuousOn_sum_geom Finset.univ fun b _ => ?_
  have hcoeff : ContinuousOn (fun t => ⟪B t (EuclideanSpace.single b (1 : ℝ)), EuclideanSpace.single a (1 : ℝ)⟫_ℝ) s :=
    continuousOn_inner_const_geom (continuousOn_clm_apply_const_geom hB_c (EuclideanSpace.single b (1 : ℝ)))
      (EuclideanSpace.single a (1 : ℝ))
  have hop_ab : ContinuousOn (fun t => opAStdSmooth d (stdBasisMat d a b) (p, q t)) s :=
    (opAStdSmooth_contDiffOn d hd (stdBasisMat d a b)).continuousOn.comp
      (continuousOn_const.prodMk hq_c) fun t ht =>
        ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hp,
         by rw [Metric.mem_ball, dist_eq_norm]; exact hq_b t ht⟩
  exact continuousOn_smul_amb_clm hcoeff hop_ab

private lemma ballAvgOp_cap_continuousOn {d : ℕ} (hd : 2 ≤ d)
    {R T W : ℝ} {x0 x : Amb d} {U0 FLI : Ed d →ₗᵢ[ℝ] Amb d} {A : Amb d → (Amb d →L[ℝ] Amb d)}
    (hR : 0 < R) (hz0_norm : ‖R⁻¹ • x0‖ = 1) (hU0 : ∀ u, ⟪U0 u, R⁻¹ • x0⟫_ℝ = 0)
    (hxhat_norm : ‖R⁻¹ • x‖ = 1) (hFLI_o : ∀ u, ⟪FLI u, R⁻¹ • x⟫_ℝ = 0)
    (hWT : 4 * W ≤ T) (hTR : T ≤ c_geom d * R) (hW_lt : W < c_ea d * R) (hW_lt_c' : 2 * W < (c_ea' d / 4) * R)
    (hfar : ‖x - x0‖ ≤ 2 * T) (hA_cont : Continuous A) :
    ContinuousOn (fun y => opA d (R⁻¹ • x) (R⁻¹ • y) (A y)) (eaBall d (R⁻¹ • x) FLI R W) := by
  let J := frameIso d (R⁻¹ • x0) hz0_norm U0 hU0
  have hJ_z0 : J (z0 d) = R⁻¹ • x0 := frameIso_apply_z0 d (R⁻¹ • x0) hz0_norm U0 hU0
  have hJx_mem : ‖J.symm (R⁻¹ • x) - z0 d‖ < c_ea' d / 4 := by
    rw [show z0 d = J.symm (R⁻¹ • x0) by rw [← hJ_z0, J.symm_apply_apply], ← map_sub, J.symm.norm_map,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_iff₀ hR]
    unfold c_geom at hTR; nlinarith [c_ea'_pos d hd]
  have hcap_dist : ∀ y ∈ eaBall d (R⁻¹ • x) FLI R W,
      ‖R⁻¹ • y‖ = 1 ∧ ‖J.symm (R⁻¹ • y) - z0 d‖ < c_ea' d / 4 ∧ ‖R⁻¹ • x - R⁻¹ • y‖ < c_ea' d / 4 := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := hy
    have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hy_norm : ‖eaChart d (R⁻¹ • x) FLI R u‖ = R := eaChart_norm d hd hxhat_norm hFLI_o hR
      (by unfold c_ea at hW_lt; nlinarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)])
    have hy1 : ‖R⁻¹ • eaChart d (R⁻¹ • x) FLI R u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hy_norm, inv_mul_cancel₀ hR.ne']
    have hbil := (eaChart_bilipschitz d hd hxhat_norm hFLI_o hR
      (Metric.closedBall_subset_closedBall hW_lt.le hu)
      (Metric.mem_closedBall_self (by nlinarith [c_ea_pos d hd]))).2
    rw [sub_zero, eaChart_zero d hd, smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at hbil
    have hyx_lt : ‖R⁻¹ • x - R⁻¹ • eaChart d (R⁻¹ • x) FLI R u‖ < c_ea' d / 4 := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_iff₀ hR, norm_sub_rev]
      linarith
    have htri : ‖J.symm (R⁻¹ • eaChart d (R⁻¹ • x) FLI R u) - z0 d‖ ≤
        ‖J.symm (R⁻¹ • eaChart d (R⁻¹ • x) FLI R u) - J.symm (R⁻¹ • x)‖ + ‖J.symm (R⁻¹ • x) - z0 d‖ := by
      have := norm_add_le (J.symm (R⁻¹ • eaChart d (R⁻¹ • x) FLI R u) - J.symm (R⁻¹ • x)) (J.symm (R⁻¹ • x) - z0 d)
      simpa [sub_add_sub_cancel] using this
    have h1 : ‖J.symm (R⁻¹ • eaChart d (R⁻¹ • x) FLI R u) - J.symm (R⁻¹ • x)‖ < c_ea' d / 8 := by
      rw [← map_sub, J.symm.norm_map, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_iff₀ hR]
      unfold c_geom at hTR; nlinarith [c_ea'_pos d hd]
    have h2 : ‖J.symm (R⁻¹ • x) - z0 d‖ ≤ c_ea' d / 32 := by
      rw [show z0 d = J.symm (R⁻¹ • x0) by rw [← hJ_z0, J.symm_apply_apply], ← map_sub, J.symm.norm_map,
        ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_le_iff₀ hR]
      unfold c_geom at hTR; nlinarith
    exact ⟨hy1, by linarith, hyx_lt⟩
  have hcongr_op : ∀ y ∈ eaBall d (R⁻¹ • x) FLI R W, opA d (R⁻¹ • x) (R⁻¹ • y) (A y) =
      J.toContinuousLinearMap.comp
        ((opA d (J.symm (R⁻¹ • x)) (J.symm (R⁻¹ • y))
          (J.symm.toContinuousLinearMap.comp ((A y).comp J.toContinuousLinearMap))).comp
          J.symm.toContinuousLinearMap) := fun y hy => by
    obtain ⟨hy1, _, hyx_lt⟩ := hcap_dist y hy
    have hJ_op := opA_equivariant hd (x := J.symm (R⁻¹ • x)) (z := J.symm (R⁻¹ • y))
      (by rw [J.symm.norm_map]; exact hy1)
      (by rw [← map_sub, J.symm.norm_map]; linarith [c_ea'_pos d hd]) J
      (J.symm.toContinuousLinearMap.comp ((A y).comp J.toContinuousLinearMap))
    have hsimp : J.toContinuousLinearMap.comp ((J.symm.toContinuousLinearMap.comp
        ((A y).comp J.toContinuousLinearMap)).comp J.symm.toContinuousLinearMap) = A y := by ext v; simp
    rw [J.apply_symm_apply, J.apply_symm_apply, hsimp] at hJ_op
    exact hJ_op
  refine ContinuousOn.congr ?_ hcongr_op
  have hconj_c : Continuous (fun L : Amb d →L[ℝ] Amb d =>
      J.toContinuousLinearMap.comp (L.comp J.symm.toContinuousLinearMap)) :=
    ((ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb d) J.toContinuousLinearMap).continuous).comp
      (((ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb d)).flip J.symm.toContinuousLinearMap).continuous)
  have hconj_inv_c : Continuous (fun L : Amb d →L[ℝ] Amb d =>
      J.symm.toContinuousLinearMap.comp (L.comp J.toContinuousLinearMap)) :=
    ((ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb d) J.symm.toContinuousLinearMap).continuous).comp
      (((ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb d)).flip J.toContinuousLinearMap).continuous)
  exact hconj_c.comp_continuousOn (continuousOn_opA_std hd hJx_mem
    (q := fun y => J.symm (R⁻¹ • y))
    (J.symm.continuous.comp (continuous_const_smul R⁻¹)).continuousOn
    (fun y hy => by rw [J.symm.norm_map]; exact (hcap_dist y hy).1)
    (fun y hy => (hcap_dist y hy).2.1)
    (hconj_inv_c.comp_continuousOn hA_cont.continuousOn))

/-! ### Key §S8 Theorems for radExt and ballAvgOp -/

theorem ballAvgOp_eq_sphere_avg {d : ℕ} (hd : 2 ≤ d)
    {R T W : ℝ} {x0 : Amb d} {U0 : Ed d →ₗᵢ[ℝ] Amb d} {A : Amb d → (Amb d →L[ℝ] Amb d)}
    (hR : 0 < R) (hx0 : ‖x0‖ = R) (hU0 : ∀ u, ⟪U0 u, R⁻¹ • x0⟫_ℝ = 0)
    (hW1 : 1 ≤ W) (hWT : 4 * W ≤ T) (hTR : T ≤ c_geom d * R)
    (hA_cont : Continuous A) (hA_supp : ∀ y, T < ‖y - x0‖ → A y = 0)
    {x : Amb d} (hx : ‖x‖ = R) :
    ballAvgOp d R x0 U0 T W A x =
      (volume.real (Metric.ball (0 : Ed d) W))⁻¹ •
        (R ^ d • ∫ z : S d,
          (if x ∈ eaBall d z.1 (tangentFrame z) R W then opA d (R⁻¹ • x) z.1 (A (R • z.1)) else 0)
          ∂(surfMeasure d)) := by
  have : CompleteSpace (Amb d →L[ℝ] Amb d) := completeSpace_clm_amb d
  have hx_ne : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; linarith
  have hW_pos : 0 < W := by linarith
  have hT_pos : 0 < T := by linarith
  have hc'_le := c_ea'_le_eighth d hd
  have hW_lt : W < c_ea d * R := by unfold c_geom c_ea' at hTR; nlinarith [c_ea_pos d hd]
  have hW_lt_c' : 2 * W < (c_ea' d / 4) * R := by unfold c_geom at hTR; nlinarith [c_ea'_pos d hd]
  have hz0_norm : ‖R⁻¹ • x0‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hx0, inv_mul_cancel₀ hR.ne']
  have hxhat : unitize x = R⁻¹ • x := by dsimp only [unitize]; rw [hx]
  have hx0hat : unitize x0 = R⁻¹ • x0 := by dsimp only [unitize]; rw [hx0]
  have hxhat_norm : ‖R⁻¹ • x‖ = 1 := by rw [← hxhat]; exact unitize_norm hx_ne
  by_cases hfar : 2 * T < ‖x - x0‖
  · have hrhs0 : ∫ z : S d, (if x ∈ eaBall d z.1 (tangentFrame z) R W then opA d (R⁻¹ • x) z.1 (A (R • z.1)) else 0)
        ∂(surfMeasure d) = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      dsimp only; split_ifs with hmem
      · obtain ⟨u, hu, hux⟩ := hmem
        have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
        have hbil := (eaChart_bilipschitz d hd hz1 (tangentFrame_ortho z) hR
          (Metric.closedBall_subset_closedBall hW_lt.le hu)
          (Metric.mem_closedBall_self (by nlinarith [c_ea_pos d hd]))).2
        rw [sub_zero, eaChart_zero d hd, hux] at hbil
        have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        have htri : ‖x - x0‖ ≤ ‖x - R • z.1‖ + ‖R • z.1 - x0‖ := by
          have := norm_add_le (x - R • z.1) (R • z.1 - x0); simpa [sub_add_sub_cancel] using this
        rw [hA_supp (R • z.1) (by linarith), opA_zero]; rfl
      · rfl
    have hsz : ∀ c : ℝ, c • (0 : Amb d →L[ℝ] Amb d) = 0 := fun _ => by ext v; simp
    rw [hrhs0, hsz, hsz]
    simp only [ballAvgOp, hx_ne, ite_false, hxhat, hx0hat]
    by_cases hveryfar : 4 * T ≤ ‖x - x0‖
    · have h0s : stressChi (‖x - x0‖ / (2 * T)) = 0 :=
        stressChi_zero_of_two_le (by rw [le_div_iff₀ (by linarith)]; linarith)
      rw [h0s, zero_mul]; ext v; simp
    · push Not at hveryfar
      have hclose_z0 : ‖R⁻¹ • x - R⁻¹ • x0‖ < 1 := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_one hR]
        unfold c_geom at hTR; nlinarith
      let FLI := smoothFrameLI hz0_norm hU0 hclose_z0
      have hFLI_o : ∀ u, ⟪FLI u, R⁻¹ • x⟫_ℝ = 0 := fun u => by
        change ⟪smoothFrame (R⁻¹ • x0) U0 (R⁻¹ • x) u, R⁻¹ • x⟫_ℝ = 0
        simpa [unitize_of_norm_one hxhat_norm] using smoothFrame_ortho hz0_norm hU0 hclose_z0 u
      have hint0 : ∫ u in Metric.ball (0 : Ed d) W,
          opA d (R⁻¹ • x) (eaChartCLM d (R⁻¹ • x) (smoothFrame (R⁻¹ • x0) U0 (R⁻¹ • x)) 1 (R⁻¹ • u))
            (A (R • eaChartCLM d (R⁻¹ • x) (smoothFrame (R⁻¹ • x0) U0 (R⁻¹ • x)) 1 (R⁻¹ • u))) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
        have huW : ‖u‖ < W := by simpa [Metric.mem_ball, dist_zero_right] using hu
        have hq_eq : R • eaChartCLM d (R⁻¹ • x) (smoothFrame (R⁻¹ • x0) U0 (R⁻¹ • x)) 1 (R⁻¹ • u) =
            eaChart d (R⁻¹ • x) FLI R u := by
          rw [eaChart_scale (R⁻¹ • x) FLI hR u]; rfl
        have hbil := (eaChart_bilipschitz d hd hxhat_norm hFLI_o hR
          (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
          (Metric.mem_closedBall_self (by nlinarith [c_ea_pos d hd]))).2
        rw [sub_zero, eaChart_zero d hd, smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at hbil
        have htri : ‖x - x0‖ ≤ ‖eaChart d (R⁻¹ • x) FLI R u - x‖ + ‖eaChart d (R⁻¹ • x) FLI R u - x0‖ := by
          have := norm_add_le (x - eaChart d (R⁻¹ • x) FLI R u) (eaChart d (R⁻¹ • x) FLI R u - x0)
          rw [norm_sub_rev x] at this; simpa [sub_add_sub_cancel] using this
        rw [hq_eq, hA_supp _ (by linarith), opA_zero]
      rw [hint0]; ext v; simp
  · push Not at hfar
    have hclose_z0 : ‖R⁻¹ • x - R⁻¹ • x0‖ < 1 := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_one hR]
      unfold c_geom at hTR; nlinarith
    let FLI := smoothFrameLI hz0_norm hU0 hclose_z0
    have hFLI_o : ∀ u, ⟪FLI u, R⁻¹ • x⟫_ℝ = 0 := fun u => by
      change ⟪smoothFrame (R⁻¹ • x0) U0 (R⁻¹ • x) u, R⁻¹ • x⟫_ℝ = 0
      simpa [unitize_of_norm_one hxhat_norm] using smoothFrame_ortho hz0_norm hU0 hclose_z0 u
    have hchi1 : stressChi (‖x - x0‖ / (2 * T)) = 1 :=
      stressChi_one_of_Icc (by positivity) (by rw [div_le_one (by linarith)]; exact hfar)
    simp only [ballAvgOp, hx_ne, ite_false, hxhat, hx0hat, hchi1, one_mul]
    congr 1
    let F : Amb d → (Amb d →L[ℝ] Amb d) := fun y =>
      if y ∈ eaBall d (R⁻¹ • x) FLI R W then opA d (R⁻¹ • x) (R⁻¹ • y) (A y) else 0
    have hF_sphere : ∀ z : S d,
        (if x ∈ eaBall d z.1 (tangentFrame z) R W then opA d (R⁻¹ • x) z.1 (A (R • z.1)) else 0) = F (R • z.1) := fun z => by
      have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      dsimp only [F]; rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      have hiff := eaBall_symm d hd hx hz1 (tangentFrame_ortho z) hFLI_o hR hW_pos.le hW_lt
      simp only [hiff]
    simp_rw [hF_sphere]
    have hF_supp : ∀ y : Amb d, y ∉ eaChart d (R⁻¹ • x) FLI R '' Metric.ball (0 : Ed d) (c_ea d * R) → F y = 0 := fun y hy => by
      dsimp only [F]; split_ifs with hmem
      · exfalso; apply hy; obtain ⟨u, hu, rfl⟩ := hmem
        exact ⟨u, Metric.closedBall_subset_ball hW_lt hu, rfl⟩
      · rfl
    have hF_cont_cap : ContinuousOn (fun y => opA d (R⁻¹ • x) (R⁻¹ • y) (A y))
        (eaBall d (R⁻¹ • x) FLI R W) :=
      ballAvgOp_cap_continuousOn hd hR hz0_norm hU0 hxhat_norm hFLI_o hWT hTR hW_lt hW_lt_c' hfar hA_cont
    have hcap_closed : IsClosed (eaBall d (R⁻¹ • x) FLI R W) := by
      rw [eaBall_eq_chord_cap d hd hxhat_norm hFLI_o hR hW_pos.le hW_lt]
      exact (isClosed_eq continuous_norm continuous_const).inter (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    have hF_int_sph : Integrable (fun z : S d => F (R • z.1)) (surfMeasure d) := by
      have hmeas_cap : MeasurableSet ((fun z : S d => R • z.1) ⁻¹' eaBall d (R⁻¹ • x) FLI R W) :=
        (hcap_closed.preimage (continuous_subtype_val.const_smul R)).measurableSet
      have hcomp_cap : IsCompact ((fun z : S d => R • z.1) ⁻¹' eaBall d (R⁻¹ • x) FLI R W) :=
        (hcap_closed.preimage (continuous_subtype_val.const_smul R)).isCompact
      have hci : IntegrableOn (fun z : S d => opA d (R⁻¹ • x) (R⁻¹ • (R • z.1)) (A (R • z.1)))
          ((fun z : S d => R • z.1) ⁻¹' eaBall d (R⁻¹ • x) FLI R W) (surfMeasure d) :=
        (hF_cont_cap.comp (continuous_subtype_val.const_smul R).continuousOn fun _ h => h).integrableOn_compact hcomp_cap
      exact (hci.integrable_indicator hmeas_cap).congr (Eventually.of_forall fun z => by
        dsimp only [F, Set.indicator]; by_cases hz' : R • z.1 ∈ eaBall d (R⁻¹ • x) FLI R W <;> simp [hz'])
    have hchart_c : ContinuousOn (eaChart d (R⁻¹ • x) FLI R) (Metric.closedBall (0 : Ed d) (c_ea d * R)) := by
      have hsub : eaChart d (R⁻¹ • x) FLI R = fun u => R • frameIso d (R⁻¹ • x) hxhat_norm FLI hFLI_o (eaModel d (R⁻¹ • u)) :=
        funext fun u => eaChart_eq_scale_frame d (R⁻¹ • x) hxhat_norm FLI hFLI_o hR u
      rw [hsub]
      refine ((frameIso d (R⁻¹ • x) hxhat_norm FLI hFLI_o).continuous.const_smul R).comp_continuousOn
        ((eaModel_contDiffOn d hd).continuousOn.comp (continuous_const_smul R⁻¹).continuousOn fun u hu => ?_)
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_iff₀ hR]
      have : ‖u‖ ≤ c_ea d * R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      unfold c_ea at this; nlinarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)]
    have hF_int_ed : IntegrableOn (fun u => F (eaChart d (R⁻¹ • x) FLI R u)) (Metric.ball (0 : Ed d) (c_ea d * R)) volume := by
      have hci : IntegrableOn (fun u => opA d (R⁻¹ • x) (R⁻¹ • eaChart d (R⁻¹ • x) FLI R u) (A (eaChart d (R⁻¹ • x) FLI R u)))
          (Metric.closedBall (0 : Ed d) W) volume :=
        (hF_cont_cap.comp (hchart_c.mono (Metric.closedBall_subset_closedBall hW_lt.le)) fun u hu => ⟨u, hu, rfl⟩).integrableOn_compact
          (isCompact_closedBall _ _)
      have hmem_iff : ∀ u ∈ Metric.ball (0 : Ed d) (c_ea d * R),
          eaChart d (R⁻¹ • x) FLI R u ∈ eaBall d (R⁻¹ • x) FLI R W ↔ u ∈ Metric.closedBall (0 : Ed d) W := fun u hu => by
        constructor
        · rintro ⟨v, hv, hvu⟩
          have h1 := eaChartInv_eaChart d hd (R⁻¹ • x) hFLI_o hR (Metric.ball_subset_closedBall hu)
          have h2 := eaChartInv_eaChart d hd (R⁻¹ • x) hFLI_o hR (Metric.closedBall_subset_closedBall hW_lt.le hv)
          rw [← h1, ← hvu, h2]; exact hv
        · exact fun huW => ⟨u, huW, rfl⟩
      exact ((hci.integrable_indicator measurableSet_closedBall).integrableOn).congr_fun (fun u hu => by
        dsimp only [F, Set.indicator]; rw [hmem_iff u hu])
        measurableSet_ball
    have hvec_pull : R ^ d • ∫ z : S d, F (R • z.1) ∂(surfMeasure d) =
        ∫ u in Metric.ball (0 : Ed d) (c_ea d * R), F (eaChart d (R⁻¹ • x) FLI R u) := by
      refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
      let φ : (Amb d →L[ℝ] Amb d) →L[ℝ] ℝ := (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ (Amb d) v)
      have h1 : φ (R ^ d • ∫ z : S d, F (R • z.1) ∂(surfMeasure d)) =
          R ^ d * ∫ z : S d, φ (F (R • z.1)) ∂(surfMeasure d) := by
        rw [map_smul, smul_eq_mul, ← φ.integral_comp_comm hF_int_sph]
      have h2 : φ (∫ u in Metric.ball (0 : Ed d) (c_ea d * R), F (eaChart d (R⁻¹ • x) FLI R u)) =
          ∫ u in Metric.ball (0 : Ed d) (c_ea d * R), φ (F (eaChart d (R⁻¹ • x) FLI R u)) :=
        (φ.integral_comp_comm hF_int_ed).symm
      rw [real_inner_comm w, real_inner_comm w]
      change φ (R ^ d • ∫ z : S d, F (R • z.1) ∂(surfMeasure d)) =
        φ (∫ u in Metric.ball (0 : Ed d) (c_ea d * R), F (eaChart d (R⁻¹ • x) FLI R u))
      rw [h1, h2]
      exact eaChart_toSphere_integral_of_support d hd hxhat_norm hFLI_o hR (f := fun y => φ (F y))
        fun y hy => by rw [hF_supp y hy, map_zero]
    rw [hvec_pull]
    have hrestrict : ∫ u in Metric.ball (0 : Ed d) (c_ea d * R), F (eaChart d (R⁻¹ • x) FLI R u) =
        ∫ u in Metric.closedBall (0 : Ed d) W, opA d (R⁻¹ • x) (R⁻¹ • eaChart d (R⁻¹ • x) FLI R u)
          (A (eaChart d (R⁻¹ • x) FLI R u)) := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      by_cases huW : u ∈ Metric.closedBall (0 : Ed d) W
      · have hub : u ∈ Metric.ball (0 : Ed d) (c_ea d * R) := Metric.closedBall_subset_ball hW_lt huW
        have hmem_b : eaChart d (R⁻¹ • x) FLI R u ∈ eaBall d (R⁻¹ • x) FLI R W := ⟨u, huW, rfl⟩
        simp only [Set.indicator_of_mem huW, Set.indicator_of_mem hub, F, hmem_b, ite_true]
      · rw [Set.indicator_of_notMem huW]
        by_cases hub : u ∈ Metric.ball (0 : Ed d) (c_ea d * R)
        · have hnot : eaChart d (R⁻¹ • x) FLI R u ∉ eaBall d (R⁻¹ • x) FLI R W := by
            rintro ⟨v, hv, hvu⟩
            have h1 := eaChartInv_eaChart d hd (R⁻¹ • x) hFLI_o hR (Metric.ball_subset_closedBall hub)
            have h2 := eaChartInv_eaChart d hd (R⁻¹ • x) hFLI_o hR (Metric.closedBall_subset_closedBall hW_lt.le hv)
            exact huW (by rw [← h1, ← hvu, h2]; exact hv)
          simp only [Set.indicator_of_mem hub, F, hnot, ite_false]
        · rw [Set.indicator_of_notMem hub]
    rw [hrestrict]
    have hnt : Nontrivial (Ed d) := ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h => by
      have := congr_fun (congr_arg WithLp.ofLp h) ⟨0, by omega⟩; simp at this⟩
    have hae_eq : (Metric.ball (0 : Ed d) W : Set (Ed d)) =ᵐ[volume] Metric.closedBall (0 : Ed d) W := by
      rw [ae_eq_set, Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, Metric.closedBall_sdiff_ball]
      exact ⟨by simp, Measure.addHaar_sphere volume (0 : Ed d) W⟩
    rw [← setIntegral_congr_set hae_eq]
    refine setIntegral_congr_fun measurableSet_ball fun u _ => ?_
    have hq_eq : eaChart d (R⁻¹ • x) FLI R u = R • eaChartCLM d (R⁻¹ • x) (smoothFrame (R⁻¹ • x0) U0 (R⁻¹ • x)) 1 (R⁻¹ • u) := by
      rw [eaChart_scale (R⁻¹ • x) FLI hR u]; rfl
    rw [hq_eq, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

lemma ballAvgOp_isSymmTan {d : ℕ} {R T W : ℝ} {x0 : Amb d} {U0 : Ed d →ₗᵢ[ℝ] Amb d}
    {A : Amb d → (Amb d →L[ℝ] Amb d)} (hR : 0 < R) {x : Amb d} (hx : ‖x‖ = R) :
    IsSymmTan R x (ballAvgOp d R x0 U0 T W A x) := by
  have : CompleteSpace (Amb d →L[ℝ] Amb d) := completeSpace_clm_amb d
  have hx_ne : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; linarith
  have hxhat : unitize x = R⁻¹ • x := by dsimp only [unitize]; rw [hx]
  have hx1 : ‖unitize x‖ = 1 := unitize_norm hx_ne
  simp only [ballAvgOp, hx_ne, ite_false]
  refine isSymmTan_smul _ ?_
  set f : Ed d → (Amb d →L[ℝ] Amb d) := fun u =>
    let q := eaChartCLM d (unitize x) (smoothFrame (unitize x0) U0 (unitize x)) 1 (R⁻¹ • u)
    opA d (unitize x) q (A (R • q))
  by_cases hint : IntegrableOn f (Metric.ball (0 : Ed d) W) volume
  · refine ⟨fun u v => ?_, ?_⟩
    · let φ₁ : (Amb d →L[ℝ] Amb d) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (Amb d) u)
      let φ₂ : (Amb d →L[ℝ] Amb d) →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Amb d) v)
      rw [real_inner_comm v]
      change φ₁ (∫ w in Metric.ball (0 : Ed d) W, f w) = φ₂ (∫ w in Metric.ball (0 : Ed d) W, f w)
      rw [← φ₁.integral_comp_comm hint, ← φ₂.integral_comp_comm hint]
      exact setIntegral_congr_fun measurableSet_ball fun w _ => by
        dsimp only [φ₁, φ₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply]
        rw [real_inner_comm (f w u) v]; exact (opA_isSymmTan hx1 _).1 u v
    · let ev : (Amb d →L[ℝ] Amb d) →L[ℝ] Amb d := ContinuousLinearMap.apply ℝ (Amb d) x
      change ev (∫ w in Metric.ball (0 : Ed d) W, f w) = 0
      rw [← ev.integral_comp_comm hint]
      refine setIntegral_eq_zero_of_forall_eq_zero fun w _ => ?_
      have hx_eq : x = R • unitize x := by rw [hxhat, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      change f w x = 0; rw [hx_eq, map_smul, (opA_isSymmTan hx1 _).2, smul_zero]
  · rw [integral_undef hint]; exact isSymmTan_zero R x

lemma radExt_sub_ballAvgOp_supp {d : ℕ} {R T W : ℝ} {x0 : Amb d} {U0 : Ed d →ₗᵢ[ℝ] Amb d}
    {A : Amb d → (Amb d →L[ℝ] Amb d)} (hR : 0 < R) (hT : 0 < T) :
    (∀ x : Amb d, 4 * T < ‖x - x0‖ → radExt R x0 T A x - ballAvgOp d R x0 U0 T W A x = 0) ∧
    (∀ x : Amb d, ‖x‖ = R → IsSymmTan R x (A x) →
      IsSymmTan R x (radExt R x0 T A x - ballAvgOp d R x0 U0 T W A x)) := by
  refine ⟨fun x hx => ?_, fun x hx hA => ?_⟩
  · have hchi : stressChi (‖x - x0‖ / (2 * T)) = 0 :=
      stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith)
    by_cases hx0 : x = 0
    · ext v; simp [radExt, ballAvgOp, hx0]
    · ext v; simp [radExt, ballAvgOp, hx0, hchi]
  · have hx_ne : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; linarith
    have hrad : IsSymmTan R x (radExt R x0 T A x) := by
      simp only [radExt, hx_ne, ite_false, hx, div_self hR.ne', one_smul]; exact isSymmTan_smul _ hA
    exact isSymmTan_sub hrad (ballAvgOp_isSymmTan hR hx)

private lemma radExt_contDiff_bounds_std {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R T B : ℝ} {A : Amb d → (Amb d →L[ℝ] Amb d)},
      0 < R → 1 ≤ T → T ≤ c_geom d * R → 0 ≤ B →
      ContDiff ℝ ((m : ℕ) : ℕ∞) A →
      (∀ j ≤ m, ∀ y : Amb d, ‖iteratedFDeriv ℝ j A y‖ ≤ B * T ^ (-(j : ℝ))) →
      ContDiff ℝ ((m : ℕ) : ℕ∞) (radExt R (R • z0 d) T A) ∧
      ∀ j ≤ m, ∀ x : Amb d, ‖iteratedFDeriv ℝ j (radExt R (R • z0 d) T A) x‖ ≤ C * B * T ^ (-(j : ℝ)) := by
  obtain ⟨Cu, hCu1, hu_bd⟩ := unitize_iteratedFDeriv_bound d m
  obtain ⟨Cchi, hCchi1, hchi_bd⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) m
  set C : ℝ := (2 ^ m : ℝ) * Cchi * ((m.factorial : ℝ) * Cu ^ m)
  refine ⟨C, by positivity, fun {R T B A} hR hT1 hTR hB hA_cd hA_bd => ?_⟩
  have hT_pos : 0 < T := by linarith
  have hTR1 : T ≤ R := by unfold c_geom at hTR; nlinarith [c_ea'_le_eighth d hd]
  have h5T : 5 * T ≤ R / 4 := by unfold c_geom at hTR; nlinarith [c_ea'_le_eighth d hd]
  have hΩ_ne : ∀ y ∈ Metric.ball (R • z0 d) (5 * T), y ≠ 0 := fun y hy => by
    have h1 : ‖y - R • z0 d‖ < 5 * T := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    intro h0; rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hR, z0_norm, mul_one] at h1; linarith
  have hchi_cd : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun y : Amb d => stressChi (‖y - R • z0 d‖ / (2 * T))) :=
    (radial_cutoff_contDiff (R • z0 d) (2 * T)).of_le (by exact_mod_cast le_top)
  have hchi_b : ∀ j ≤ m, ∀ y : Amb d, ‖iteratedFDeriv ℝ j (fun z => stressChi (‖z - R • z0 d‖ / (2 * T))) y‖ ≤ Cchi * T ^ (-(j : ℝ)) := fun j hj y => by
    refine (hchi_bd (R • z0 d) (2 * T) (by positivity) j hj y).trans ?_
    have hpow : (2 * T) ^ (-(j : ℝ)) ≤ T ^ (-(j : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hT_pos.le, Real.rpow_natCast, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hT_pos j) (pow_le_pow_left₀ hT_pos.le (by linarith) j)
    exact mul_le_mul_of_nonneg_left hpow (by linarith)
  have hrad_cd : ContDiff ℝ ((m : ℕ) : ℕ∞) (radExt R (R • z0 d) T A) := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : ‖x - R • z0 d‖ < 5 * T
    · have hxb : x ∈ Metric.ball (R • z0 d) (5 * T) := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hev : radExt R (R • z0 d) T A =ᶠ[𝓝 x] fun y => stressChi (‖y - R • z0 d‖ / (2 * T)) • A (R • unitize y) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hxb) fun y hy => by
          simp only [radExt, hΩ_ne y hy, ite_false, unitize, smul_smul, div_eq_mul_inv]
      refine ((hchi_cd.contDiffAt.smul (hA_cd.contDiffAt.comp x
        (((unitize_contDiffOn.contDiffAt (isOpen_ne.mem_nhds (hΩ_ne x hxb))).const_smul R).of_le
          (by exact_mod_cast le_top))))).congr_of_eventuallyEq hev
    · push Not at hx
      have hev : radExt R (R • z0 d) T A =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
          (show 4 * T < ‖x - R • z0 d‖ by linarith)) fun y hy => by
          change 4 * T < ‖y - R • z0 d‖ at hy
          dsimp only [radExt]; split_ifs with h0
          · rfl
          · have h0' : stressChi (‖y - R • z0 d‖ / (2 * T)) = 0 :=
              stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith)
            rw [h0']; ext v; simp
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨hrad_cd, fun j hj x => ?_⟩
  by_cases hx : 4 * T < ‖x - R • z0 d‖
  · have hev : radExt R (R • z0 d) T A =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hx) fun y hy => by
        change 4 * T < ‖y - R • z0 d‖ at hy
        dsimp only [radExt]; split_ifs with h0
        · rfl
        · have h0' : stressChi (‖y - R • z0 d‖ / (2 * T)) = 0 :=
            stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith)
          rw [h0']; ext v; simp
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    cases j with
    | zero => simp; positivity
    | succ j' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; positivity
  · push Not at hx
    have hxb : x ∈ Metric.ball (R • z0 d) (5 * T) := by rw [Metric.mem_ball, dist_eq_norm]; linarith
    have hev : radExt R (R • z0 d) T A =ᶠ[𝓝 x] fun y => stressChi (‖y - R • z0 d‖ / (2 * T)) • A (R • unitize y) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hxb) fun y hy => by
        simp only [radExt, hΩ_ne y hy, ite_false, unitize, smul_smul, div_eq_mul_inv]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    have hAu_cd : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun y => A (R • unitize y)) (Metric.ball (R • z0 d) (5 * T)) :=
      hA_cd.contDiffOn.comp (((unitize_contDiffOn.mono hΩ_ne).const_smul R).of_le (by exact_mod_cast le_top)) (Set.mapsTo_univ _ _)
    have hAu_bd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun y => A (R • unitize y)) x‖ ≤ ((m.factorial : ℝ) * B * Cu ^ m) * T ^ (-(i : ℝ)) := fun i hi => by
      have hcomp := norm_iteratedFDeriv_comp_rescaled (g := A) (f := fun y => R • unitize y)
        Metric.isOpen_ball isOpen_univ (Set.mapsTo_univ _ _) hxb hA_cd.contDiffOn
        (((unitize_contDiffOn.mono hΩ_ne).const_smul R).of_le (by exact_mod_cast le_top)) (by exact_mod_cast hi)
        hT_pos hB hCu1 (fun l hl => hA_bd l (by omega) _) (fun l hl1 hli => by
          rw [iteratedFDeriv_const_smul_apply' (i := l) (a := R) (x := x)
            ((unitize_contDiffOn.contDiffAt (isOpen_ne.mem_nhds (hΩ_ne x hxb))).of_le (by simp)),
            norm_smul, Real.norm_eq_abs, abs_of_pos hR]
          have h1 := hu_bd hR (x := x) (by linarith) l (by omega)
          have hRpow : R * R ^ (-(l : ℝ)) = R ^ (1 - (l : ℝ)) := by
            rw [Real.rpow_sub hR, Real.rpow_one, Real.rpow_neg hR.le, div_eq_mul_inv]
          have hRT : R ^ (1 - (l : ℝ)) ≤ T ^ (1 - (l : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hT_pos hTR1 (by have : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl1; linarith)
          calc R * ‖iteratedFDeriv ℝ l unitize x‖ ≤ R * (Cu * R ^ (-(l : ℝ))) := mul_le_mul_of_nonneg_left h1 hR.le
            _ = Cu * R ^ (1 - (l : ℝ)) := by rw [← hRpow]; ring
            _ ≤ Cu * T ^ (1 - (l : ℝ)) := mul_le_mul_of_nonneg_left hRT (by linarith))
      refine hcomp.trans ?_
      have hfac : (i.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
      have hpow : Cu ^ i ≤ Cu ^ m := pow_le_pow_right₀ hCu1 hi
      gcongr
    have hsm := norm_iteratedFDerivWithin_bilin_rescaled (ContinuousLinearMap.lsmul ℝ ℝ (E := Amb d →L[ℝ] Amb d))
      Metric.isOpen_ball hxb hT_pos (by linarith) (by positivity) hchi_cd.contDiffOn hAu_cd
      (fun i hi => hchi_b i hi x) hAu_bd hj
    have hlsm : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Amb d →L[ℝ] Amb d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L => by rw [one_mul]; simp [norm_smul]
    exact hsm.trans (by
      have hnn : 0 ≤ (2 ^ m : ℝ) * Cchi * ((m.factorial : ℝ) * B * Cu ^ m) := by positivity
      calc _ ≤ (1 * (2 ^ m : ℝ) * Cchi * ((m.factorial : ℝ) * B * Cu ^ m)) * T ^ (-(j : ℝ)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = C * B * T ^ (-(j : ℝ)) := by dsimp only [C]; ring)

private lemma conj_equiv_norm_iteratedFDeriv {d : ℕ} (J : Amb d ≃ₗᵢ[ℝ] Amb d)
    (f : Amb d → (Amb d →L[ℝ] Amb d)) (j : ℕ) (x : Amb d) :
    ‖iteratedFDeriv ℝ j (fun y => J.toContinuousLinearMap.comp ((f (J.symm y)).comp J.symm.toContinuousLinearMap)) x‖ =
      ‖iteratedFDeriv ℝ j f (J.symm x)‖ := by
  let C_J : (Amb d →L[ℝ] Amb d) ≃ₗᵢ[ℝ] (Amb d →L[ℝ] Amb d) :=
    { toFun := fun L => J.toContinuousLinearMap.comp (L.comp J.symm.toContinuousLinearMap)
      invFun := fun L => J.symm.toContinuousLinearMap.comp (L.comp J.toContinuousLinearMap)
      map_add' := fun _ _ => by ext u; simp
      map_smul' := fun _ _ => by ext u; simp
      left_inv := fun _ => by ext u; simp
      right_inv := fun _ => by ext u; simp
      norm_map' := fun L => by
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun u => ?_
          change ‖J (L (J.symm u))‖ ≤ ‖L‖ * ‖u‖; rw [J.norm_map, ← J.symm.norm_map u]; exact L.le_opNorm _
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
          have h1 := (J.toContinuousLinearMap.comp (L.comp J.symm.toContinuousLinearMap)).le_opNorm (J u)
          change ‖J (L (J.symm (J u)))‖ ≤ _ at h1; rwa [J.symm_apply_apply, J.norm_map, J.norm_map] at h1 }
  change ‖iteratedFDeriv ℝ j (⇑C_J ∘ (f ∘ ⇑J.symm)) x‖ = _
  rw [C_J.norm_iteratedFDeriv_comp_left, J.symm.norm_iteratedFDeriv_comp_right]

private lemma ballAvgOp_std_integrand_integrable {d : ℕ} (hd : 2 ≤ d)
    {R T W : ℝ} {A_std : Amb d → (Amb d →L[ℝ] Amb d)} {y : Amb d}
    (hR : 0 < R) (hW1 : 1 ≤ W) (hWT : 4 * W ≤ T) (hTR : T ≤ c_geom d * R)
    (hA_cont : Continuous A_std) (hy : ‖y - R • z0 d‖ ≤ 4 * T) :
    IntegrableOn (fun u =>
      let q := eaChartCLM d (unitize y) (smoothFrame (z0 d) (U0 d) (unitize y)) 1 (R⁻¹ • u)
      opA d (unitize y) q (A_std (R • q))) (Metric.ball (0 : Ed d) W) volume ∧
    (∀ u ∈ Metric.ball (0 : Ed d) W,
      let q := eaChartCLM d (unitize y) (smoothFrame (z0 d) (U0 d) (unitize y)) 1 (R⁻¹ • u)
      ‖q‖ = 1 ∧ ‖unitize y - q‖ < c_ea' d) := by
  have : CompleteSpace (Amb d →L[ℝ] Amb d) := completeSpace_clm_amb d
  have hc'_pos := c_ea'_pos d hd
  have hc'_le := c_ea'_le_eighth d hd
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hR, z0_norm, mul_one] at hy
    unfold c_geom at hTR; nlinarith
  have hy_u : ‖unitize y - z0 d‖ ≤ 3 * c_ea' d / 16 := by
    rw [← unitize_smul_pos (inv_pos.mpr hR) y]
    have h1 : ‖R⁻¹ • y - z0 d‖ ≤ 4 * T / R := by
      rw [show R⁻¹ • y - z0 d = R⁻¹ • (y - R • z0 d) by rw [smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hy hR.le
    have h2 := unitize_sub_norm_le (z0_norm d) (smul_ne_zero (inv_ne_zero hR.ne') hy_ne)
    have h3 : 2 * (4 * T / R) ≤ 3 * c_ea' d / 16 := by rw [← mul_div_assoc, div_le_iff₀ hR]; unfold c_geom at hTR; nlinarith
    linarith
  have hy_u1 : ‖unitize y - z0 d‖ < 1 := by linarith
  let FLI := smoothFrameLI (z0_norm d) (U0_orth_z0 d) hy_u1
  have hFLI_o : ∀ w, ⟪FLI w, unitize y⟫_ℝ = 0 := fun w => by
    change ⟪smoothFrame (z0 d) (U0 d) (unitize y) w, unitize y⟫_ℝ = 0
    simpa [unitize_of_norm_one (unitize_norm hy_ne)] using smoothFrame_ortho (z0_norm d) (U0_orth_z0 d) hy_u1 w
  have hW_lt_c : W < c_ea d * R := by unfold c_geom c_ea' at hTR; nlinarith [c_ea_pos d hd]
  have hq_info : ∀ u ∈ Metric.closedBall (0 : Ed d) W,
      let q := eaChartCLM d (unitize y) (smoothFrame (z0 d) (U0 d) (unitize y)) 1 (R⁻¹ • u)
      ‖q‖ = 1 ∧ ‖q - z0 d‖ < c_ea' d / 4 ∧ ‖unitize y - q‖ < c_ea' d := fun u hu => by
    have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hq_c : eaChartCLM d (unitize y) (smoothFrame (z0 d) (U0 d) (unitize y)) 1 (R⁻¹ • u) =
        eaChart d (unitize y) FLI 1 (R⁻¹ • u) := rfl
    have hvn : ‖R⁻¹ • u‖ ≤ W / R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right huW hR.le
    have hvc : ‖R⁻¹ • u‖ ≤ c_ea d * 1 := by
      have : W / R < c_ea d := (div_lt_iff₀ hR).mpr hW_lt_c; linarith
    have hqn : ‖eaChart d (unitize y) FLI 1 (R⁻¹ • u)‖ = 1 := eaChart_norm d hd (unitize_norm hy_ne) hFLI_o one_pos
      (by unfold c_ea at hvc; linarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)])
    have hbil := (eaChart_bilipschitz d hd (unitize_norm hy_ne) hFLI_o one_pos
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hvc)
      (Metric.mem_closedBall_self (by linarith [c_ea_pos d hd]))).2
    rw [sub_zero, eaChart_zero d hd, one_smul] at hbil
    have h2WR : 2 * (W / R) ≤ c_ea' d / 128 := by rw [← mul_div_assoc, div_le_iff₀ hR]; unfold c_geom at hTR; nlinarith
    have htri : ‖eaChart d (unitize y) FLI 1 (R⁻¹ • u) - z0 d‖ ≤
        ‖eaChart d (unitize y) FLI 1 (R⁻¹ • u) - unitize y‖ + ‖unitize y - z0 d‖ := by
      have := norm_add_le (eaChart d (unitize y) FLI 1 (R⁻¹ • u) - unitize y) (unitize y - z0 d)
      simpa [sub_add_sub_cancel] using this
    rw [hq_c]; refine ⟨hqn, by linarith, by rw [norm_sub_rev]; linarith⟩
  have hq_cont : ContinuousOn (fun u : Ed d =>
      eaChartCLM d (unitize y) (smoothFrame (z0 d) (U0 d) (unitize y)) 1 (R⁻¹ • u))
      (Metric.closedBall (0 : Ed d) W) := by
    have heq : ∀ u : Ed d, eaChartCLM d (unitize y) (smoothFrame (z0 d) (U0 d) (unitize y)) 1 (R⁻¹ • u) =
        frameIso d (unitize y) (unitize_norm hy_ne) FLI hFLI_o (eaModel d (R⁻¹ • u)) := fun u => by
      change eaChart d (unitize y) FLI 1 (R⁻¹ • u) = _
      rw [eaChart_eq_scale_frame d (unitize y) (unitize_norm hy_ne) FLI hFLI_o one_pos (R⁻¹ • u), inv_one, one_smul, one_smul]
    simp_rw [heq]
    refine (frameIso d (unitize y) (unitize_norm hy_ne) FLI hFLI_o).continuous.comp_continuousOn
      ((eaModel_contDiffOn d hd).continuousOn.comp (continuous_const_smul R⁻¹).continuousOn fun u hu => ?_)
    have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_iff₀ hR]
    unfold c_ea at hW_lt_c; nlinarith [Real.sqrt_pos.mpr (delta_ea_pos d hd)]
  have hop_cont : ContinuousOn (fun u : Ed d =>
      let q := eaChartCLM d (unitize y) (smoothFrame (z0 d) (U0 d) (unitize y)) 1 (R⁻¹ • u)
      opA d (unitize y) q (A_std (R • q))) (Metric.closedBall (0 : Ed d) W) :=
    continuousOn_opA_std hd (by linarith) hq_cont (fun u hu => (hq_info u hu).1) (fun u hu => (hq_info u hu).2.1)
      (hA_cont.comp_continuousOn (hq_cont.const_smul R))
  exact ⟨(hop_cont.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall,
    fun u hu => let h := hq_info u (Metric.ball_subset_closedBall hu); ⟨h.1, h.2.2⟩⟩

private lemma ballAvgOp_conj_std {d : ℕ} (hd : 2 ≤ d)
    {R T W : ℝ} {x0 : Amb d} {U : Ed d →ₗᵢ[ℝ] Amb d} {A : Amb d → (Amb d →L[ℝ] Amb d)}
    (hR : 0 < R) (hz0_n : ‖R⁻¹ • x0‖ = 1) (hU : ∀ u, ⟪U u, R⁻¹ • x0⟫_ℝ = 0)
    (hW1 : 1 ≤ W) (hWT : 4 * W ≤ T) (hTR : T ≤ c_geom d * R) (hA_cont : Continuous A)
    (y : Amb d) :
    let J := frameIso d (R⁻¹ • x0) hz0_n U hU
    let A_std : Amb d → (Amb d →L[ℝ] Amb d) := fun z =>
      J.symm.toContinuousLinearMap.comp ((A (J z)).comp J.toContinuousLinearMap)
    ballAvgOp d R x0 U T W A y =
      J.toContinuousLinearMap.comp ((ballAvgOp d R (R • z0 d) (U0 d) T W A_std (J.symm y)).comp J.symm.toContinuousLinearMap) := by
  have : CompleteSpace (Amb d →L[ℝ] Amb d) := completeSpace_clm_amb d
  intro J A_std
  have hT_pos : 0 < T := by linarith
  have hJ_x0 : J (R • z0 d) = x0 := by
    rw [map_smul, frameIso_apply_z0 d (R⁻¹ • x0) hz0_n U hU, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hJ_U0 : J.toLinearIsometry.comp (U0 d) = U :=
    LinearIsometry.ext fun u => frameIso_apply_U0 d (R⁻¹ • x0) hz0_n U hU u
  have hAstd_cont : Continuous A_std :=
    ((ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb d) J.symm.toContinuousLinearMap).continuous).comp
      ((((ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb d)).flip J.toContinuousLinearMap).continuous).comp
        (hA_cont.comp J.continuous))
  dsimp only [ballAvgOp]
  by_cases hy0 : y = 0
  · subst hy0; ext v; simp
  · have hJy0 : J.symm y ≠ 0 := fun h => hy0 (by simpa using congr_arg J h)
    have hdist : ‖J.symm y - R • z0 d‖ = ‖y - x0‖ := by
      rw [← J.norm_map, map_sub, J.apply_symm_apply, hJ_x0]
    simp only [hy0, hJy0, ite_false, hdist, unitize_smul_pos hR (z0 d), unitize_of_norm_one (z0_norm d)]
    by_cases hfar : 4 * T < ‖y - x0‖
    · have h0 : stressChi (‖y - x0‖ / (2 * T)) = 0 :=
        stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith)
      ext v; simp [h0]
    · push Not at hfar
      let C_J : (Amb d →L[ℝ] Amb d) →L[ℝ] (Amb d →L[ℝ] Amb d) :=
        (ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb d) J.toContinuousLinearMap).comp
          ((ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb d)).flip J.symm.toContinuousLinearMap)
      have hCJ_app : ∀ L, C_J L = J.toContinuousLinearMap.comp (L.comp J.symm.toContinuousLinearMap) := fun _ => rfl
      rw [← hCJ_app, map_smul]; congr 1
      have hJx_cb : ‖J.symm y - R • z0 d‖ ≤ 4 * T := by rw [hdist]; exact hfar
      have hunit_x0 : unitize x0 = J (z0 d) := by
        rw [← hJ_x0, map_smul, unitize_smul_pos hR (J (z0 d)),
          unitize_of_norm_one (by rw [J.norm_map]; exact z0_norm d)]
      have hunit_y : unitize y = J (unitize (J.symm y)) := by
        conv_lhs => rw [← J.apply_symm_apply y]
        simp [unitize, map_smul]
      have hsf : smoothFrame (unitize x0) U (unitize y) =
          J.toContinuousLinearMap.comp (smoothFrame (z0 d) (U0 d) (unitize (J.symm y))) := by
        rw [hunit_x0, hunit_y, ← hJ_U0]; exact smoothFrame_equivariant _ _ J _
      obtain ⟨hint_std, hq_std⟩ := ballAvgOp_std_integrand_integrable hd hR hW1 hWT hTR hAstd_cont hJx_cb
      rw [← C_J.integral_comp_comm hint_std]
      refine setIntegral_congr_fun measurableSet_ball fun u hu => ?_
      set q0 := eaChartCLM d (unitize (J.symm y)) (smoothFrame (z0 d) (U0 d) (unitize (J.symm y))) 1 (R⁻¹ • u)
      have hqJ : eaChartCLM d (unitize y) (smoothFrame (unitize x0) U (unitize y)) 1 (R⁻¹ • u) = J q0 := by
        dsimp only [q0, eaChartCLM]; rw [hsf, hunit_y]
        simp only [ContinuousLinearMap.comp_apply, map_add, map_smul]; rfl
      obtain ⟨hq0_n, hpq0⟩ := hq_std u hu
      rw [hqJ, hunit_y, hCJ_app, ← opA_equivariant hd hq0_n hpq0 J (A_std (R • q0))]
      congr 1; dsimp only [A_std]; rw [map_smul]; ext v; simp

theorem radExt_sub_ballAvgOp_deriv_bounds {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R T W B : ℝ} {x0 : Amb d} {U0 : Ed d →ₗᵢ[ℝ] Amb d} {A : Amb d → (Amb d →L[ℝ] Amb d)},
        0 < R → ‖x0‖ = R → (∀ u, ⟪U0 u, R⁻¹ • x0⟫_ℝ = 0) →
        1 ≤ W → 4 * W ≤ T → T ≤ c_geom d * R → 0 ≤ B →
        ContDiff ℝ ((m : ℕ) : ℕ∞) A →
        (∀ y : Amb d, ‖y‖ = R → IsSymmTan R y (A y)) →
        (∀ j ≤ m, ∀ y : Amb d, ‖iteratedFDeriv ℝ j A y‖ ≤ B * T ^ (-(j : ℝ))) →
        ContDiff ℝ ((m : ℕ) : ℕ∞) (fun x => radExt R x0 T A x - ballAvgOp d R x0 U0 T W A x) ∧
        ∀ j ≤ m, ∀ x : Amb d,
          ‖iteratedFDeriv ℝ j (fun y => radExt R x0 T A y - ballAvgOp d R x0 U0 T W A y) x‖ ≤
            C * (B * (W / T)) * W ^ (-(j : ℝ)) := by
  have : CompleteSpace (Amb d →L[ℝ] Amb d) := completeSpace_clm_amb d
  obtain ⟨C_rad, hCrad, hrad_std⟩ := radExt_contDiff_bounds_std hd m
  obtain ⟨C_int, C_lip, hCint, hClip, hball_std⟩ := ballAvgOp_contDiff_bounds_std hd m
  set C : ℝ := max (C_rad + C_int) C_lip
  refine ⟨C, by positivity, fun {R T W B x0 U A} hR hx0 hU hW1 hWT hTR hB hA_cd hA_sym hA_bd => ?_⟩
  have hW_pos : 0 < W := by linarith
  have hT_pos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hz0_n : ‖R⁻¹ • x0‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hx0, inv_mul_cancel₀ hR.ne']
  let J := frameIso d (R⁻¹ • x0) hz0_n U hU
  have hJ_x0 : J (R • z0 d) = x0 := by
    rw [map_smul, frameIso_apply_z0 d (R⁻¹ • x0) hz0_n U hU, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  let A_std : Amb d → (Amb d →L[ℝ] Amb d) := fun y =>
    J.symm.toContinuousLinearMap.comp ((A (J y)).comp J.toContinuousLinearMap)
  have hAstd_cd : ContDiff ℝ ((m : ℕ) : ℕ∞) A_std :=
    contDiff_const.clm_comp ((hA_cd.comp J.toContinuousLinearMap.contDiff).clm_comp contDiff_const)
  have hAstd_bd : ∀ j ≤ m, ∀ y : Amb d, ‖iteratedFDeriv ℝ j A_std y‖ ≤ B * T ^ (-(j : ℝ)) := fun j hj y => by
    have h1 := conj_equiv_norm_iteratedFDeriv J.symm A j y
    simpa [A_std] using h1.le.trans (hA_bd j hj (J y))
  obtain ⟨hrad_cd, hrad_bd⟩ := hrad_std hR hT1 hTR hB hAstd_cd hAstd_bd
  obtain ⟨hball_cd, hball_bd, hball_lip⟩ := hball_std hR hW1 hWT hTR hB hAstd_cd hAstd_bd
  have hrad_conj : ∀ y : Amb d, radExt R x0 T A y =
      J.toContinuousLinearMap.comp ((radExt R (R • z0 d) T A_std (J.symm y)).comp J.symm.toContinuousLinearMap) := fun y => by
    dsimp only [radExt, A_std]
    by_cases hy0 : y = 0
    · subst hy0; ext v; simp
    · have hJy0 : J.symm y ≠ 0 := fun h => hy0 (by simpa using congr_arg J h)
      have hdist : ‖J.symm y - R • z0 d‖ = ‖y - x0‖ := by
        rw [← J.norm_map, map_sub, J.apply_symm_apply, hJ_x0]
      simp only [hy0, hJy0, ite_false, hdist, J.symm.norm_map, map_smul, J.apply_symm_apply]
      ext v; simp
  have hball_conj : ∀ y : Amb d, ballAvgOp d R x0 U T W A y =
      J.toContinuousLinearMap.comp ((ballAvgOp d R (R • z0 d) (U0 d) T W A_std (J.symm y)).comp J.symm.toContinuousLinearMap) :=
    fun y => ballAvgOp_conj_std hd hR hz0_n hU hW1 hWT hTR hA_cd.continuous y
  have hdiff_conj : (fun y => radExt R x0 T A y - ballAvgOp d R x0 U T W A y) =
      fun y => J.toContinuousLinearMap.comp (((fun z => radExt R (R • z0 d) T A_std z -
        ballAvgOp d R (R • z0 d) (U0 d) T W A_std z) (J.symm y)).comp J.symm.toContinuousLinearMap) :=
    funext fun y => by rw [hrad_conj y, hball_conj y]; ext v; simp
  refine ⟨by
    rw [hdiff_conj]
    exact contDiff_const.clm_comp
      (((hrad_cd.sub hball_cd).comp J.symm.toContinuousLinearMap.contDiff).clm_comp contDiff_const),
    fun j hj x => ?_⟩
  rw [hdiff_conj, conj_equiv_norm_iteratedFDeriv J
    (fun z => radExt R (R • z0 d) T A_std z - ballAvgOp d R (R • z0 d) (U0 d) T W A_std z) j x]
  set y : Amb d := J.symm x
  by_cases hj0 : j = 0
  · subst hj0
    rw [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    by_cases hy : 4 * T < ‖y - R • z0 d‖
    · rw [(radExt_sub_ballAvgOp_supp hR hT_pos).1 y hy, norm_zero]; positivity
    · push Not at hy
      have hy_ne : y ≠ 0 := by
        intro h0; rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hR, z0_norm, mul_one] at hy
        unfold c_geom at hTR; nlinarith [c_ea'_le_eighth d hd]
      have hvol_pos : 0 < volume.real (Metric.ball (0 : Ed d) W) := by
        rw [volume_real_ball_ed d 0 hW_pos]; exact mul_pos (pow_pos hW_pos d) (volume_real_unit_ball_ed_pos d)
      have hJc : ∀ v : Amb d, J.toContinuousLinearMap v = J v := fun _ => rfl
      have hJsc : ∀ v : Amb d, J.symm.toContinuousLinearMap v = J.symm v := fun _ => rfl
      have hsym_y : IsSymmTan R (R • unitize y) (A_std (R • unitize y)) := by
        have hJ_n : ‖J (R • unitize y)‖ = R := by
          rw [J.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hR, unitize_norm hy_ne, mul_one]
        have hA_s := hA_sym (J (R • unitize y)) hJ_n
        refine ⟨fun u v => ?_, ?_⟩
        · dsimp only [A_std]; simp only [ContinuousLinearMap.comp_apply, hJc, hJsc]
          rw [← J.inner_map_map, J.apply_symm_apply, hA_s.1, ← J.symm.inner_map_map (J u), J.symm_apply_apply]
        · dsimp only [A_std]; simp only [ContinuousLinearMap.comp_apply, hJc, hJsc, hA_s.2, map_zero]
      set g_u : Ed d → (Amb d →L[ℝ] Amb d) := fun u =>
        let q := eaChartCLM d (unitize y) (smoothFrame (z0 d) (U0 d) (unitize y)) 1 (R⁻¹ • u)
        opA d (unitize y) q (A_std (R • q))
      have hg_int : IntegrableOn g_u (Metric.ball (0 : Ed d) W) volume :=
        (ballAvgOp_std_integrand_integrable hd hR hW1 hWT hTR hAstd_cd.continuous hy).1
      have hrad_sub_eq : radExt R (R • z0 d) T A_std y - ballAvgOp d R (R • z0 d) (U0 d) T W A_std y =
          stressChi (‖y - R • z0 d‖ / (2 * T)) •
            ((volume.real (Metric.ball (0 : Ed d) W))⁻¹ •
              ∫ u in Metric.ball (0 : Ed d) W, (A_std (R • unitize y) - g_u u)) := by
        simp only [radExt, ballAvgOp, hy_ne, ite_false, unitize_smul_pos hR (z0 d), unitize_of_norm_one (z0_norm d),
          show (R / ‖y‖) • y = R • unitize y by dsimp only [unitize]; rw [smul_smul, div_eq_mul_inv]]
        rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) hg_int, setIntegral_const]
        change stressChi (‖y - R • z0 d‖ / (2 * T)) • A_std (R • unitize y) -
            (stressChi (‖y - R • z0 d‖ / (2 * T)) * (volume.real (Metric.ball (0 : Ed d) W))⁻¹) •
              ∫ u in Metric.ball (0 : Ed d) W, g_u u = _
        ext v
        simp only [sub_apply, smul_apply, smul_sub, smul_smul, inv_mul_cancel₀ hvol_pos.ne', one_smul]
      rw [hrad_sub_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (stressChi_nonneg _),
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvol_pos)]
      have hchi_le : stressChi (‖y - R • z0 d‖ / (2 * T)) ≤ 1 := stressChi_le_one _
      have hint_le := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.ball (0 : Ed d) W)
        (C := C_lip * B * (W / T)) measure_ball_lt_top fun u hu => hball_lip hy hu hsym_y hm
      have hClip_le : C_lip ≤ C := le_max_right _ _
      calc stressChi (‖y - R • z0 d‖ / (2 * T)) * ((volume.real (Metric.ball (0 : Ed d) W))⁻¹ *
              ‖∫ u in Metric.ball (0 : Ed d) W, (A_std (R • unitize y) - g_u u)‖)
          ≤ 1 * ((volume.real (Metric.ball (0 : Ed d) W))⁻¹ * ((C_lip * B * (W / T)) * volume.real (Metric.ball (0 : Ed d) W))) :=
            mul_le_mul hchi_le (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvol_pos.le)) (by positivity) zero_le_one
        _ = C_lip * (B * (W / T)) := by field_simp [hvol_pos.ne']
        _ ≤ C * (B * (W / T)) := mul_le_mul_of_nonneg_right hClip_le (by positivity)
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    change ‖iteratedFDeriv ℝ j (radExt R (R • z0 d) T A_std - ballAvgOp d R (R • z0 d) (U0 d) T W A_std) y‖ ≤ _
    rw [iteratedFDeriv_sub_apply (hrad_cd.contDiffAt.of_le (by exact_mod_cast hj)) (hball_cd.contDiffAt.of_le (by exact_mod_cast hj))]
    have htri := norm_sub_le (iteratedFDeriv ℝ j (radExt R (R • z0 d) T A_std) y)
      (iteratedFDeriv ℝ j (ballAvgOp d R (R • z0 d) (U0 d) T W A_std) y)
    have hWT_pow : T ^ (-(j : ℝ)) ≤ (W / T) * W ^ (-(j : ℝ)) := by
      have h1 : T ^ (-(j : ℝ)) = T⁻¹ * T ^ (-((j - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hT_pos]; congr 1; rw [Nat.cast_sub hj1]; push_cast; ring
      have h2 : (W / T) * W ^ (-(j : ℝ)) = T⁻¹ * W ^ (-((j - 1 : ℕ) : ℝ)) := by
        rw [div_eq_mul_inv, show W * T⁻¹ * W ^ (-(j : ℝ)) = T⁻¹ * (W ^ (1 : ℝ) * W ^ (-(j : ℝ))) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add hW_pos]; congr 2; rw [Nat.cast_sub hj1]; push_cast; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hW_pos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg _))) (by positivity)
    have hCle : C_rad + C_int ≤ C := le_max_left _ _
    calc ‖iteratedFDeriv ℝ j (radExt R (R • z0 d) T A_std) y - iteratedFDeriv ℝ j (ballAvgOp d R (R • z0 d) (U0 d) T W A_std) y‖
        ≤ (C_rad + C_int) * B * T ^ (-(j : ℝ)) := by linarith [hrad_bd j hj y, hball_bd j hj y]
      _ ≤ C * B * ((W / T) * W ^ (-(j : ℝ))) := by
          have : (C_rad + C_int) * B ≤ C * B := mul_le_mul_of_nonneg_right hCle hB
          exact mul_le_mul this hWT_pow (by positivity) (by positivity)
      _ = C * (B * (W / T)) * W ^ (-(j : ℝ)) := by ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bGeomOps
