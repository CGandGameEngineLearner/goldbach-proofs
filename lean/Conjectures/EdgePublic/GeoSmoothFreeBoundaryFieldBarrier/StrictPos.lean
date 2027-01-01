import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedX
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXBasis
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXTrunc
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjSub
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProj
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2Upper
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessSub
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessBdy
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessGlobal
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZero
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosAvg
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosCluster
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosFlux

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace StrictPos

open EL WeightedX IntProj GeoFreeBdy.Compact

/-! ### Geometric and test-function helpers -/

lemma exists_smooth_annulus_cutoff (z₀ : ℂ) {r₁ r₂ : ℝ} (_hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ∃ ζ : ℂ → ℝ, ContDiff ℝ smTop ζ ∧ HasCompactSupport ζ ∧ (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
      (∀ z ∈ Metric.closedBall z₀ r₁, ζ z = 1) ∧ tsupport ζ ⊆ Metric.ball z₀ r₂ := by
  let r_mid : ℝ := (r₁ + r₂) / 2
  have hrm1 : r₁ < r_mid := by dsimp [r_mid]; linarith
  have hrm2 : r_mid < r₂ := by dsimp [r_mid]; linarith
  obtain ⟨ζ, hζ_cd, hζ_rg, hζ_one, hζ_cs, hζ_zero⟩ :=
    Mollify.exists_smooth_cutoff (isCompact_closedBall z₀ r₁) Metric.isOpen_ball
      (Metric.closedBall_subset_ball hrm1)
  have hts : tsupport ζ ⊆ Metric.ball z₀ r₂ := by
    refine (closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball hrm2)
    by_contra hn
    exact hz (hζ_zero z fun hb => hn (Metric.ball_subset_closedBall hb))
  exact ⟨ζ, hζ_cd, hζ_cs, hζ_rg, hζ_one, hts⟩

lemma exists_global_lipschitz_on_closure {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) :
    ∃ L_P : ℝ, 0 < L_P ∧ ∀ z ∈ closure Ω, ∀ w ∈ closure Ω, ‖P z - P w‖ ≤ L_P * ‖z - w‖ := by
  obtain ⟨R₀, hR₀⟩ := hΩ.2.2.1.isBounded.subset_ball (0 : ℂ)
  let R : ℝ := max R₀ 1
  have hcl_sub : closure Ω ⊆ Metric.closedBall (0 : ℂ) R :=
    hR₀.trans (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hP.continuous_fderiv smTop_ne_zero).continuousOn
  let L_P : ℝ := max M0 0 + 1
  refine ⟨L_P, by positivity, fun z hz w hw => ?_⟩
  exact (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hP.differentiable smTop_ne_zero u)
    (fun u hu => (hM0 u hu).trans ((le_max_left _ _).trans (by dsimp [L_P]; linarith)))
    (hcl_sub hw) (hcl_sub hz)

lemma frontier_ball_exterior_measure {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {w : ℂ} (hw : w ∈ frontier Ω) :
    ∃ R₀ c₀ : ℝ, 0 < R₀ ∧ 0 < c₀ ∧ ∀ R, 0 < R → R ≤ R₀ →
      c₀ * (Real.pi * R ^ 2) ≤ (volume (Metric.closedBall w R \ Ω)).toReal := by
  obtain ⟨f, r, hr, hf_cd, hfw, hgrad_ne, hiff⟩ := hΩ.2.2.2 w hw
  let v : ℂ := ⟨dx f w, dy f w⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 =>
    hgrad_ne.elim (fun h => h (by simpa [v] using congrArg Complex.re hv0))
      (fun h => h (by simpa [v] using congrArg Complex.im hv0))
  have hfd_lin : ∀ u : ℂ, fderiv ℝ f w u = v.re * u.re + v.im * u.im := fun u => by
    have hu_eq : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
    rw [hu_eq, map_add, map_smul, map_smul,
        ← dx_eq_fderiv (hf_cd.differentiable smTop_ne_zero w),
        ← dy_eq_fderiv (hf_cd.differentiable smTop_ne_zero w)]
    simp [v, smul_eq_mul]; ring
  obtain ⟨δ, hδ_pos, hδ_c⟩ := Metric.continuousAt_iff.mp
    (hf_cd.continuous_fderiv smTop_ne_zero).continuousAt (‖v‖ / 2) (half_pos hv_pos)
  refine ⟨min (r / 2) (δ / 2), 1 / 64, by positivity, by norm_num, fun R hR hR_le => ?_⟩
  let u₀ : ℂ := w + ((R / (2 * ‖v‖) : ℝ) : ℂ) * v
  have hsub : Metric.ball u₀ (R / 8) ⊆ Metric.closedBall w R \ Ω := fun u hu => by
    have hdu : ‖u - u₀‖ < R / 8 := by rwa [Metric.mem_ball, dist_eq_norm] at hu
    let q : ℂ := u - u₀
    have huw : u - w = ((R / (2 * ‖v‖) : ℝ) : ℂ) * v + q := by dsimp [u₀, q]; ring
    have huw_norm : ‖u - w‖ ≤ 5 * R / 8 := by
      have h1 : ‖((R / (2 * ‖v‖) : ℝ) : ℂ) * v‖ = R / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; field_simp [hv_pos.ne']
      calc ‖u - w‖ ≤ ‖((R / (2 * ‖v‖) : ℝ) : ℂ) * v‖ + ‖q‖ := by rw [huw]; exact norm_add_le _ _
        _ ≤ R / 2 + R / 8 := by linarith only [h1, hdu.le]
        _ = 5 * R / 8 := by ring
    have hcb : u ∈ Metric.closedBall w R := Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith only [huw_norm, hR])
    have hball_r : u ∈ Metric.ball w r := Metric.mem_ball.mpr (by
      rw [dist_eq_norm]; have : R ≤ r / 2 := hR_le.trans (min_le_left _ _); linarith only [huw_norm, this, hR])
    have hfu_pos : 0 < f u := by
      let g : ℂ → ℝ := fun z => f z - fderiv ℝ f w (z - w)
      have hg_d : ∀ z ∈ Metric.closedBall w R, DifferentiableAt ℝ g z := fun z _ =>
        (hf_cd.differentiable smTop_ne_zero z).sub
          ((fderiv ℝ f w).differentiableAt.comp z (differentiableAt_id.sub (differentiableAt_const w)))
      have hg_bd : ∀ z ∈ Metric.closedBall w R, ‖fderiv ℝ g z‖ ≤ ‖v‖ / 2 := fun z hz => by
        have hz_δ : dist z w < δ := lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by
          have : R ≤ δ / 2 := hR_le.trans (min_le_right _ _); linarith only [this, hδ_pos])
        have hf1 : fderiv ℝ g z = fderiv ℝ f z - fderiv ℝ f w := by
          have hcomp : HasFDerivAt (fun y : ℂ => fderiv ℝ f w (y - w)) (fderiv ℝ f w) z := by
            have h1 := (fderiv ℝ f w).hasFDerivAt.comp z ((hasFDerivAt_id z).sub (hasFDerivAt_const w z))
            exact h1.congr_fderiv (by ext u; simp)
          exact ((hf_cd.differentiable smTop_ne_zero z).hasFDerivAt.sub hcomp).fderiv
        rw [hf1, ← dist_eq_norm]; exact (hδ_c hz_δ).le
      have hmv := (convex_closedBall w R).norm_image_sub_le_of_norm_fderiv_le hg_d hg_bd
        (Metric.mem_closedBall_self hR.le) hcb
      have hgw : g w = 0 := by simp [g, hfw]
      rw [hgw, sub_zero, Real.norm_eq_abs] at hmv
      have hrem : -(‖v‖ / 2 * ‖u - w‖) ≤ f u - fderiv ℝ f w (u - w) := neg_le_of_abs_le hmv
      have hlin : 3 * R * ‖v‖ / 8 ≤ fderiv ℝ f w (u - w) := by
        rw [hfd_lin (u - w), huw]
        have hcs : -(‖v‖ * ‖q‖) ≤ v.re * q.re + v.im * q.im := by
          have hsq : (v.re * q.re + v.im * q.im) ^ 2 ≤ ‖v‖ ^ 2 * ‖q‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
            nlinarith [sq_nonneg (v.re * q.im - v.im * q.re)]
          have habs : |v.re * q.re + v.im * q.im| ≤ ‖v‖ * ‖q‖ := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (norm_nonneg v) (norm_nonneg q))]
            exact Real.sqrt_le_sqrt (by rwa [mul_pow])
          exact neg_le_of_abs_le habs
        have hns : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have hv_part : v.re * (R / (2 * ‖v‖) * v.re) + v.im * (R / (2 * ‖v‖) * v.im) = R * ‖v‖ / 2 := by
          have : v.re * (R / (2 * ‖v‖) * v.re) + v.im * (R / (2 * ‖v‖) * v.im) =
              R / (2 * ‖v‖) * (v.re ^ 2 + v.im ^ 2) := by ring
          rw [this, hns]; field_simp [hv_pos.ne']
        nlinarith [hv_part, hcs, mul_le_mul_of_nonneg_left hdu.le hv_pos.le]
      nlinarith [hrem, hlin, mul_le_mul_of_nonneg_left huw_norm (half_pos hv_pos).le, mul_pos hR hv_pos]
    exact ⟨hcb, fun huΩ => not_lt_of_ge hfu_pos.le ((hiff u hball_r).mp huΩ)⟩
  have hvol : (volume (Metric.ball u₀ (R / 8))).toReal = (1 / 64) * (Real.pi * R ^ 2) := by
    rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ R / 8)]; simp; ring
  rw [← hvol]
  exact ENNReal.toReal_mono ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne (measure_mono hsub)

private lemma norm_embedTest_le_of_bounds {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {ζ : ℂ → ℝ} (hζ_tf : IsTestFun D ζ)
    {K : Set ℂ} (hK_sub : tsupport (dx ζ) ⊆ K ∧ tsupport (dy ζ) ⊆ K)
    {χ_hi w_hi : ℝ} (_hχ_hi : 0 ≤ χ_hi) (_hw_hi : 0 ≤ w_hi)
    (hχ_bd : ∀ z ∈ closure Ω, D.χ z ≤ χ_hi)
    (hw_bd : ∀ z ∈ K, wFun D z ≤ w_hi) :
    ‖embedTest hΩ D ζ hζ_tf‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * (χ_hi * (∫ z in Ω, ζ z ^ 2) + w_hi * (∫ z in Ω, (dx ζ z ^ 2 + dy ζ z ^ 2))) := by
  rw [← real_inner_self_eq_norm_sq, inner_embedTest hΩ D hζ_tf hζ_tf, ← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · have hi1 : IntegrableOn (fun z => D.χ z * ζ z * ζ z) Ω :=
      (((D.hχ_cd.continuous.mul hζ_tf.1.continuous).mul hζ_tf.1.continuous).continuousOn.integrableOn_compact
        hΩ.2.2.1).mono_set subset_closure
    have hi2 : IntegrableOn (fun z => ζ z ^ 2) Ω :=
      ((hζ_tf.1.continuous.pow 2).continuousOn.integrableOn_compact hΩ.2.2.1).mono_set subset_closure
    rw [← integral_const_mul]
    exact setIntegral_mono_on hi1 (hi2.const_mul χ_hi) hΩ.1.measurableSet fun z hz => by
      have : D.χ z * ζ z ^ 2 ≤ χ_hi * ζ z ^ 2 := mul_le_mul_of_nonneg_right (hχ_bd z (subset_closure hz)) (sq_nonneg _)
      linarith [show D.χ z * ζ z * ζ z = D.χ z * ζ z ^ 2 by ring]
  · have hi2 : IntegrableOn (fun z => dx ζ z ^ 2 + dy ζ z ^ 2) Ω :=
      (((contDiff_dx hζ_tf.1).continuous.pow 2).add ((contDiff_dy hζ_tf.1).continuous.pow 2)).continuousOn.integrableOn_compact
        hΩ.2.2.1 |>.mono_set subset_closure
    have hi1 : IntegrableOn (fun z => wFun D z * (dx ζ z * dx ζ z + dy ζ z * dy ζ z)) Ω :=
      (hi2.const_mul w_hi).mono'
        ((measurable_wFun D).aestronglyMeasurable.mul
          (((contDiff_dx hζ_tf.1).continuous.mul (contDiff_dx hζ_tf.1).continuous).add
            ((contDiff_dy hζ_tf.1).continuous.mul (contDiff_dy hζ_tf.1).continuous)).aestronglyMeasurable)
        ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
          have hw_nn : 0 ≤ wFun D z := by unfold wFun; exact inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
          rw [Real.norm_of_nonneg (mul_nonneg hw_nn (by nlinarith [sq_nonneg (dx ζ z), sq_nonneg (dy ζ z)]))]
          by_cases hk : z ∈ K
          · have := mul_le_mul_of_nonneg_right (hw_bd z hk) (by positivity : 0 ≤ dx ζ z ^ 2 + dy ζ z ^ 2)
            linarith [show dx ζ z * dx ζ z + dy ζ z * dy ζ z = dx ζ z ^ 2 + dy ζ z ^ 2 by ring]
          · rw [image_eq_zero_of_notMem_tsupport fun h => hk (hK_sub.1 h),
                image_eq_zero_of_notMem_tsupport fun h => hk (hK_sub.2 h)]; simp)
    rw [← integral_const_mul]
    exact setIntegral_mono_on hi1 (hi2.const_mul w_hi) hΩ.1.measurableSet fun z hz => by
      by_cases hk : z ∈ K
      · have := mul_le_mul_of_nonneg_right (hw_bd z hk) (by positivity : 0 ≤ dx ζ z ^ 2 + dy ζ z ^ 2)
        linarith [show dx ζ z * dx ζ z + dy ζ z * dy ζ z = dx ζ z ^ 2 + dy ζ z ^ 2 by ring]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hk (hK_sub.1 h),
            image_eq_zero_of_notMem_tsupport fun h => hk (hK_sub.2 h)]; simp

private lemma WS_norm_le_embedTest {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    (S : Finset (Fin D.N)) {ζ : ℂ → ℝ} (hζ_tf : IsTestFun D ζ)
    (hζ_one : ∀ i ∈ S, ζ (D.zs i) = 1) (hζ_zero : ∀ j ∈ Sᶜ, ζ (D.zs j) = 0) :
    ‖∑ i ∈ S, Vvec hΩ D i‖ ≤ ‖embedTest hΩ D ζ hζ_tf‖ := by
  let W : XSub hΩ D := ∑ i ∈ S, Vvec hΩ D i
  let Z : XSub hΩ D := ⟨embedTest hΩ D ζ hζ_tf, Submodule.le_topologicalClosure _ ⟨ζ, hζ_tf, rfl⟩⟩
  have hW_ev : ∀ k : Fin D.N, evalCLM hΩ D k W = if k ∈ S then 1 else 0 := fun k => by
    simp [W, map_sum, evalCLM_Vvec]
  have hZ_ev : ∀ k : Fin D.N, evalCLM hΩ D k Z = if k ∈ S then 1 else 0 := fun k => by
    rw [evalCLM_embedTest hΩ D k hζ_tf]
    split_ifs with hk
    · exact hζ_one k hk
    · exact hζ_zero k (Finset.mem_compl.mpr hk)
  have horth : @inner ℝ (XSub hΩ D) _ W (Z - W) = 0 := by
    change @inner ℝ (HSpace D) _ W.1 (Z - W).1 = 0
    rw [show W.1 = ∑ i ∈ S, (Vvec hΩ D i).1 from map_sum (XSub hΩ D).subtype _ _, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := inner_Vvec hΩ D i (Z - W)
    change @inner ℝ (HSpace D) _ (Vvec hΩ D i).1 (Z - W).1 = _ at hi
    rw [hi]; simp [map_sub, hZ_ev, hW_ev]
  have hpyth : ‖Z‖ ^ 2 = ‖W‖ ^ 2 + ‖Z - W‖ ^ 2 := by
    have : Z = W + (Z - W) := by abel
    conv_lhs => rw [this]
    rw [norm_add_sq_real, horth]; ring
  have hsq : ‖W‖ ^ 2 ≤ ‖Z‖ ^ 2 := by nlinarith only [hpyth, sq_nonneg ‖Z - W‖]
  change ‖W‖ ≤ ‖Z‖
  nlinarith only [hsq, norm_nonneg W, norm_nonneg Z]

lemma volume_restrict_ac_much_gen {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {χ_lo : ℝ} (hχ_lo : 0 < χ_lo) (hχ_bd : ∀ z ∈ closure Ω, χ_lo ≤ D.χ z) :
    volume.restrict Ω ≪ μχ D :=
  Measure.AbsolutelyContinuous.mk fun s hs h0 => by
    unfold μχ at h0
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs] at h0
    have hle : ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * volume (s ∩ Ω) ≤
        ∫⁻ z in s ∩ Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' (hs.inter hΩ.1.measurableSet) fun z hz =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hχ_bd z (subset_closure hz.2)) (by positivity))
    have hv0 := (mul_eq_zero.mp (le_antisymm (hle.trans_eq h0) bot_le)).resolve_left
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rwa [Measure.restrict_apply hs]

lemma flux_ibp_of_contDiffOn {Ω : Set ℂ} {k a : ℂ → ℝ} {P_ref : ℂ → ℂ} {Y_lim : ℂ → ℝ}
    {z₀ : ℂ} {r : ℝ} (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a a a a)
    (hP_cd : ContDiff ℝ smTop P_ref) (hr_pos : 0 < r) (hcl_r : Metric.closedBall z₀ r ⊆ Ω)
    (hP_nz : ∀ z ∈ Metric.closedBall z₀ r, z ≠ z₀ → P_ref z ≠ 0)
    (hY_cd : ContDiffOn ℝ smTop Y_lim (Metric.ball z₀ r))
    {ζ : ℂ → ℝ} (hζ_cd : ContDiff ℝ smTop ζ)
    (hζ_one : ∀ z ∈ Metric.closedBall z₀ (r / 2), ζ z = 1)
    (hζ_ts : tsupport ζ ⊆ Metric.ball z₀ (3 * r / 4)) :
    ∫ z in Ω, ((a z)⁻¹ * ζ z * Y_lim z -
      (dx (fun z => (k z * ‖P_ref z‖ ^ 2)⁻¹ * dx ζ z) z +
       dy (fun z => (k z * ‖P_ref z‖ ^ 2)⁻¹ * dy ζ z) z) * Y_lim z) =
    ∫ z in Ω, ((a z)⁻¹ * Y_lim z * ζ z +
      (dx Y_lim z * dx ζ z + dy Y_lim z * dy ζ z) / (k z * ‖P_ref z‖ ^ 2)) := by
  let K : Set ℂ := Metric.closedBall z₀ (3 * r / 4) \ Metric.ball z₀ (r / 2)
  have hK_Ω : K ⊆ Ω := Set.sdiff_subset.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hcl_r)
  have htx : ∀ w : ℂ, Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := fun w => by
    have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := continuousAt_const.add Complex.continuous_ofReal.continuousAt
    simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
  have hty : ∀ w : ℂ, Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := fun w => by
    have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
      continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
  have hd_ts_K : tsupport (dx ζ) ⊆ K ∧ tsupport (dy ζ) ⊆ K := by
    have hnot : ∀ z ∈ Metric.ball z₀ (r / 2), z ∉ tsupport (dx ζ) ∧ z ∉ tsupport (dy ζ) := fun z hz => by
      have hx0 : ∀ᶠ w in 𝓝 z, dx ζ w = 0 := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => by
        have he1 : (fun t : ℝ => ζ (w + (t : ℂ))) =ᶠ[𝓝 0] fun _ => (1 : ℝ) :=
          (htx w).eventually (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun u hu => hζ_one u (Metric.ball_subset_closedBall hu))
        change deriv (fun t : ℝ => ζ (w + (t : ℂ))) 0 = 0; rw [he1.deriv_eq]; exact deriv_const 0 1
      have hy0 : ∀ᶠ w in 𝓝 z, dy ζ w = 0 := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => by
        have he1 : (fun t : ℝ => ζ (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => (1 : ℝ) :=
          (hty w).eventually (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun u hu => hζ_one u (Metric.ball_subset_closedBall hu))
        change deriv (fun t : ℝ => ζ (w + Complex.I * (t : ℂ))) 0 = 0; rw [he1.deriv_eq]; exact deriv_const 0 1
      exact ⟨fun hm => notMem_tsupport_iff_eventuallyEq.mpr hx0 hm,
        fun hm => notMem_tsupport_iff_eventuallyEq.mpr hy0 hm⟩
    have hdx_sub : tsupport (dx ζ) ⊆ tsupport ζ := closure_minimal (fun z hz => by
      by_contra hn; exact hz (by
        have he1 : (fun t : ℝ => ζ (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
          (htx z).eventually (notMem_tsupport_iff_eventuallyEq.mp hn)
        change deriv (fun t : ℝ => ζ (z + (t : ℂ))) 0 = 0; rw [he1.deriv_eq]; exact deriv_const 0 0)) isClosed_closure
    have hdy_sub : tsupport (dy ζ) ⊆ tsupport ζ := closure_minimal (fun z hz => by
      by_contra hn; exact hz (by
        have he1 : (fun t : ℝ => ζ (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
          (hty z).eventually (notMem_tsupport_iff_eventuallyEq.mp hn)
        change deriv (fun t : ℝ => ζ (z + Complex.I * (t : ℂ))) 0 = 0; rw [he1.deriv_eq]; exact deriv_const 0 0)) isClosed_closure
    exact ⟨fun z hz => ⟨Metric.ball_subset_closedBall (hζ_ts (hdx_sub hz)), fun hb => (hnot z hb).1 hz⟩,
      fun z hz => ⟨Metric.ball_subset_closedBall (hζ_ts (hdy_sub hz)), fun hb => (hnot z hb).2 hz⟩⟩
  let w_lim : ℂ → ℝ := fun z => (k z * ‖P_ref z‖ ^ 2)⁻¹
  let g₁ : ℂ → ℝ := fun z => w_lim z * dx ζ z
  let g₂ : ℂ → ℝ := fun z => w_lim z * dy ζ z
  have hg_cd : ∀ {dζ : ℂ → ℝ}, ContDiff ℝ smTop dζ → tsupport dζ ⊆ K →
      ContDiff ℝ smTop (fun z => w_lim z * dζ z) ∧ tsupport (fun z => w_lim z * dζ z) ⊆ K := fun {dζ} hdζ hK => by
    have hts : tsupport (fun z => w_lim z * dζ z) ⊆ K :=
      (closure_minimal (fun z hz => by by_contra hn; exact hz (by simp [image_eq_zero_of_notMem_tsupport hn])) isClosed_closure).trans hK
    refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_, hts⟩
    by_cases hz : z ∈ K
    · have hk_p := (hc.2.2.2.2.2 z (subset_closure (hK_Ω hz))).1
      have hp_ne : P_ref z ≠ 0 := hP_nz z (Set.sdiff_subset.trans (Metric.closedBall_subset_closedBall (by linarith)) hz)
        fun he => by have := hz.2; rw [he] at this; exact this (Metric.mem_ball_self (by linarith))
      have hns_cd : ContDiff ℝ smTop (fun w : ℂ => ‖P_ref w‖ ^ 2) := by
        have heq : (fun w : ℂ => ‖P_ref w‖ ^ 2) = fun w => (P_ref w).re ^ 2 + (P_ref w).im ^ 2 :=
          funext fun w => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [heq]; exact ((Complex.reCLM.contDiff.comp hP_cd).pow 2).add ((Complex.imCLM.contDiff.comp hP_cd).pow 2)
      exact ((hc.1.contDiffAt.mul hns_cd.contDiffAt).inv
        (mul_pos hk_p (pow_pos (norm_pos_iff.mpr hp_ne) 2)).ne').mul hdζ.contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp fun hm => hz (hts hm)))
  have ⟨hg1_cd, hg1_ts⟩ := hg_cd (contDiff_dx hζ_cd) hd_ts_K.1
  have ⟨hg2_cd, hg2_ts⟩ := hg_cd (contDiff_dy hζ_cd) hd_ts_K.2
  have hfr_g : ∀ {g : ℂ → ℝ}, tsupport g ⊆ K → ∀ z ∈ frontier Ω, g z = 0 := fun hts z hz =>
    image_eq_zero_of_notMem_tsupport fun hm =>
      (by simpa [hΩ.1.interior_eq] using hz.2 : z ∉ Ω) (hK_Ω (hts hm))
  -- Smooth cutoff `ψ = 1` on `closedBall z₀ (7*r/8)` supported in `ball z₀ r` so `Y_ext := ψ * Y_lim` is globally smooth
  obtain ⟨ψ, hψ_cd, _, _, hψ_one, hψ_ts⟩ := exists_smooth_annulus_cutoff z₀ (by linarith : 0 < 7 * r / 8) (by linarith : 7 * r / 8 < r)
  let Y_ext : ℂ → ℝ := fun z => ψ z * Y_lim z
  have hYext_cd : ContDiff ℝ smTop Y_ext := contDiff_iff_contDiffAt.mpr fun z => by
    by_cases hz : z ∈ Metric.ball z₀ r
    · exact hψ_cd.contDiffAt.mul (hY_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz))
    · have hnot : z ∉ tsupport ψ := fun hm => hz (hψ_ts hm)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun w hw => by simp [Y_ext, hw])
  have hYext_eq : ∀ z ∈ Metric.ball z₀ (7 * r / 8), Y_ext z = Y_lim z := fun z hz => by
    simp [Y_ext, hψ_one z (Metric.ball_subset_closedBall hz)]
  have hK_in : K ⊆ Metric.ball z₀ (7 * r / 8) := fun z hz =>
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz.1) (by linarith))
  have hdYext : ∀ z ∈ K, dx Y_ext z = dx Y_lim z ∧ dy Y_ext z = dy Y_lim z := fun z hz => by
    have hev : ∀ᶠ w in 𝓝 z, Y_ext w = Y_lim w :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hK_in hz)) hYext_eq
    have hx : dx Y_ext z = dx Y_lim z := by
      have he1 : (fun t : ℝ => Y_ext (z + (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => Y_lim (z + (t : ℂ)) := (htx z).eventually hev
      exact he1.deriv_eq
    have hy : dy Y_ext z = dy Y_lim z := by
      have he1 : (fun t : ℝ => Y_ext (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => Y_lim (z + Complex.I * (t : ℂ)) := (hty z).eventually hev
      exact he1.deriv_eq
    exact ⟨hx, hy⟩
  have hdx_ts : tsupport (dx g₁) ⊆ K :=
    (closure_minimal (fun z hz => by by_contra hn; exact hz (by
      have he1 : (fun t : ℝ => g₁ (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
        (htx z).eventually (notMem_tsupport_iff_eventuallyEq.mp hn)
      change deriv (fun t : ℝ => g₁ (z + (t : ℂ))) 0 = 0
      rw [he1.deriv_eq]; exact deriv_const 0 0)) isClosed_closure).trans hg1_ts
  have hdy_ts : tsupport (dy g₂) ⊆ K :=
    (closure_minimal (fun z hz => by by_contra hn; exact hz (by
      have he1 : (fun t : ℝ => g₂ (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
        (hty z).eventually (notMem_tsupport_iff_eventuallyEq.mp hn)
      change deriv (fun t : ℝ => g₂ (z + Complex.I * (t : ℂ))) 0 = 0
      rw [he1.deriv_eq]; exact deriv_const 0 0)) isClosed_closure).trans hg2_ts
  have hibp1 : -∫ z in Ω, dx g₁ z * Y_lim z = ∫ z in Ω, g₁ z * dx Y_lim z := by
    have h1 : ∫ z in Ω, dx g₁ z * Y_lim z = ∫ z in Ω, dx g₁ z * Y_ext z :=
      setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by
        by_cases hk : z ∈ K
        · rw [hYext_eq z (hK_in hk)]
        · rw [image_eq_zero_of_notMem_tsupport fun h => hk (hdx_ts h)]; ring
    have h2 := integral_mul_dx_eq_neg hΩ hg1_cd hYext_cd (fun z hz => by rw [hfr_g hg1_ts z hz, zero_mul])
    have h3 : ∫ z in Ω, g₁ z * dx Y_ext z = ∫ z in Ω, g₁ z * dx Y_lim z :=
      setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by
        by_cases hk : z ∈ K
        · rw [(hdYext z hk).1]
        · dsimp only [g₁]; rw [image_eq_zero_of_notMem_tsupport fun h => hk (hg1_ts h)]; ring
    linarith [h1, h2, h3]
  have hibp2 : -∫ z in Ω, dy g₂ z * Y_lim z = ∫ z in Ω, g₂ z * dy Y_lim z := by
    have h1 : ∫ z in Ω, dy g₂ z * Y_lim z = ∫ z in Ω, dy g₂ z * Y_ext z :=
      setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by
        by_cases hk : z ∈ K
        · rw [hYext_eq z (hK_in hk)]
        · rw [image_eq_zero_of_notMem_tsupport fun h => hk (hdy_ts h)]; ring
    have h2 := integral_mul_dy_eq_neg hΩ hg2_cd hYext_cd (fun z hz => by rw [hfr_g hg2_ts z hz, zero_mul])
    have h3 : ∫ z in Ω, g₂ z * dy Y_ext z = ∫ z in Ω, g₂ z * dy Y_lim z :=
      setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by
        by_cases hk : z ∈ K
        · rw [(hdYext z hk).2]
        · dsimp only [g₂]; rw [image_eq_zero_of_notMem_tsupport fun h => hk (hg2_ts h)]; ring
    linarith [h1, h2, h3]
  have hi_0' : IntegrableOn (fun z => (a z)⁻¹ * ζ z * Y_lim z) Ω := by
    have hsub : tsupport ζ ⊆ Metric.ball z₀ (7 * r / 8) := hζ_ts.trans (Metric.ball_subset_ball (by linarith))
    have hc_f : ContinuousOn (fun z => (a z)⁻¹ * ζ z * Y_ext z) (closure Ω) :=
      ((hc.2.1.continuous.continuousOn.inv₀ fun z hz => (hc.2.2.2.2.2 z hz).2.1.ne').mul
        hζ_cd.continuous.continuousOn).mul hYext_cd.continuous.continuousOn
    exact (intOn_of_contOn_compact hΩ.2.2.1 hc_f).congr_fun (fun z _ => by
      dsimp only
      by_cases ht : z ∈ tsupport ζ
      · rw [hYext_eq z (hsub ht)]
      · rw [image_eq_zero_of_notMem_tsupport ht]; ring) hΩ.1.measurableSet
  have hi_1 : IntegrableOn (fun z => dx g₁ z * Y_lim z) Ω :=
    (intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_dx hg1_cd).continuous.mul hYext_cd.continuous).continuousOn).congr_fun
      (fun z _ => by
        dsimp only [Pi.mul_apply]
        by_cases hk : z ∈ K
        · rw [hYext_eq z (hK_in hk)]
        · rw [image_eq_zero_of_notMem_tsupport fun h => hk (hdx_ts h)]; ring) hΩ.1.measurableSet
  have hi_2 : IntegrableOn (fun z => dy g₂ z * Y_lim z) Ω :=
    (intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_dy hg2_cd).continuous.mul hYext_cd.continuous).continuousOn).congr_fun
      (fun z _ => by
        dsimp only [Pi.mul_apply]
        by_cases hk : z ∈ K
        · rw [hYext_eq z (hK_in hk)]
        · rw [image_eq_zero_of_notMem_tsupport fun h => hk (hdy_ts h)]; ring) hΩ.1.measurableSet
  have hi_r1 : IntegrableOn (fun z => g₁ z * dx Y_lim z) Ω :=
    (intOn_of_contOn_compact hΩ.2.2.1 (hg1_cd.continuous.mul (contDiff_dx hYext_cd).continuous).continuousOn).congr_fun
      (fun z _ => by
        dsimp only [Pi.mul_apply]
        by_cases hk : z ∈ K
        · rw [(hdYext z hk).1]
        · change (w_lim z * dx ζ z) * dx Y_ext z = (w_lim z * dx ζ z) * dx Y_lim z
          rw [image_eq_zero_of_notMem_tsupport fun h => hk (hg1_ts h), zero_mul, zero_mul]) hΩ.1.measurableSet
  have hi_r2 : IntegrableOn (fun z => g₂ z * dy Y_lim z) Ω :=
    (intOn_of_contOn_compact hΩ.2.2.1 (hg2_cd.continuous.mul (contDiff_dy hYext_cd).continuous).continuousOn).congr_fun
      (fun z _ => by
        dsimp only [Pi.mul_apply]
        by_cases hk : z ∈ K
        · rw [(hdYext z hk).2]
        · change (w_lim z * dy ζ z) * dy Y_ext z = (w_lim z * dy ζ z) * dy Y_lim z
          rw [image_eq_zero_of_notMem_tsupport fun h => hk (hg2_ts h), zero_mul, zero_mul]) hΩ.1.measurableSet
  have hi_12 : IntegrableOn (fun z => dx g₁ z * Y_lim z + dy g₂ z * Y_lim z) Ω := hi_1.add hi_2
  have hi_r12 : IntegrableOn (fun z => g₁ z * dx Y_lim z + g₂ z * dy Y_lim z) Ω := hi_r1.add hi_r2
  have hlhs : ∫ z in Ω, ((a z)⁻¹ * ζ z * Y_lim z - (dx g₁ z + dy g₂ z) * Y_lim z) =
      (∫ z in Ω, (a z)⁻¹ * ζ z * Y_lim z) - ((∫ z in Ω, dx g₁ z * Y_lim z) + ∫ z in Ω, dy g₂ z * Y_lim z) := by
    rw [← MeasureTheory.integral_add hi_1 hi_2, ← MeasureTheory.integral_sub hi_0' hi_12]
    exact setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by ring
  have hrhs : ∫ z in Ω, ((a z)⁻¹ * Y_lim z * ζ z + (dx Y_lim z * dx ζ z + dy Y_lim z * dy ζ z) / (k z * ‖P_ref z‖ ^ 2)) =
      (∫ z in Ω, (a z)⁻¹ * ζ z * Y_lim z) + ((∫ z in Ω, g₁ z * dx Y_lim z) + ∫ z in Ω, g₂ z * dy Y_lim z) := by
    rw [← MeasureTheory.integral_add hi_r1 hi_r2, ← MeasureTheory.integral_add hi_0' hi_r12]
    exact setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by dsimp only [g₁, g₂, w_lim]; ring
  rw [hlhs, hrhs]; linarith [hibp1, hibp2]

/-! ### Shared cluster-contradiction engine for `MB2` strict lower and upper bounds -/

private lemma pick_delta_z {ρ_avg η χ_lo C_max : ℝ}
    (hρ_avg_pos : 0 < ρ_avg) (hη_pos : 0 < η) (hχ_lo_pos : 0 < χ_lo) (hCmax_nn : 0 ≤ C_max) :
    ∃ δ_z : ℝ, 0 < δ_z ∧ 2 * δ_z < ρ_avg ∧
      (Real.pi * ρ_avg ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / χ_lo * (8 * Real.pi * ρ_avg * (2 * δ_z))) * C_max ≤ η / 32 ∧
      (Real.pi * ρ_avg ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / χ_lo * (8 * Real.pi * ρ_avg * δ_z)) * C_max ≤ η / 32 := by
  let C_sd : ℝ := (Real.pi * ρ_avg ^ 2)⁻¹ ^ 2 * (2 * Real.pi / χ_lo * (16 * Real.pi * ρ_avg)) * (C_max + 1) ^ 2
  have hCsd_pos : 0 < C_sd := by positivity
  let δ_z : ℝ := min (ρ_avg / 4) ((η / 32) ^ 2 / C_sd)
  have hδz_pos : 0 < δ_z := lt_min (div_pos hρ_avg_pos (by norm_num))
    (div_pos (sq_pos_of_pos (div_pos hη_pos (by norm_num))) hCsd_pos)
  have h2δz_lt_ρ : 2 * δ_z < ρ_avg := by
    have : δ_z ≤ ρ_avg / 4 := min_le_left _ _
    linarith only [this, hρ_avg_pos]
  have hsd_2le : (Real.pi * ρ_avg ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / χ_lo * (8 * Real.pi * ρ_avg * (2 * δ_z))) * C_max ≤ η / 32 := by
    have h1 : δ_z ≤ (η / 32) ^ 2 / C_sd := min_le_right _ _
    have hnn_in : 0 ≤ 2 * Real.pi / χ_lo * (8 * Real.pi * ρ_avg * (2 * δ_z)) :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hχ_lo_pos.le)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hρ_avg_pos.le) (mul_nonneg (by norm_num) hδz_pos.le))
    have hnn_pR : 0 ≤ (Real.pi * ρ_avg ^ 2)⁻¹ := inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg ρ_avg))
    have hsq : ((Real.pi * ρ_avg ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / χ_lo * (8 * Real.pi * ρ_avg * (2 * δ_z))) * C_max) ^ 2 ≤ (η / 32) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hnn_in]
      calc (Real.pi * ρ_avg ^ 2)⁻¹ ^ 2 * (2 * Real.pi / χ_lo * (8 * Real.pi * ρ_avg * (2 * δ_z))) * C_max ^ 2
          ≤ C_sd * δ_z := by
            have hC : C_max ^ 2 ≤ (C_max + 1) ^ 2 := pow_le_pow_left₀ hCmax_nn (by linarith only []) 2
            have hrew : 8 * Real.pi * ρ_avg * (2 * δ_z) = 16 * Real.pi * ρ_avg * δ_z := by ring
            rw [hrew]
            have hfac_nn : 0 ≤ (Real.pi * ρ_avg ^ 2)⁻¹ ^ 2 * (2 * Real.pi / χ_lo * (16 * Real.pi * ρ_avg)) * δ_z :=
              mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hχ_lo_pos.le)
                (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hρ_avg_pos.le))) hδz_pos.le
            calc (Real.pi * ρ_avg ^ 2)⁻¹ ^ 2 * (2 * Real.pi / χ_lo * (16 * Real.pi * ρ_avg * δ_z)) * C_max ^ 2
                = ((Real.pi * ρ_avg ^ 2)⁻¹ ^ 2 * (2 * Real.pi / χ_lo * (16 * Real.pi * ρ_avg)) * δ_z) * C_max ^ 2 := by ring
              _ ≤ ((Real.pi * ρ_avg ^ 2)⁻¹ ^ 2 * (2 * Real.pi / χ_lo * (16 * Real.pi * ρ_avg)) * δ_z) * (C_max + 1) ^ 2 :=
                  mul_le_mul_of_nonneg_left hC hfac_nn
              _ = C_sd * δ_z := by dsimp only [C_sd]; ring
        _ ≤ C_sd * ((η / 32) ^ 2 / C_sd) := mul_le_mul_of_nonneg_left h1 hCsd_pos.le
        _ = (η / 32) ^ 2 := mul_div_cancel₀ _ hCsd_pos.ne'
    have hη32 : 0 ≤ η / 32 := div_nonneg hη_pos.le (by norm_num)
    exact (abs_le.mp (abs_le_of_sq_le_sq hsq hη32)).2
  have hsd_1le : (Real.pi * ρ_avg ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / χ_lo * (8 * Real.pi * ρ_avg * δ_z)) * C_max ≤ η / 32 := by
    have hnn_pR : 0 ≤ (Real.pi * ρ_avg ^ 2)⁻¹ := inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg ρ_avg))
    have hnn_f : 0 ≤ 2 * Real.pi / χ_lo * (8 * Real.pi * ρ_avg) :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hχ_lo_pos.le)
        (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hρ_avg_pos.le)
    have hin : 2 * Real.pi / χ_lo * (8 * Real.pi * ρ_avg * δ_z) ≤ 2 * Real.pi / χ_lo * (8 * Real.pi * ρ_avg * (2 * δ_z)) := by
      have := mul_le_mul_of_nonneg_left (show δ_z ≤ 2 * δ_z by linarith only [hδz_pos]) hnn_f
      linarith only [this]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hin) hnn_pR) hCmax_nn).trans hsd_2le
  exact ⟨δ_z, hδz_pos, h2δz_lt_ρ, hsd_2le, hsd_1le⟩

private lemma step3_avg_abs_ev {Ω : Set ℂ} {h_val η : ℝ}
    (hΩ : SmoothDom Ω) (hη_pos : 0 < η)
    {z₀ : ℂ} {ρ_avg ρ_c χ_lo M_aB : ℝ}
    (hρ_avg_pos : 0 < ρ_avg) (hρ_avg_le_ρc : ρ_avg ≤ ρ_c / 2)
    (hχ_lo_pos : 0 < χ_lo) (hρ_sub_Ω : Metric.closedBall z₀ (2 * ρ_avg) ⊆ Ω)
    {Y_lim : ℂ → ℝ} (hY_lim_i : IntegrableOn Y_lim Ω)
    (hY_lim_nn : ∀ z ∈ Ω, 0 ≤ Y_lim z)
    (hρc_bd : ∀ ⦃x : ℂ⦄, dist x z₀ < ρ_c → dist (Y_lim x) (Y_lim z₀) < η / 32)
    (hY_lim_z0 : Y_lim z₀ = 0)
    (D : ℕ → WeightData Ω) (Hε : ℕ → ℂ → ℝ) (Y : ∀ n, XSub hΩ (D n))
    (ε hε_bd : ℕ → ℝ)
    (hHε_c : ∀ n, ContinuousOn (Hε n) (closure Ω))
    (hHε_unif : ∀ n, ∀ z ∈ closure Ω, |Hε n z - h_val| ≤ ε n * M_aB)
    (hY_comp0_bd : ∀ n, ∀ᵐ z ∂μχ (D n), |comp0 (Y n).1 z| ≤ hε_bd n)
    (hχ_lo_ev : ∀ n, ε n ≤ 1 → ∀ z ∈ closure Ω, χ_lo ≤ (D n).χ z)
    (hev_ε1 : ∀ᶠ n in atTop, ε n ≤ 1)
    (hev_hε_up : ∀ᶠ n in atTop, hε_bd n ≤ h_val + η / 32)
    (hev_εM : ∀ᶠ n in atTop, ε n * M_aB ≤ η / 32)
    (hY0_w : ∀ g : ℂ → ℝ, ContDiff ℝ smTop g → HasCompactSupport g → tsupport g ⊆ Ω →
      Tendsto (fun n => ∫ z in Ω, g z * (comp0 (Y n).1 z + Hε n z)) atTop
        (𝓝 (∫ z in Ω, g z * Y_lim z))) :
    ∀ᶠ n in atTop,
      |(Real.pi * ρ_avg ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall z₀ ρ_avg, (comp0 (Y n).1 z + Hε n z)| ≤ η / 8 := by
  obtain ⟨ψ_b, hψb_cd, hψb_cs, hψb_rg, hψb_one, hψb_ts⟩ :=
    exists_smooth_annulus_cutoff z₀ hρ_avg_pos (by linarith : ρ_avg < 11 / 10 * ρ_avg)
  have hψb_sub : Metric.closedBall z₀ (11 / 10 * ρ_avg) ⊆ Ω :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hρ_sub_Ω
  have hψb_Ω : tsupport ψ_b ⊆ Ω := hψb_ts.trans (Metric.ball_subset_closedBall.trans hψb_sub)
  have hψb_lim_le : ∫ z in Ω, ψ_b z * Y_lim z ≤ (η / 32) * (2 * Real.pi * ρ_avg ^ 2) := by
    have hi_l : IntegrableOn (fun z => ψ_b z * Y_lim z) Ω :=
      hY_lim_i.norm.mono' (hψb_cd.continuous.aestronglyMeasurable.mul hY_lim_i.aestronglyMeasurable)
        ((ae_restrict_mem hΩ.1.measurableSet).mono fun z _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψb_rg z).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hψb_rg z).2)
    have hsub : ∫ z in Ω, ψ_b z * Y_lim z = ∫ z in Metric.closedBall z₀ (11 / 10 * ρ_avg), ψ_b z * Y_lim z := by
      rw [← integral_indicator hΩ.1.measurableSet, ← integral_indicator measurableSet_closedBall]
      congr 1; ext z
      by_cases hz : z ∈ Metric.closedBall z₀ (11 / 10 * ρ_avg)
      · simp [hz, hψb_sub hz]
      · simp [hz, image_eq_zero_of_notMem_tsupport fun ht => hz (Metric.ball_subset_closedBall (hψb_ts ht))]
    rw [hsub]
    have hvol : (volume (Metric.closedBall z₀ (11 / 10 * ρ_avg))).toReal = (121 / 100) * Real.pi * ρ_avg ^ 2 := by
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity)]; simp; ring
    refine (setIntegral_mono_on (hi_l.mono_set hψb_sub) (integrableOn_const (C := η / 32) measure_closedBall_lt_top.ne)
      measurableSet_closedBall fun z hz => ?_).trans ?_
    · have hd : dist z z₀ < ρ_c := lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith)
      have hy : Y_lim z ≤ η / 32 := by
        have := hρc_bd hd; rw [Real.dist_eq, hY_lim_z0, sub_zero, abs_of_nonneg (hY_lim_nn z (hψb_sub hz))] at this
        exact this.le
      calc ψ_b z * Y_lim z ≤ 1 * Y_lim z := mul_le_mul_of_nonneg_right (hψb_rg z).2 (hY_lim_nn z (hψb_sub hz))
        _ ≤ η / 32 := by linarith
    · rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
      have hpi : 0 ≤ Real.pi * ρ_avg ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg ρ_avg)
      nlinarith [mul_nonneg hpi hη_pos.le]
  have ht := hY0_w ψ_b hψb_cd hψb_cs hψb_Ω
  filter_upwards [hev_ε1, hev_hε_up, hev_εM,
    ht.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < (η / 32) * (Real.pi * ρ_avg ^ 2)))]
    with n hε1 hhε_up hεM hn
  have hvol_ρ : (volume (Metric.closedBall z₀ ρ_avg)).toReal = Real.pi * ρ_avg ^ 2 := by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hρ_avg_pos.le]; simp; ring
  have hvol_big : (volume (Metric.closedBall z₀ (11 / 10 * ρ_avg))).toReal = (121 / 100) * Real.pi * ρ_avg ^ 2 := by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity)]; simp; ring
  have hΩ_cap : Ω ∩ Metric.closedBall z₀ ρ_avg = Metric.closedBall z₀ ρ_avg :=
    Set.inter_eq_self_of_subset_right ((Metric.closedBall_subset_closedBall (by linarith)).trans hρ_sub_Ω)
  rw [hΩ_cap]
  have hχ_ac := volume_restrict_ac_much_gen hΩ (D n) hχ_lo_pos (hχ_lo_ev n hε1)
  have hneg_ae : ∀ᵐ z ∂(volume.restrict Ω), -(hε_bd n - h_val + ε n * M_aB) ≤ comp0 (Y n).1 z + Hε n z := by
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hχ_ac (hY_comp0_bd n)] with z hz hby
    have h1 : -hε_bd n ≤ comp0 (Y n).1 z := neg_le_of_abs_le hby
    have h2 : h_val - ε n * M_aB ≤ Hε n z := by linarith [neg_le_of_abs_le (hHε_unif n z (subset_closure hz))]
    linarith
  have hneg_le : hε_bd n - h_val + ε n * M_aB ≤ η / 16 := by linarith
  obtain ⟨hi_0, _⟩ := setIntegral_abs_comp0_le hΩ (D n) hχ_lo_pos (hχ_lo_ev n hε1) hΩ.1.measurableSet (Set.Subset.refl _) (Y n).1
  have hi_H : IntegrableOn (Hε n) Ω := intOn_of_contOn_compact hΩ.2.2.1 (hHε_c n)
  have hi_YH : IntegrableOn (fun z => comp0 (Y n).1 z + Hε n z) Ω := hi_0.add hi_H
  have hi_ψYH : IntegrableOn (fun z => ψ_b z * (comp0 (Y n).1 z + Hε n z)) Ω :=
    hi_YH.norm.mono' (hψb_cd.continuous.aestronglyMeasurable.mul hi_YH.aestronglyMeasurable)
      ((ae_restrict_mem hΩ.1.measurableSet).mono fun z _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψb_rg z).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hψb_rg z).2)
  have hB_sub_big : Metric.closedBall z₀ ρ_avg ⊆ Metric.closedBall z₀ (11 / 10 * ρ_avg) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hlo_avg : -(η / 16) ≤ (Real.pi * ρ_avg ^ 2)⁻¹ * ∫ z in Metric.closedBall z₀ ρ_avg, (comp0 (Y n).1 z + Hε n z) := by
    have hm1 : ∫ z in Metric.closedBall z₀ ρ_avg, (-(η / 16) : ℝ) ≤
        ∫ z in Metric.closedBall z₀ ρ_avg, (comp0 (Y n).1 z + Hε n z) :=
      integral_mono_ae (integrableOn_const measure_closedBall_lt_top.ne)
        (hi_YH.mono_set (hB_sub_big.trans hψb_sub))
        ((ae_restrict_of_ae_restrict_of_subset (hB_sub_big.trans hψb_sub) hneg_ae).mono fun _ hz => by linarith)
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_ρ] at hm1
    have := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ (Real.pi * ρ_avg ^ 2)⁻¹)
    have hpi : (Real.pi * ρ_avg ^ 2 : ℝ) ≠ 0 := by positivity
    calc -(η / 16) = (Real.pi * ρ_avg ^ 2)⁻¹ * (Real.pi * ρ_avg ^ 2 * -(η / 16)) := by field_simp [hpi]
      _ ≤ _ := this
  have hup_int : ∫ z in Metric.closedBall z₀ ρ_avg, (comp0 (Y n).1 z + Hε n z) ≤
      (∫ z in Ω, ψ_b z * (comp0 (Y n).1 z + Hε n z)) + (η / 16) * (21 / 100 * Real.pi * ρ_avg ^ 2) := by
    have hdiff_i : IntegrableOn (fun z => ψ_b z * (comp0 (Y n).1 z + Hε n z) + (η / 16)) (Metric.closedBall z₀ (11 / 10 * ρ_avg)) :=
      (hi_ψYH.mono_set hψb_sub).add (integrableOn_const measure_closedBall_lt_top.ne)
    have hsplit : ∫ z in Ω, ψ_b z * (comp0 (Y n).1 z + Hε n z) =
        ∫ z in Metric.closedBall z₀ (11 / 10 * ρ_avg), ψ_b z * (comp0 (Y n).1 z + Hε n z) := by
      rw [← integral_indicator hΩ.1.measurableSet, ← integral_indicator measurableSet_closedBall]
      congr 1; ext z
      by_cases hz : z ∈ Metric.closedBall z₀ (11 / 10 * ρ_avg)
      · simp [hz, hψb_sub hz]
      · simp [hz, image_eq_zero_of_notMem_tsupport fun ht => hz (Metric.ball_subset_closedBall (hψb_ts ht))]
    rw [hsplit]
    have h1 : ∫ z in Metric.closedBall z₀ ρ_avg, (comp0 (Y n).1 z + Hε n z + η / 16) ≤
        ∫ z in Metric.closedBall z₀ (11 / 10 * ρ_avg), (ψ_b z * (comp0 (Y n).1 z + Hε n z) + η / 16) := by
      have hstep1 : ∫ z in Metric.closedBall z₀ ρ_avg, (comp0 (Y n).1 z + Hε n z + η / 16) ≤
          ∫ z in Metric.closedBall z₀ ρ_avg, (ψ_b z * (comp0 (Y n).1 z + Hε n z) + η / 16) :=
        setIntegral_mono_on ((hi_YH.mono_set (hB_sub_big.trans hψb_sub)).add (integrableOn_const measure_closedBall_lt_top.ne))
          (hdiff_i.mono_set hB_sub_big) measurableSet_closedBall fun z hz => by rw [hψb_one z hz]; ring_nf; rfl
      have hstep2 := setIntegral_mono_set hdiff_i
        ((ae_restrict_of_ae_restrict_of_subset hψb_sub hneg_ae).mono fun z hz => by
          have hnn : 0 ≤ comp0 (Y n).1 z + Hε n z + η / 16 := by linarith
          have : -(ψ_b z * (η / 16)) ≤ ψ_b z * (comp0 (Y n).1 z + Hε n z) := by
            nlinarith [mul_nonneg (hψb_rg z).1 hnn]
          dsimp only [Pi.zero_apply]; nlinarith [(hψb_rg z).2, hη_pos])
        (Filter.Eventually.of_forall hB_sub_big)
      exact hstep1.trans hstep2
    rw [MeasureTheory.integral_add (hi_YH.mono_set (hB_sub_big.trans hψb_sub)) (integrableOn_const measure_closedBall_lt_top.ne),
        MeasureTheory.integral_add (hi_ψYH.mono_set hψb_sub) (integrableOn_const measure_closedBall_lt_top.ne),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real, Measure.real, hvol_ρ, hvol_big] at h1
    linarith [h1]
  have hlt_w : ∫ z in Ω, ψ_b z * (comp0 (Y n).1 z + Hε n z) <
      (∫ z in Ω, ψ_b z * Y_lim z) + (η / 32) * (Real.pi * ρ_avg ^ 2) := by
    have hsub_n : |(∫ z in Ω, ψ_b z * (comp0 (Y n).1 z + Hε n z)) - ∫ z in Ω, ψ_b z * Y_lim z| < (η / 32) * (Real.pi * ρ_avg ^ 2) := by
      simpa only [Real.dist_eq] using hn
    linarith [(abs_lt.mp hsub_n).2]
  have hup_tot : ∫ z in Metric.closedBall z₀ ρ_avg, (comp0 (Y n).1 z + Hε n z) ≤ (η / 8) * (Real.pi * ρ_avg ^ 2) := by
    have hpi : 0 ≤ Real.pi * ρ_avg ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg ρ_avg)
    nlinarith [hup_int, hlt_w, hψb_lim_le, mul_nonneg hpi hη_pos.le]
  have hup_avg : (Real.pi * ρ_avg ^ 2)⁻¹ * ∫ z in Metric.closedBall z₀ ρ_avg, (comp0 (Y n).1 z + Hε n z) ≤ η / 8 := by
    have := mul_le_mul_of_nonneg_left hup_tot (by positivity : 0 ≤ (Real.pi * ρ_avg ^ 2)⁻¹)
    have hpi : (Real.pi * ρ_avg ^ 2 : ℝ) ≠ 0 := by positivity
    calc _ ≤ (Real.pi * ρ_avg ^ 2)⁻¹ * ((η / 8) * (Real.pi * ρ_avg ^ 2)) := this
      _ = η / 8 := by field_simp [hpi]
  exact abs_le.mpr ⟨by linarith, hup_avg⟩

private lemma step4_flux_neg_ev {Ω : Set ℂ} {k a a_ext s q H : ℂ → ℝ} {h_val : ℝ}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H)
    (hae_cd : ContDiff ℝ smTop a_ext) (hae_pos : ∀ z : ℂ, 0 < a_ext z)
    (hae_eq : ∀ z ∈ closure Ω, a_ext z = a z)
    {P_ref : ℂ → ℂ} (hP_cd : ContDiff ℝ smTop P_ref)
    {z₀ : ℂ} {r : ℝ} {m : ℕ} (hr_pos : 0 < r) (hm_ge1 : 1 ≤ m)
    (hcl_r : Metric.closedBall z₀ r ⊆ Ω)
    (hP_nz : ∀ z ∈ Metric.closedBall z₀ r, z ≠ z₀ → P_ref z ≠ 0)
    {Y_lim : ℂ → ℝ} (hY_lim_i : IntegrableOn Y_lim Ω)
    (hflux_lim : ∀ ζ : ℂ → ℝ, ContDiff ℝ smTop ζ → HasCompactSupport ζ →
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
      (∀ z ∈ Metric.closedBall z₀ (r / 2), ζ z = 1) →
      tsupport ζ ⊆ Metric.ball z₀ (3 * r / 4) →
      ∫ z in Ω, ((a_ext z)⁻¹ * ζ z * Y_lim z -
        (dx (fun z => (k z * ‖P_ref z‖ ^ 2)⁻¹ * dx ζ z) z +
         dy (fun z => (k z * ‖P_ref z‖ ^ 2)⁻¹ * dy ζ z) z) * Y_lim z) =
        2 * Real.pi * (-(m : ℝ)))
    {C_Y M_aB k_lo a_lo k_hi χ_lo c_K M_PK w_hi : ℝ}
    (hCY_nn : 0 ≤ C_Y) (hk_lo_pos : 0 < k_lo) (ha_lo_pos : 0 < a_lo) (hk_hi_pos : 0 < k_hi)
    (hχ_lo_pos : 0 < χ_lo) (hcK_pos : 0 < c_K) (_hw_hi_pos : 0 < w_hi)
    (hk_min : ∀ z ∈ closure Ω, k_lo ≤ k z) (ha_min : ∀ z ∈ closure Ω, a_lo ≤ a z)
    (hk_hi_bd : ∀ z ∈ closure Ω, k z ≤ k_hi)
    {ζ : ℂ → ℝ} (hζ_cd : ContDiff ℝ smTop ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_rg : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hζ_one : ∀ z ∈ Metric.closedBall z₀ (r / 2), ζ z = 1)
    (hζ_ts : tsupport ζ ⊆ Metric.ball z₀ (3 * r / 4))
    (hK_min : ∀ z ∈ Metric.closedBall z₀ (3 * r / 4) \ Metric.ball z₀ (r / 2), c_K ≤ ‖P_ref z‖)
    (hMPK_bd : ∀ z ∈ Metric.closedBall z₀ (3 * r / 4) \ Metric.ball z₀ (r / 2), ‖P_ref z‖ ≤ M_PK)
    (hMPK_nn : 0 ≤ M_PK)
    (D : ℕ → WeightData Ω) (Hε : ℕ → ℂ → ℝ) (uH : ∀ n, XSub hΩ (D n))
    (d : ∀ n, Fin (D n).N → ℤ) (c : ℕ → ℂ) (ε : ℕ → ℝ)
    (hε_pos : ∀ n, 0 < ε n) (hε_t : Tendsto ε atTop (𝓝 0))
    (hc_t : Tendsto (fun n => ‖c n‖) atTop (𝓝 0))
    (hHε_c : ∀ n, ContinuousOn (Hε n) (closure Ω))
    (hHε_unif : ∀ n, ∀ z ∈ closure Ω, |Hε n z - h_val| ≤ ε n * M_aB)
    (hDk : ∀ n, (D n).k = k)
    (hDχ : ∀ n, ∀ z ∈ closure Ω, (D n).χ z = ((1 + ε n) * a z)⁻¹)
    (hDP : ∀ n, (D n).P = fun z => P_ref z - c n)
    (huH : ∀ n (V : XSub hΩ (D n)), @inner ℝ (XSub hΩ (D n)) _ (uH n) V = ∫ z, Hε n z * comp0 V.1 z ∂μχ (D n))
    (hY_norm : ∀ n, ‖(∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n‖ ≤ C_Y)
    (hY0_w : ∀ g : ℂ → ℝ, ContDiff ℝ smTop g → HasCompactSupport g → tsupport g ⊆ Ω →
      Tendsto (fun n => ∫ z in Ω, g z * (comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z + Hε n z)) atTop
        (𝓝 (∫ z in Ω, g z * Y_lim z)))
    (hχ_lo_ev : ∀ n, ε n ≤ 1 → ∀ z ∈ closure Ω, χ_lo ≤ (D n).χ z)
    (hev_ε1 : ∀ᶠ n in atTop, ε n ≤ 1)
    (hev_cK : ∀ᶠ n in atTop, ‖c n‖ < c_K / 2)
    (hK_nz_ev : ∀ᶠ n in atTop, ∀ i : Fin (D n).N,
      (D n).zs i ∉ Metric.closedBall z₀ (3 * r / 4) \ Metric.ball z₀ (r / 2)) :
    ∀ᶠ n in atTop, ∑ i ∈ Finset.univ.filter (fun i => (D n).zs i ∈ Metric.ball z₀ (r / 2)), d n i ≤ -1 := by
  let r₁ : ℝ := r / 2
  let r₂ : ℝ := 3 * r / 4
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt : r₂ < r := by dsimp [r₂]; linarith
  let K : Set ℂ := Metric.closedBall z₀ r₂ \ Metric.ball z₀ r₁
  have hK_sub_r : K ⊆ Metric.closedBall z₀ r := Set.sdiff_subset.trans (Metric.closedBall_subset_closedBall hr₂_lt.le)
  have hK_Ω : K ⊆ Ω := hK_sub_r.trans hcl_r
  let S' : ∀ n, Finset (Fin (D n).N) := fun n => Finset.univ.filter fun i => (D n).zs i ∈ Metric.ball z₀ r₁
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_ε1.and (hev_cK.and hK_nz_ev))
  let sh := fun n => n + N₀
  let χ_lim : ℂ → ℝ := fun z => (a_ext z)⁻¹
  let w_lim : ℂ → ℝ := fun z => (k z * ‖P_ref z‖ ^ 2)⁻¹
  let C_w_err : ℝ := (k_lo ^ 2 * (c_K / 2) ^ 2 * c_K ^ 2)⁻¹ * (k_hi * (2 * M_PK + c_K / 2))
  have hlim := cluster_flux_tendsto hΩ hr₁_pos hr₁₂ ((Metric.closedBall_subset_closedBall hr₂_lt.le).trans hcl_r)
    hζ_cd hζ_cs hζ_ts (fun z hz => hζ_one z (Metric.ball_subset_closedBall hz))
    (hae_cd.inv fun z => (hae_pos z).ne')
    (fun z hz => by
      have hk_p := (hc.2.2.2.2.2 z (subset_closure (hK_Ω hz))).1
      have hp_ne : P_ref z ≠ 0 := hP_nz z (hK_sub_r hz) fun he => by
        have := hz.2; rw [he] at this; exact this (Metric.mem_ball_self hr₁_pos)
      have hns_cd : ContDiffAt ℝ smTop (fun w => ‖P_ref w‖ ^ 2) z := by
        have hre : ContDiffAt ℝ smTop (fun w => (P_ref w).re) z := Complex.reCLM.contDiff.contDiffAt.comp z hP_cd.contDiffAt
        have him : ContDiffAt ℝ smTop (fun w => (P_ref w).im) z := Complex.imCLM.contDiff.contDiffAt.comp z hP_cd.contDiffAt
        have heq : (fun w => ‖P_ref w‖ ^ 2) = fun w => (P_ref w).re ^ 2 + (P_ref w).im ^ 2 := by
          ext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [heq]; exact (hre.pow 2).add (him.pow 2)
      exact ((hc.1.contDiffAt.mul hns_cd).inv
        (mul_pos hk_p (pow_pos (norm_pos_iff.mpr hp_ne) 2)).ne'))
    hY_lim_i (fun n => D (sh n))
    (fun n => ⟨hζ_cd, hζ_cs, hζ_ts.trans (Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall hr₂_lt.le).trans hcl_r)),
      fun i => by
        by_cases hin : (D (sh n)).zs i ∈ Metric.ball z₀ r₁
        · obtain ⟨ρi, hρi, hsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball _ hin
          exact ⟨ρi, hρi, fun z hz => by rw [hζ_one z (Metric.ball_subset_closedBall (hsub hz)), hζ_one _ (Metric.ball_subset_closedBall hin)]⟩
        · have hnot : (D (sh n)).zs i ∉ Metric.closedBall z₀ r₂ := fun hcb => (hN₀ (sh n) (Nat.le_add_left _ _)).2.2 i ⟨hcb, hin⟩
          obtain ⟨ρi, hρi, hsub⟩ := Metric.isOpen_iff.mp Metric.isClosed_closedBall.isOpen_compl _ hnot
          exact ⟨ρi, hρi, fun z hz => by
            rw [image_eq_zero_of_notMem_tsupport fun ht => hsub hz (Metric.ball_subset_closedBall (hζ_ts ht)),
                image_eq_zero_of_notMem_tsupport fun ht => hnot (Metric.ball_subset_closedBall (hζ_ts ht))]⟩⟩)
    (fun n => Hε (sh n)) (fun n => hHε_c (sh n)) (fun n => uH (sh n)) (fun n => huH (sh n))
    (fun n => d (sh n)) (fun n => S' (sh n))
    (fun n => ⟨fun i hi => hζ_one _ (Metric.ball_subset_closedBall (Finset.mem_filter.mp hi).2),
      fun j hj => image_eq_zero_of_notMem_tsupport fun ht =>
        (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_contra hnb
          exact (hN₀ (sh n) (Nat.le_add_left _ _)).2.2 j ⟨Metric.ball_subset_closedBall (hζ_ts ht), hnb⟩⟩)⟩)
    (fun n i => (hN₀ (sh n) (Nat.le_add_left _ _)).2.2 i)
    C_Y hCY_nn (fun n => hY_norm (sh n))
    χ_lo hχ_lo_pos (fun n => hχ_lo_ev (sh n) (hN₀ (sh n) (Nat.le_add_left _ _)).1)
    (k_hi * (M_PK + c_K / 2) ^ 2) (by positivity) (fun n z hz => by
      unfold wFun; rw [inv_inv, hDk (sh n), hDP (sh n)]
      have hPc_le : ‖P_ref z - c (sh n)‖ ≤ M_PK + c_K / 2 := by
        have := norm_sub_le (P_ref z) (c (sh n))
        linarith [hMPK_bd z hz, (hN₀ (sh n) (Nat.le_add_left _ _)).2.1]
      have hk_le : k z ≤ k_hi := hk_hi_bd z (subset_closure (hK_Ω hz))
      have hk_nn : 0 ≤ k z := hk_lo_pos.le.trans (hk_min z (subset_closure (hK_Ω hz)))
      exact mul_le_mul hk_le (pow_le_pow_left₀ (norm_nonneg _) hPc_le 2) (sq_nonneg _) hk_hi_pos.le)
    (fun n => ε (sh n) * a_lo⁻¹) (fun n => ‖c (sh n)‖ * C_w_err) (fun n => ε (sh n) * M_aB)
    (fun n => mul_nonneg (hε_pos (sh n)).le (inv_nonneg.mpr ha_lo_pos.le))
    (fun n => mul_nonneg (norm_nonneg _) (by dsimp [C_w_err]; positivity))
    (by simpa using (hε_t.comp (tendsto_add_atTop_nat N₀)).mul_const a_lo⁻¹)
    (by simpa using (hc_t.comp (tendsto_add_atTop_nat N₀)).mul_const C_w_err)
    (by simpa using (hε_t.comp (tendsto_add_atTop_nat N₀)).mul_const M_aB)
    (fun n z hz => by
      have hz_cl : z ∈ closure Ω := subset_closure (((hζ_ts.trans (Metric.ball_subset_closedBall.trans
        ((Metric.closedBall_subset_closedBall hr₂_lt.le).trans hcl_r)))) hz)
      rw [hDχ (sh n) z hz_cl]; dsimp [χ_lim]; rw [hae_eq z hz_cl]
      have ha_p := (hc.2.2.2.2.2 z hz_cl).2.1
      have hε_p := hε_pos (sh n)
      have heq : ((1 + ε (sh n)) * a z)⁻¹ - (a z)⁻¹ = -(ε (sh n) / ((1 + ε (sh n)) * a z)) := by
        field_simp [ha_p.ne', (by linarith : 1 + ε (sh n) ≠ 0)]; ring
      rw [heq, abs_neg, abs_of_pos (by positivity)]
      exact (div_le_div_of_nonneg_left hε_p.le ha_lo_pos
        (by nlinarith [ha_min z hz_cl, hε_p, ha_lo_pos])).trans_eq (div_eq_mul_inv _ _))
    (fun n z hz => by
      unfold wFun; rw [hDk (sh n), hDP (sh n)]; dsimp [w_lim]
      have hz_cl : z ∈ closure Ω := subset_closure (hK_Ω hz)
      have hk_ge : k_lo ≤ k z := hk_min z hz_cl
      have hk_le : k z ≤ k_hi := hk_hi_bd z hz_cl
      have hk_p : 0 < k z := hk_lo_pos.trans_le hk_ge
      have hPr_ge : c_K ≤ ‖P_ref z‖ := hK_min z hz
      have hPr_le : ‖P_ref z‖ ≤ M_PK := hMPK_bd z hz
      have hcn : ‖c (sh n)‖ < c_K / 2 := (hN₀ (sh n) (Nat.le_add_left _ _)).2.1
      have hPc_ge : c_K / 2 ≤ ‖P_ref z - c (sh n)‖ := by linarith [norm_sub_norm_le (P_ref z) (c (sh n))]
      have hPc_le : ‖P_ref z - c (sh n)‖ ≤ M_PK + c_K / 2 := by
        have := norm_sub_le (P_ref z) (c (sh n)); linarith
      have hd_abs : |‖P_ref z‖ - ‖P_ref z - c (sh n)‖| ≤ ‖c (sh n)‖ := by
        simpa [sub_sub_cancel] using abs_norm_sub_norm_le (P_ref z) (P_ref z - c (sh n))
      have hP1 : 0 < ‖P_ref z - c (sh n)‖ := by linarith
      have hP2 : 0 < ‖P_ref z‖ := by linarith
      have hMPK_nn : 0 ≤ M_PK := by linarith
      have hd1_p : 0 < k z * ‖P_ref z - c (sh n)‖ ^ 2 := mul_pos hk_p (pow_pos hP1 2)
      have hd2_p : 0 < k z * ‖P_ref z‖ ^ 2 := mul_pos hk_p (pow_pos hP2 2)
      have hdiff_eq : (k z * ‖P_ref z - c (sh n)‖ ^ 2)⁻¹ - (k z * ‖P_ref z‖ ^ 2)⁻¹ =
          k z * (‖P_ref z‖ - ‖P_ref z - c (sh n)‖) * (‖P_ref z‖ + ‖P_ref z - c (sh n)‖) /
            ((k z * ‖P_ref z - c (sh n)‖ ^ 2) * (k z * ‖P_ref z‖ ^ 2)) := by
        field_simp [hk_p.ne', hP1.ne', hP2.ne']; ring
      rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hd1_p hd2_p), abs_mul, abs_mul,
          abs_of_pos hk_p, abs_of_nonneg (by linarith : 0 ≤ ‖P_ref z‖ + ‖P_ref z - c (sh n)‖)]
      have hnum : k z * |‖P_ref z‖ - ‖P_ref z - c (sh n)‖| * (‖P_ref z‖ + ‖P_ref z - c (sh n)‖) ≤
          ‖c (sh n)‖ * (k_hi * (2 * M_PK + c_K / 2)) := by
        have h1 : k z * |‖P_ref z‖ - ‖P_ref z - c (sh n)‖| ≤ k_hi * ‖c (sh n)‖ :=
          mul_le_mul hk_le hd_abs (abs_nonneg _) hk_hi_pos.le
        have h2 := mul_le_mul h1 (by linarith : ‖P_ref z‖ + ‖P_ref z - c (sh n)‖ ≤ 2 * M_PK + c_K / 2)
          (by linarith) (by positivity)
        linarith
      have hden : k_lo ^ 2 * (c_K / 2) ^ 2 * c_K ^ 2 ≤ (k z * ‖P_ref z - c (sh n)‖ ^ 2) * (k z * ‖P_ref z‖ ^ 2) := by
        have h1 : k_lo * (c_K / 2) ^ 2 ≤ k z * ‖P_ref z - c (sh n)‖ ^ 2 :=
          mul_le_mul hk_ge (pow_le_pow_left₀ (by positivity) hPc_ge 2) (by positivity) hk_p.le
        have h2 : k_lo * c_K ^ 2 ≤ k z * ‖P_ref z‖ ^ 2 :=
          mul_le_mul hk_ge (pow_le_pow_left₀ hcK_pos.le hPr_ge 2) (by positivity) hk_p.le
        have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith [show (k_lo * (c_K / 2) ^ 2) * (k_lo * c_K ^ 2) = k_lo ^ 2 * (c_K / 2) ^ 2 * c_K ^ 2 by ring]
      dsimp [C_w_err]; exact (div_le_div₀ (mul_nonneg (norm_nonneg _) (by positivity)) hnum (by positivity) hden).trans_eq (by ring))
    (fun n z hz => hHε_unif (sh n) z hz)
    (fun g hg1 hg2 hg3 => (hY0_w g hg1 hg2 hg3).comp (tendsto_add_atTop_nat N₀))
  dsimp only [χ_lim, w_lim, Pi.inv_apply] at hlim
  rw [hflux_lim ζ hζ_cd hζ_cs hζ_rg hζ_one hζ_ts] at hlim
  have hlt_neg : 2 * Real.pi * (-(m : ℝ)) < -Real.pi := by
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    nlinarith [Real.pi_pos]
  have hev_lt := hlim.eventually (gt_mem_nhds hlt_neg)
  rw [Filter.eventually_atTop] at hev_lt ⊢
  obtain ⟨N₁, hN₁⟩ := hev_lt
  refine ⟨N₁ + N₀, fun n hn => ?_⟩
  have := hN₁ (n - N₀) (by omega)
  have hsh : n - N₀ + N₀ = n := by omega
  change 2 * Real.pi * ∑ i ∈ S' (n - N₀ + N₀), (d (n - N₀ + N₀) i : ℝ) < -Real.pi at this
  rw [hsh] at this
  have hreal : (∑ i ∈ S' n, d n i : ℝ) < -1 / 2 := by nlinarith [Real.pi_pos]
  have hint : (∑ i ∈ S' n, d n i : ℤ) < 0 := by
    by_contra hge; push Not at hge
    have : (0 : ℝ) ≤ (∑ i ∈ S' n, d n i : ℤ) := by exact_mod_cast hge
    push_cast at this; linarith
  change ∑ i ∈ S' n, d n i ≤ -1; omega

private lemma step5_WS_le {Ω : Set ℂ} {k a s q H : ℂ → ℝ}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H)
    {z₀ : ℂ} {r : ℝ} (hcl_r : Metric.closedBall z₀ r ⊆ Ω) (hr_pos : 0 < r)
    {ζ : ℂ → ℝ} (hζ_cd : ContDiff ℝ smTop ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_one : ∀ z ∈ Metric.closedBall z₀ (r / 2), ζ z = 1)
    (hζ_ts : tsupport ζ ⊆ Metric.ball z₀ (3 * r / 4))
    (Dn : WeightData Ω) (S' : Finset (Fin Dn.N))
    (hKnz : ∀ i : Fin Dn.N, Dn.zs i ∉ Metric.closedBall z₀ (3 * r / 4) \ Metric.ball z₀ (r / 2))
    (hS'_eq : S' = Finset.univ.filter fun i => Dn.zs i ∈ Metric.ball z₀ (r / 2))
    {P_ref : ℂ → ℂ} {c_n : ℂ} {ε_n k_lo a_lo c_K χ_hi w_hi C_ζ : ℝ}
    (hε_pos : 0 < ε_n) (hk_lo_pos : 0 < k_lo) (ha_lo_pos : 0 < a_lo)
    (hχ_hi_pos : 0 < χ_hi) (hw_hi_pos : 0 < w_hi)
    (hχ_hi_def : χ_hi = a_lo⁻¹) (hw_hi_def : w_hi = (k_lo * (c_K / 2) ^ 2)⁻¹)
    (hCζ_def : C_ζ = Real.sqrt ((2 * Real.pi)⁻¹ * (χ_hi * (∫ z in Ω, ζ z ^ 2) + w_hi * (∫ z in Ω, (dx ζ z ^ 2 + dy ζ z ^ 2)))))
    (hc_lt : ‖c_n‖ < c_K / 2)
    (hk_min : ∀ z ∈ closure Ω, k_lo ≤ k z) (ha_min : ∀ z ∈ closure Ω, a_lo ≤ a z)
    (hK_min : ∀ z ∈ Metric.closedBall z₀ (3 * r / 4) \ Metric.ball z₀ (r / 2), c_K ≤ ‖P_ref z‖)
    (hDk : Dn.k = k)
    (hDχ : ∀ z ∈ closure Ω, Dn.χ z = ((1 + ε_n) * a z)⁻¹)
    (hDP : Dn.P = fun z => P_ref z - c_n) :
    ‖∑ i ∈ S', Vvec hΩ Dn i‖ ≤ C_ζ := by
  let r₁ : ℝ := r / 2
  let r₂ : ℝ := 3 * r / 4
  have hr₂_lt : r₂ < r := by dsimp [r₂]; linarith
  let K : Set ℂ := Metric.closedBall z₀ r₂ \ Metric.ball z₀ r₁
  have hK_Ω : K ⊆ Ω := Set.sdiff_subset.trans ((Metric.closedBall_subset_closedBall hr₂_lt.le).trans hcl_r)
  have hζ_tf : IsTestFun Dn ζ :=
    ⟨hζ_cd, hζ_cs, hζ_ts.trans (Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall hr₂_lt.le).trans hcl_r)),
      fun i => by
        by_cases hin : Dn.zs i ∈ Metric.ball z₀ r₁
        · obtain ⟨ρi, hρi, hsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball _ hin
          exact ⟨ρi, hρi, fun z hz => by rw [hζ_one z (Metric.ball_subset_closedBall (hsub hz)), hζ_one _ (Metric.ball_subset_closedBall hin)]⟩
        · have hnot : Dn.zs i ∉ Metric.closedBall z₀ r₂ := fun hcb => hKnz i ⟨hcb, hin⟩
          obtain ⟨ρi, hρi, hsub⟩ := Metric.isOpen_iff.mp Metric.isClosed_closedBall.isOpen_compl _ hnot
          exact ⟨ρi, hρi, fun z hz => by
            rw [image_eq_zero_of_notMem_tsupport fun ht => hsub hz (Metric.ball_subset_closedBall (hζ_ts ht)),
                image_eq_zero_of_notMem_tsupport fun ht => hnot (Metric.ball_subset_closedBall (hζ_ts ht))]⟩⟩
  have hζ_S : (∀ i ∈ S', ζ (Dn.zs i) = 1) ∧ ∀ j ∈ S'ᶜ, ζ (Dn.zs j) = 0 := by
    subst hS'_eq
    exact ⟨fun i hi => hζ_one _ (Metric.ball_subset_closedBall (Finset.mem_filter.mp hi).2),
      fun j hj => image_eq_zero_of_notMem_tsupport fun ht =>
        (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_contra hnb; exact hKnz j ⟨Metric.ball_subset_closedBall (hζ_ts ht), hnb⟩⟩)⟩
  have h1 := WS_norm_le_embedTest hΩ Dn S' hζ_tf hζ_S.1 hζ_S.2
  have hdx_sub : tsupport (dx ζ) ⊆ K := fun z hz => by
    have hds : tsupport (dx ζ) ⊆ tsupport ζ := closure_minimal (fun w hw => by
      by_contra hn; exact hw (by
        have ht : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
          simpa only [Complex.ofReal_zero, add_zero] using
            (tendsto_const_nhds (x := w)).add (Complex.continuous_ofReal.tendsto 0)
        change deriv (fun t : ℝ => ζ (w + (t : ℂ))) 0 = 0
        have heq : (fun t : ℝ => ζ (w + (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
          ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)
        rw [heq.deriv_eq]; exact deriv_const 0 0)) isClosed_closure
    refine ⟨Metric.ball_subset_closedBall (hζ_ts (hds hz)), fun hb => notMem_tsupport_iff_eventuallyEq.mpr ?_ hz⟩
    exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hb) fun w hw => by
      have ht : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
        simpa only [Complex.ofReal_zero, add_zero] using
          (tendsto_const_nhds (x := w)).add (Complex.continuous_ofReal.tendsto 0)
      change deriv (fun t : ℝ => ζ (w + (t : ℂ))) 0 = 0
      have heq : (fun t : ℝ => ζ (w + (t : ℂ))) =ᶠ[𝓝 0] fun _ => (1 : ℝ) :=
        ht.eventually (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun u hu => hζ_one u (Metric.ball_subset_closedBall hu))
      rw [heq.deriv_eq]; exact deriv_const 0 1
  have hdy_sub : tsupport (dy ζ) ⊆ K := fun z hz => by
    have hds : tsupport (dy ζ) ⊆ tsupport ζ := closure_minimal (fun w hw => by
      by_contra hn; exact hw (by
        have ht : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
          simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
            (tendsto_const_nhds (x := w)).add ((tendsto_const_nhds (x := Complex.I)).mul (Complex.continuous_ofReal.tendsto 0))
        change deriv (fun t : ℝ => ζ (w + Complex.I * (t : ℂ))) 0 = 0
        have heq : (fun t : ℝ => ζ (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
          ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)
        rw [heq.deriv_eq]; exact deriv_const 0 0)) isClosed_closure
    refine ⟨Metric.ball_subset_closedBall (hζ_ts (hds hz)), fun hb => notMem_tsupport_iff_eventuallyEq.mpr ?_ hz⟩
    exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hb) fun w hw => by
      have ht : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
          (tendsto_const_nhds (x := w)).add ((tendsto_const_nhds (x := Complex.I)).mul (Complex.continuous_ofReal.tendsto 0))
      change deriv (fun t : ℝ => ζ (w + Complex.I * (t : ℂ))) 0 = 0
      have heq : (fun t : ℝ => ζ (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => (1 : ℝ) :=
        ht.eventually (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun u hu => hζ_one u (Metric.ball_subset_closedBall hu))
      rw [heq.deriv_eq]; exact deriv_const 0 1
  have h2 := norm_embedTest_le_of_bounds hΩ Dn hζ_tf ⟨hdx_sub, hdy_sub⟩ hχ_hi_pos.le hw_hi_pos.le
    (fun z hz => by
      rw [hDχ z hz, hχ_hi_def]
      exact inv_anti₀ ha_lo_pos (by nlinarith [ha_min z hz, hε_pos, ha_lo_pos, (hc.2.2.2.2.2 z hz).2.1]))
    (fun z hz => by
      unfold wFun; rw [hDk, hDP, hw_hi_def]
      have hP_lb : c_K / 2 ≤ ‖P_ref z - c_n‖ := by linarith [norm_sub_norm_le (P_ref z) c_n, hK_min z hz]
      have hk_ge : k_lo ≤ k z := hk_min z (subset_closure (hK_Ω hz))
      have hcK2_pos : 0 < c_K / 2 := lt_of_le_of_lt (norm_nonneg c_n) hc_lt
      exact inv_anti₀ (mul_pos hk_lo_pos (pow_pos hcK2_pos 2))
        (mul_le_mul hk_ge (pow_le_pow_left₀ hcK2_pos.le hP_lb 2) (pow_nonneg hcK2_pos.le 2) (hk_lo_pos.le.trans hk_ge)))
  have hsq : ‖embedTest hΩ Dn ζ hζ_tf‖ ≤ C_ζ := by
    rw [hCζ_def, ← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt h2
  exact h1.trans hsq

private lemma step5_x_small {Ω : Set ℂ} (hΩ : SmoothDom Ω) (Dn : WeightData Ω)
    {z₀ : ℂ} {ρ_avg δ_z L_P k_hi χ_lo η h_val hε_n ε_n M_aB C_max : ℝ}
    (hρ_avg_pos : 0 < ρ_avg) (hLP_pos : 0 < L_P) (hk_hi_pos : 0 < k_hi) (hχ_lo_pos : 0 < χ_lo)
    (hδz_pos : 0 < δ_z) (hδz_lt : δ_z < ρ_avg) (hη_pos : 0 < η)
    (hρ_sub_Ω : Metric.closedBall z₀ (2 * ρ_avg) ⊆ Ω)
    (hk_bd_n : ∀ z ∈ closure Ω, Dn.k z ≤ k_hi)
    (hχ_lo_n : ∀ z ∈ closure Ω, χ_lo ≤ Dn.χ z)
    (havg_lip_le : 2 * ρ_avg * L_P * Real.sqrt k_hi * C_max ≤ η / 32)
    (hsd_1le : (Real.pi * ρ_avg ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / χ_lo * (8 * Real.pi * ρ_avg * δ_z)) * C_max ≤ η / 32)
    (Hε_n : ℂ → ℝ) (hHε_c : ContinuousOn Hε_n (closure Ω))
    (hHε_unif : ∀ z ∈ closure Ω, |Hε_n z - h_val| ≤ ε_n * M_aB)
    (hhε_lo : h_val - η / 32 ≤ hε_n) (hhε_up : hε_n ≤ h_val + η / 32) (hεM : ε_n * M_aB ≤ η / 32)
    (Yn : XSub hΩ Dn) (hYn_le : ‖Yn‖ ≤ C_max)
    (havg_n : |(Real.pi * ρ_avg ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall z₀ ρ_avg, (comp0 Yn.1 z + Hε_n z)| ≤ η / 8)
    (i : Fin Dn.N) (hLP_i : ∀ z ∈ Ω, ‖Dn.P z‖ ≤ L_P * ‖z - Dn.zs i‖)
    (hclose : ‖Dn.zs i - z₀‖ ≤ δ_z) :
    |evalCLM hΩ Dn i Yn + hε_n| ≤ η / 4 := by
  have h1 := trace_avg_lipschitz_X hΩ Dn i hρ_avg_pos hLP_pos hk_hi_pos hk_bd_n hLP_i Yn
  have h2 := avg_ball_symmDiff_bound hΩ Dn hχ_lo_pos hχ_lo_n hδz_pos hδz_lt hclose Yn
  have h1' : |evalCLM hΩ Dn i Yn - (Real.pi * ρ_avg ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall (Dn.zs i) ρ_avg, comp0 Yn.1 z| ≤ η / 32 :=
    h1.trans ((mul_le_mul_of_nonneg_left hYn_le (by positivity)).trans havg_lip_le)
  have h2' : |((Real.pi * ρ_avg ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall (Dn.zs i) ρ_avg, comp0 Yn.1 z) -
      (Real.pi * ρ_avg ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall z₀ ρ_avg, comp0 Yn.1 z| ≤ η / 32 :=
    h2.trans ((mul_le_mul_of_nonneg_left hYn_le (by positivity)).trans hsd_1le)
  have hΩ_cap : Ω ∩ Metric.closedBall z₀ ρ_avg = Metric.closedBall z₀ ρ_avg :=
    Set.inter_eq_self_of_subset_right ((Metric.closedBall_subset_closedBall (by linarith)).trans hρ_sub_Ω)
  have hvol_ρ : (volume (Metric.closedBall z₀ ρ_avg)).toReal = Real.pi * ρ_avg ^ 2 := by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hρ_avg_pos.le]; simp; ring
  have hH_avg : |(Real.pi * ρ_avg ^ 2)⁻¹ * (∫ z in Metric.closedBall z₀ ρ_avg, Hε_n z) - hε_n| ≤ η / 16 := by
    have hiH : IntegrableOn Hε_n (Metric.closedBall z₀ ρ_avg) :=
      (intOn_of_contOn_compact hΩ.2.2.1 hHε_c).mono_set ((Metric.closedBall_subset_closedBall (by linarith)).trans hρ_sub_Ω)
    have heq : (Real.pi * ρ_avg ^ 2)⁻¹ * (∫ z in Metric.closedBall z₀ ρ_avg, Hε_n z) - hε_n =
        (Real.pi * ρ_avg ^ 2)⁻¹ * ∫ z in Metric.closedBall z₀ ρ_avg, (Hε_n z - hε_n) := by
      rw [MeasureTheory.integral_sub hiH (integrableOn_const (C := hε_n) measure_closedBall_lt_top.ne),
          setIntegral_const, smul_eq_mul, Measure.real, hvol_ρ, mul_sub]
      have hpi : (Real.pi * ρ_avg ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpi]
    rw [heq, abs_mul, abs_of_pos (by positivity)]
    have hbd := (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (hiH.sub (integrableOn_const (C := hε_n) measure_closedBall_lt_top.ne)).norm
      (integrableOn_const (C := η / 16) measure_closedBall_lt_top.ne) measurableSet_closedBall fun z hz => by
        have hz_cl := subset_closure ((Metric.closedBall_subset_closedBall (by linarith)).trans hρ_sub_Ω hz)
        change |Hε_n z - hε_n| ≤ η / 16
        have hsub := abs_le.mp (hHε_unif z hz_cl)
        rw [abs_le]; constructor <;> linarith)
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_ρ] at hbd
    have hpi : (Real.pi * ρ_avg ^ 2 : ℝ) ≠ 0 := by positivity
    calc (Real.pi * ρ_avg ^ 2)⁻¹ * |∫ z in Metric.closedBall z₀ ρ_avg, (Hε_n z - hε_n)|
        ≤ (Real.pi * ρ_avg ^ 2)⁻¹ * (Real.pi * ρ_avg ^ 2 * (η / 16)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = η / 16 := by field_simp [hpi]
  have hsplit_YH : ∫ z in Metric.closedBall z₀ ρ_avg, (comp0 Yn.1 z + Hε_n z) =
      (∫ z in Metric.closedBall z₀ ρ_avg, comp0 Yn.1 z) + ∫ z in Metric.closedBall z₀ ρ_avg, Hε_n z := by
    obtain ⟨hi0, _⟩ := setIntegral_abs_comp0_le hΩ Dn hχ_lo_pos hχ_lo_n measurableSet_closedBall
      ((Metric.closedBall_subset_closedBall (by linarith : ρ_avg ≤ 2 * ρ_avg)).trans hρ_sub_Ω) Yn.1
    exact MeasureTheory.integral_add hi0
      ((intOn_of_contOn_compact hΩ.2.2.1 hHε_c).mono_set
        ((Metric.closedBall_subset_closedBall (by linarith : ρ_avg ≤ 2 * ρ_avg)).trans hρ_sub_Ω))
  rw [hΩ_cap] at h2' havg_n
  rw [hsplit_YH, mul_add] at havg_n
  set avg_i := (Real.pi * ρ_avg ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall (Dn.zs i) ρ_avg, comp0 Yn.1 z
  set avg_0 := (Real.pi * ρ_avg ^ 2)⁻¹ * ∫ z in Metric.closedBall z₀ ρ_avg, comp0 Yn.1 z
  set avg_H := (Real.pi * ρ_avg ^ 2)⁻¹ * ∫ z in Metric.closedBall z₀ ρ_avg, Hε_n z
  have h1'' : |evalCLM hΩ Dn i Yn - avg_i| ≤ η / 32 := h1'
  have h2'' : |avg_i - avg_0| ≤ η / 32 := h2'
  have hH'' : |avg_H - hε_n| ≤ η / 16 := hH_avg
  have ha'' : |avg_0 + avg_H| ≤ η / 8 := havg_n
  rw [abs_le] at h1'' h2'' hH'' ha'' ⊢
  constructor <;> linarith

private lemma step5_G_i0_lo {Ω : Set ℂ} (hΩ : SmoothDom Ω) (Dn : WeightData Ω)
    {z₀ : ℂ} {ρ_avg δ_z L_P k_hi χ_lo η h_val hε_n C_max C_G : ℝ}
    (hρ_avg_pos : 0 < ρ_avg) (hLP_pos : 0 < L_P) (hk_hi_pos : 0 < k_hi) (hχ_lo_pos : 0 < χ_lo)
    (hδz_pos : 0 < δ_z) (h2δz_lt_ρ : 2 * δ_z < ρ_avg) (hη_pos : 0 < η)
    (hC_G_def : C_G = Real.sqrt (2 * (h_val + 1))) (hCG_le : C_G ≤ C_max)
    (hk_bd_n : ∀ z ∈ closure Ω, Dn.k z ≤ k_hi)
    (hχ_lo_n : ∀ z ∈ closure Ω, χ_lo ≤ Dn.χ z)
    (havg_lip_le : 2 * ρ_avg * L_P * Real.sqrt k_hi * C_max ≤ η / 32)
    (hsd_2le : (Real.pi * ρ_avg ^ 2)⁻¹ * Real.sqrt (2 * Real.pi / χ_lo * (8 * Real.pi * ρ_avg * (2 * δ_z))) * C_max ≤ η / 32)
    (hhε_hi : hε_n ≤ h_val + 1)
    {i0 i : Fin Dn.N}
    (hG_diag_le : Gmat hΩ Dn i0 i0 ≤ 2 * hε_n)
    (hdiag_lo : 2 * hε_n - 3 * η / 4 ≤ Gmat hΩ Dn i0 i0)
    (hLP_i : ∀ z ∈ Ω, ‖Dn.P z‖ ≤ L_P * ‖z - Dn.zs i‖)
    (hLP_i0 : ∀ z ∈ Ω, ‖Dn.P z‖ ≤ L_P * ‖z - Dn.zs i0‖)
    (hclose_i : ‖Dn.zs i - z₀‖ ≤ δ_z) (hclose_i0 : ‖Dn.zs i0 - z₀‖ ≤ δ_z) :
    2 * hε_n - η ≤ Gmat hΩ Dn i i0 := by
  have hG_norm : ‖Gvec hΩ Dn i0‖ ≤ C_max := by
    have hsq : ‖Gvec hΩ Dn i0‖ ^ 2 = Gmat hΩ Dn i0 i0 := by
      rw [← real_inner_self_eq_norm_sq]; rfl
    have hle : Gmat hΩ Dn i0 i0 ≤ 2 * (h_val + 1) := by linarith
    exact (show ‖Gvec hΩ Dn i0‖ ≤ C_G by
      rw [hC_G_def, ← Real.sqrt_sq (norm_nonneg _), hsq]; exact Real.sqrt_le_sqrt hle).trans hCG_le
  have h1 := (trace_avg_lipschitz_X hΩ Dn i hρ_avg_pos hLP_pos hk_hi_pos hk_bd_n hLP_i (Gvec hΩ Dn i0)).trans
    ((mul_le_mul_of_nonneg_left hG_norm (by positivity)).trans havg_lip_le)
  have h2 := (trace_avg_lipschitz_X hΩ Dn i0 hρ_avg_pos hLP_pos hk_hi_pos hk_bd_n hLP_i0 (Gvec hΩ Dn i0)).trans
    ((mul_le_mul_of_nonneg_left hG_norm (by positivity)).trans havg_lip_le)
  have hdist : ‖Dn.zs i - Dn.zs i0‖ ≤ 2 * δ_z := by
    calc ‖Dn.zs i - Dn.zs i0‖ = ‖(Dn.zs i - z₀) - (Dn.zs i0 - z₀)‖ := by ring_nf
      _ ≤ ‖Dn.zs i - z₀‖ + ‖Dn.zs i0 - z₀‖ := norm_sub_le _ _
      _ ≤ δ_z + δ_z := add_le_add hclose_i hclose_i0
      _ = 2 * δ_z := by ring
  have h3 := (avg_ball_symmDiff_bound hΩ Dn hχ_lo_pos hχ_lo_n (by positivity) h2δz_lt_ρ hdist (Gvec hΩ Dn i0)).trans
    ((mul_le_mul_of_nonneg_left hG_norm (by positivity)).trans hsd_2le)
  have hev_i : evalCLM hΩ Dn i (Gvec hΩ Dn i0) = Gmat hΩ Dn i i0 := (inner_Gvec hΩ Dn i (Gvec hΩ Dn i0)).symm
  have hev_i0 : evalCLM hΩ Dn i0 (Gvec hΩ Dn i0) = Gmat hΩ Dn i0 i0 := (inner_Gvec hΩ Dn i0 (Gvec hΩ Dn i0)).symm
  rw [hev_i] at h1; rw [hev_i0] at h2
  linarith [(abs_le.mp h1).1, (abs_le.mp h2).2, (abs_le.mp h3).1, hdiag_lo, hη_pos]

lemma cluster_contradiction_core {Ω : Set ℂ} {k a a_ext s q H : ℂ → ℝ} {h_val : ℝ}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hh_pos : 0 < h_val)
    (hae_cd : ContDiff ℝ smTop a_ext) (hae_pos : ∀ z : ℂ, 0 < a_ext z)
    (hae_eq : ∀ z ∈ closure Ω, a_ext z = a z)
    {P_ref : ℂ → ℂ} (hP_cd : ContDiff ℝ smTop P_ref)
    {z₀ : ℂ} {r : ℝ} {m : ℕ} (hr_pos : 0 < r) (hm_ge1 : 1 ≤ m)
    (hcl_r : Metric.closedBall z₀ r ⊆ Ω)
    (hP_z0 : P_ref z₀ = 0)
    (hP_nz : ∀ z ∈ Metric.closedBall z₀ r, z ≠ z₀ → P_ref z ≠ 0)
    {Y_lim : ℂ → ℝ} (hY_lim_i : IntegrableOn Y_lim Ω)
    (hY_lim_cont : ContinuousOn Y_lim Ω)
    (hY_lim_nn : ∀ z ∈ Ω, 0 ≤ Y_lim z)
    (hY_lim_z0 : Y_lim z₀ = 0)
    (hflux_lim : ∀ ζ : ℂ → ℝ, ContDiff ℝ smTop ζ → HasCompactSupport ζ →
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
      (∀ z ∈ Metric.closedBall z₀ (r / 2), ζ z = 1) →
      tsupport ζ ⊆ Metric.ball z₀ (3 * r / 4) →
      ∫ z in Ω, ((a_ext z)⁻¹ * ζ z * Y_lim z -
        (dx (fun z => (k z * ‖P_ref z‖ ^ 2)⁻¹ * dx ζ z) z +
         dy (fun z => (k z * ‖P_ref z‖ ^ 2)⁻¹ * dy ζ z) z) * Y_lim z) =
        2 * Real.pi * (-(m : ℝ)))
    {C_Y M_aB : ℝ} (hCY_nn : 0 ≤ C_Y) (hMaB_nn : 0 ≤ M_aB)
    (D : ℕ → WeightData Ω) (Hε : ℕ → ℂ → ℝ) (uH : ∀ n, XSub hΩ (D n))
    (d : ∀ n, Fin (D n).N → ℤ) (c : ℕ → ℂ) (ε hε_bd δ : ℕ → ℝ)
    (hε_pos : ∀ n, 0 < ε n) (hε_t : Tendsto ε atTop (𝓝 0))
    (hc_t : Tendsto (fun n => ‖c n‖) atTop (𝓝 0))
    (hHε_c : ∀ n, ContinuousOn (Hε n) (closure Ω))
    (hHε_nn : ∀ n, ∀ z ∈ closure Ω, 0 ≤ Hε n z)
    (hHε_le : ∀ n, ∀ z ∈ closure Ω, Hε n z ≤ hε_bd n)
    (hHε_unif : ∀ n, ∀ z ∈ closure Ω, |Hε n z - h_val| ≤ ε n * M_aB)
    (hhε_t : Tendsto hε_bd atTop (𝓝 h_val))
    (hδ_nn : ∀ n, 0 ≤ δ n) (hδ_t : Tendsto δ atTop (𝓝 0))
    (hDk : ∀ n, (D n).k = k)
    (hDχ : ∀ n, ∀ z ∈ closure Ω, (D n).χ z = ((1 + ε n) * a z)⁻¹)
    (hDP : ∀ n, (D n).P = fun z => P_ref z - c n)
    (huH : ∀ n (V : XSub hΩ (D n)), @inner ℝ (XSub hΩ (D n)) _ (uH n) V = ∫ z, Hε n z * comp0 V.1 z ∂μχ (D n))
    (hdiff : ∀ n, let Y := (∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n
      ∀ i j : Fin (D n).N, 2 * ((evalCLM hΩ (D n) i Y + hε_bd n) - (evalCLM hΩ (D n) j Y + hε_bd n)) +
        Gmat hΩ (D n) i i + Gmat hΩ (D n) j j - 2 * Gmat hΩ (D n) i j ≥ -δ n)
    (hsingle_neg : ∀ n, let Y := (∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n
      ∀ i : Fin (D n).N, d n i ≠ 0 → Gmat hΩ (D n) i i + 2 * evalCLM hΩ (D n) i Y ≥ -δ n)
    (hG_diag_le : ∀ n, ∀ i : Fin (D n).N, d n i ≠ 0 → Gmat hΩ (D n) i i ≤ 2 * hε_bd n)
    (hY_comp0_bd : ∀ n, let Y := (∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n
      ∀ᵐ z ∂μχ (D n), |comp0 Y.1 z| ≤ hε_bd n)
    (hY_norm : ∀ n, ‖(∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n‖ ≤ C_Y)
    (hY0_w : ∀ g : ℂ → ℝ, ContDiff ℝ smTop g → HasCompactSupport g → tsupport g ⊆ Ω →
      Tendsto (fun n => ∫ z in Ω, g z * (comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z + Hε n z)) atTop
        (𝓝 (∫ z in Ω, g z * Y_lim z))) :
    False := by
  let Y : ∀ n, XSub hΩ (D n) := fun n => (∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n
  let r₁ : ℝ := r / 2
  let r₂ : ℝ := 3 * r / 4
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt : r₂ < r := by dsimp [r₂]; linarith
  let K : Set ℂ := Metric.closedBall z₀ r₂ \ Metric.ball z₀ r₁
  have hK_c : IsCompact K := (isCompact_closedBall z₀ r₂).diff Metric.isOpen_ball
  have hK_sub_r : K ⊆ Metric.closedBall z₀ r := Set.sdiff_subset.trans (Metric.closedBall_subset_closedBall hr₂_lt.le)
  have hK_Ω : K ⊆ Ω := hK_sub_r.trans hcl_r
  have hK_ne : K.Nonempty := ⟨z₀ + (r₁ : ℂ),
    Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; simp [abs_of_pos hr₁_pos]; linarith),
    fun hb => by rw [Metric.mem_ball, dist_eq_norm] at hb; simp [abs_of_pos hr₁_pos] at hb⟩
  obtain ⟨ζ, hζ_cd, hζ_cs, hζ_rg, hζ_one, hζ_ts⟩ := exists_smooth_annulus_cutoff z₀ hr₁_pos hr₁₂
  have hcl_ne : (closure Ω).Nonempty := ⟨z₀, subset_closure (hcl_r (Metric.mem_closedBall_self hr_pos.le))⟩
  obtain ⟨zk, hzk, hk_min⟩ := hΩ.2.2.1.exists_isMinOn hcl_ne hc.1.continuous.continuousOn
  obtain ⟨za, hza, ha_min⟩ := hΩ.2.2.1.exists_isMinOn hcl_ne hc.2.1.continuous.continuousOn
  obtain ⟨Mk0, hMk0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.1.continuous.continuousOn
  obtain ⟨Ma0, hMa0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.2.1.continuous.continuousOn
  let k_lo := k zk; let a_lo := a za
  let k_hi := max Mk0 0; let a_hi := max Ma0 0
  have hk_lo_pos : 0 < k_lo := (hc.2.2.2.2.2 zk hzk).1
  have ha_lo_pos : 0 < a_lo := (hc.2.2.2.2.2 za hza).2.1
  have hk_hi_pos : 0 < k_hi := lt_of_lt_of_le hk_lo_pos ((le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMk0 zk hzk : |k zk| ≤ Mk0).trans (le_max_left _ _)))
  have ha_hi_pos : 0 < a_hi := lt_of_lt_of_le ha_lo_pos ((le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMa0 za hza : |a za| ≤ Ma0).trans (le_max_left _ _)))
  have hk_hi_bd : ∀ z ∈ closure Ω, k z ≤ k_hi := fun z hz => (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMk0 z hz : |k z| ≤ Mk0).trans (le_max_left _ _))
  have ha_hi_bd : ∀ z ∈ closure Ω, a z ≤ a_hi := fun z hz => (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hMa0 z hz : |a z| ≤ Ma0).trans (le_max_left _ _))
  let χ_lo : ℝ := (2 * a_hi)⁻¹
  have hχ_lo_pos : 0 < χ_lo := by positivity
  let χ_hi : ℝ := a_lo⁻¹
  have hχ_hi_pos : 0 < χ_hi := by positivity
  obtain ⟨zK, hzK, hK_min⟩ := hK_c.exists_isMinOn hK_ne hP_cd.continuous.norm.continuousOn
  obtain ⟨MPK0, hMPK0⟩ := hK_c.exists_bound_of_continuousOn hP_cd.continuous.norm.continuousOn
  let c_K : ℝ := ‖P_ref zK‖
  let M_PK : ℝ := max MPK0 c_K
  have hcK_pos : 0 < c_K := norm_pos_iff.mpr (hP_nz zK (hK_sub_r hzK) fun he => by
    have := hzK.2; rw [he] at this; exact this (Metric.mem_ball_self hr₁_pos))
  have hMPK_bd : ∀ z ∈ K, ‖P_ref z‖ ≤ M_PK := fun z hz =>
    (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hMPK0 z hz : ‖P_ref z‖ ≤ MPK0).trans (le_max_left _ _)
  let w_hi : ℝ := (k_lo * (c_K / 2) ^ 2)⁻¹
  have hw_hi_pos : 0 < w_hi := by positivity
  obtain ⟨C_ζ, hCζ_def⟩ : ∃ x : ℝ, x = Real.sqrt ((2 * Real.pi)⁻¹ * (χ_hi * (∫ z in Ω, ζ z ^ 2) + w_hi * (∫ z in Ω, (dx ζ z ^ 2 + dy ζ z ^ 2)))) := ⟨_, rfl⟩
  have hCζ_nn : 0 ≤ C_ζ := by rw [hCζ_def]; exact Real.sqrt_nonneg _
  obtain ⟨L_P, hLP_pos, hLP_all⟩ := exists_global_lipschitz_on_closure hΩ hP_cd
  -- Step 1: Choose fixed `R > 0`, `η > 0`, `ρ_avg > 0`, `δ_z > 0`
  obtain ⟨R, hR_def⟩ : ∃ x : ℝ, x = min (r₁ / 4) (1 / (4 * L_P * Real.sqrt k_hi * (C_ζ + 1))) := ⟨_, rfl⟩
  have hR_pos : 0 < R := by rw [hR_def]; positivity
  have hsmall : 2 * R * L_P * Real.sqrt k_hi * C_ζ ≤ 1 / 2 := by
    have hR1 : R ≤ 1 / (4 * L_P * Real.sqrt k_hi * (C_ζ + 1)) := by rw [hR_def]; exact min_le_right _ _
    have hden : 0 < L_P * Real.sqrt k_hi * (C_ζ + 1) := by positivity
    calc 2 * R * L_P * Real.sqrt k_hi * C_ζ
        ≤ 2 * (1 / (4 * L_P * Real.sqrt k_hi * (C_ζ + 1))) * L_P * Real.sqrt k_hi * (C_ζ + 1) := by
          have h1 := mul_le_mul_of_nonneg_right hR1 (by positivity : 0 ≤ L_P * Real.sqrt k_hi)
          have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [hCζ_nn] : 0 ≤ C_ζ + 1)
          nlinarith [mul_le_mul_of_nonneg_left (by linarith : C_ζ ≤ C_ζ + 1) (by positivity : 0 ≤ 2 * R * L_P * Real.sqrt k_hi)]
      _ = 1 / 2 := by field_simp [hden.ne']; norm_num
  obtain ⟨c_gap, hc_gap_def⟩ : ∃ x : ℝ, x = (2 * Real.pi)⁻¹ * (χ_lo * (Real.pi * R ^ 2 / 2)) := ⟨_, rfl⟩
  have hc_gap_pos : 0 < c_gap := by rw [hc_gap_def]; positivity
  obtain ⟨η, hη_def⟩ : ∃ x : ℝ, x = min (h_val / 8) ((h_val / 2) * c_gap / (8 * (C_ζ ^ 2 + 1))) := ⟨_, rfl⟩
  have hη_pos : 0 < η := by rw [hη_def]; positivity
  obtain ⟨C_G, hC_G_def⟩ : ∃ x : ℝ, x = Real.sqrt (2 * (h_val + 1)) := ⟨_, rfl⟩
  obtain ⟨C_max, hCmax_def⟩ : ∃ x : ℝ, x = max C_Y C_G := ⟨_, rfl⟩
  have hCmax_nn : 0 ≤ C_max := by rw [hCmax_def]; exact le_trans hCY_nn (le_max_left _ _)
  obtain ⟨ρ_c, hρc_pos, hρc_bd⟩ := Metric.continuousAt_iff.mp
    (hY_lim_cont.continuousAt (hΩ.1.mem_nhds (hcl_r (Metric.mem_closedBall_self hr_pos.le)))) (η / 32) (by positivity)
  obtain ⟨ρ_avg, hρ_avg_def⟩ : ∃ x : ℝ, x = min (min (r₁ / 4) (ρ_c / 2)) (η / (64 * L_P * Real.sqrt k_hi * (C_max + 1))) := ⟨_, rfl⟩
  have hρ_avg_pos : 0 < ρ_avg := by rw [hρ_avg_def]; positivity
  have havg_lip_le : 2 * ρ_avg * L_P * Real.sqrt k_hi * C_max ≤ η / 32 := by
    have h1 : ρ_avg ≤ η / (64 * L_P * Real.sqrt k_hi * (C_max + 1)) := by rw [hρ_avg_def]; exact min_le_right _ _
    have hden : 0 < L_P * Real.sqrt k_hi * (C_max + 1) := by positivity
    calc 2 * ρ_avg * L_P * Real.sqrt k_hi * C_max
        ≤ 2 * (η / (64 * L_P * Real.sqrt k_hi * (C_max + 1))) * L_P * Real.sqrt k_hi * (C_max + 1) := by
          nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ L_P * Real.sqrt k_hi),
            mul_le_mul_of_nonneg_left (by linarith : C_max ≤ C_max + 1) (by positivity : 0 ≤ 2 * ρ_avg * L_P * Real.sqrt k_hi)]
      _ = η / 32 := by field_simp [hden.ne']; ring
  obtain ⟨δ_z, hδz_pos, h2δz_lt_ρ, hsd_2le, hsd_1le⟩ :=
    pick_delta_z hρ_avg_pos hη_pos hχ_lo_pos hCmax_nn
  let K_in : Set ℂ := Metric.closedBall z₀ r₁ \ Metric.ball z₀ δ_z
  have hKin_c : IsCompact K_in := (isCompact_closedBall z₀ r₁).diff Metric.isOpen_ball
  obtain ⟨c_in, hc_in_pos, hc_in_bd⟩ : ∃ c_in : ℝ, 0 < c_in ∧ ∀ z ∈ K_in, c_in ≤ ‖P_ref z‖ := by
    by_cases hne : K_in.Nonempty
    · obtain ⟨zi, hzi, hzi_min⟩ := hKin_c.exists_isMinOn hne hP_cd.continuous.norm.continuousOn
      exact ⟨‖P_ref zi‖, norm_pos_iff.mpr (hP_nz zi (Metric.closedBall_subset_closedBall (by dsimp [r₁]; linarith) hzi.1)
        fun he => by have := hzi.2; rw [he] at this; exact this (Metric.mem_ball_self hδz_pos)), fun z hz => hzi_min hz⟩
    · exact ⟨1, one_pos, fun z hz => absurd ⟨z, hz⟩ hne⟩
  -- Step 2: Eventual smallness conditions
  have hev_ε1 : ∀ᶠ n in atTop, ε n ≤ 1 :=
    (hε_t.eventually (Metric.ball_mem_nhds 0 one_pos)).mono fun n hn => by
      linarith [le_abs_self (ε n), (by simpa [Real.dist_eq] using hn : |ε n| < 1)]
  have hev_cK : ∀ᶠ n in atTop, ‖c n‖ < c_K / 2 :=
    (hc_t.eventually (Metric.ball_mem_nhds 0 (half_pos hcK_pos))).mono fun n hn => by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn
  have hev_cin : ∀ᶠ n in atTop, ‖c n‖ < c_in :=
    (hc_t.eventually (Metric.ball_mem_nhds 0 hc_in_pos)).mono fun n hn => by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn
  have hev_hε_hi : ∀ᶠ n in atTop, hε_bd n ≤ h_val + 1 :=
    (hhε_t.eventually (Metric.ball_mem_nhds h_val one_pos)).mono fun n hn => by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hn : |hε_bd n - h_val| < 1)).2]
  have hev_hε_lo : ∀ᶠ n in atTop, h_val - η / 32 ≤ hε_bd n :=
    (hhε_t.eventually (Metric.ball_mem_nhds h_val (by positivity : 0 < η / 32))).mono fun n hn => by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hn : |hε_bd n - h_val| < η / 32)).1]
  have hev_hε_up : ∀ᶠ n in atTop, hε_bd n ≤ h_val + η / 32 :=
    (hhε_t.eventually (Metric.ball_mem_nhds h_val (by positivity : 0 < η / 32))).mono fun n hn => by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hn : |hε_bd n - h_val| < η / 32)).2]
  have hev_εM : ∀ᶠ n in atTop, ε n * M_aB ≤ η / 32 := by
    have hεM_t : Tendsto (fun n => ε n * M_aB) atTop (𝓝 0) := by
      simpa only [zero_mul] using hε_t.mul_const M_aB
    exact (hεM_t.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < η / 32))).mono fun n hn => by
      have : |ε n * M_aB| < η / 32 := by simpa only [Real.dist_eq, sub_zero] using hn
      linarith [le_abs_self (ε n * M_aB)]
  have hev_δ : ∀ᶠ n in atTop, δ n ≤ η / 4 :=
    (hδ_t.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < η / 4))).mono fun n hn => by
      linarith [le_abs_self (δ n), (by simpa [Real.dist_eq] using hn : |δ n| < η / 4)]
  -- Step 3: Weak convergence of `Y_n + Hε_n` on `closedBall z₀ ρ_avg`
  have hρ_sub_Ω : Metric.closedBall z₀ (2 * ρ_avg) ⊆ Ω :=
    (Metric.closedBall_subset_closedBall (by
      have : ρ_avg ≤ r₁ / 4 := by rw [hρ_avg_def]; exact (min_le_left _ _).trans (min_le_left _ _)
      dsimp [r₁] at this; linarith)).trans hcl_r
  have hχ_lo_ev : ∀ n, ε n ≤ 1 → ∀ z ∈ closure Ω, χ_lo ≤ (D n).χ z := fun n hε1 z hz => by
    rw [hDχ n z hz]
    exact inv_anti₀ (mul_pos (by linarith [hε_pos n]) (hc.2.2.2.2.2 z hz).2.1)
      (mul_le_mul (by linarith : 1 + ε n ≤ 2) (ha_hi_bd z hz) (hc.2.2.2.2.2 z hz).2.1.le (by norm_num))
  have hev_avg_abs : ∀ᶠ n in atTop,
      |(Real.pi * ρ_avg ^ 2)⁻¹ * ∫ z in Ω ∩ Metric.closedBall z₀ ρ_avg, (comp0 (Y n).1 z + Hε n z)| ≤ η / 8 :=
    step3_avg_abs_ev hΩ hη_pos hρ_avg_pos (by rw [hρ_avg_def]; exact (min_le_left _ _).trans (min_le_right _ _))
      hχ_lo_pos hρ_sub_Ω hY_lim_i hY_lim_nn hρc_bd hY_lim_z0
      D Hε Y ε hε_bd hHε_c hHε_unif hY_comp0_bd hχ_lo_ev hev_ε1 hev_hε_up hev_εM hY0_w
  -- Step 4: `cluster_flux_tendsto` gives `∑_{i ∈ S_n} d_n i ≤ -1` eventually
  let S' : ∀ n, Finset (Fin (D n).N) := fun n => Finset.univ.filter fun i => (D n).zs i ∈ Metric.ball z₀ r₁
  have hK_nz_ev : ∀ᶠ n in atTop, ∀ i : Fin (D n).N, (D n).zs i ∉ K :=
    hev_cK.mono fun n hcn i hi => by
      have hp0 : (D n).P ((D n).zs i) = 0 := by
        have := ((D n).hP_near i ((D n).zs i) (Metric.mem_closedBall_self (D n).hr_pos.le)).2
        simp at this; exact this
      rw [hDP n] at hp0
      have heq : P_ref ((D n).zs i) = c n := sub_eq_zero.mp hp0
      have hge : c_K ≤ ‖P_ref ((D n).zs i)‖ := hK_min hi
      rw [heq] at hge; linarith
  have hflux_ev : ∀ᶠ n in atTop, ∑ i ∈ S' n, d n i ≤ -1 :=
    step4_flux_neg_ev hΩ hc hae_cd hae_pos hae_eq hP_cd hr_pos hm_ge1 hcl_r hP_nz
      hY_lim_i hflux_lim hCY_nn hk_lo_pos ha_lo_pos hk_hi_pos hχ_lo_pos hcK_pos hw_hi_pos
      (fun _ hz => hk_min hz) (fun _ hz => ha_min hz) hk_hi_bd
      hζ_cd hζ_cs hζ_rg hζ_one hζ_ts (fun _ hz => hK_min hz) hMPK_bd (le_trans hcK_pos.le (le_max_right _ _))
      D Hε uH d c ε hε_pos hε_t hc_t hHε_c hHε_unif hDk hDχ hDP huH hY_norm hY0_w
      hχ_lo_ev hev_ε1 hev_cK hK_nz_ev
  -- Step 5: Pick one sufficiently large `n` and fire `schur_cluster_contradiction`!
  obtain ⟨n, hε1, hcn_K, hcn_in, hhε_hi, hhε_lo, hhε_up, hεM, hδn, havg_n, hKnz, hsum_neg⟩ :=
    (hev_ε1.and (hev_cK.and (hev_cin.and (hev_hε_hi.and (hev_hε_lo.and
      (hev_hε_up.and (hev_εM.and (hev_δ.and (hev_avg_abs.and (hK_nz_ev.and hflux_ev)))))))))).exists
  have hS_ne : ∃ i0 ∈ S' n, d n i0 ≠ 0 := by
    by_contra hno; push Not at hno
    have h0 : ∑ i ∈ S' n, d n i = 0 := Finset.sum_eq_zero hno
    omega
  obtain ⟨i0, hi0, hdi0⟩ := hS_ne
  have hzero_close : ∀ i ∈ S' n, ‖(D n).zs i - z₀‖ ≤ δ_z := fun i hi => by
    by_contra hgt; push Not at hgt
    have hmem_in : (D n).zs i ∈ K_in :=
      ⟨Metric.ball_subset_closedBall (Finset.mem_filter.mp hi).2, by
        rw [Metric.mem_ball, dist_eq_norm, not_lt]; exact hgt.le⟩
    have hp0 : (D n).P ((D n).zs i) = 0 := by
      have := ((D n).hP_near i ((D n).zs i) (Metric.mem_closedBall_self (D n).hr_pos.le)).2
      simp at this; exact this
    rw [hDP n] at hp0
    have hge : c_in ≤ ‖P_ref ((D n).zs i)‖ := hc_in_bd _ hmem_in
    rw [sub_eq_zero.mp hp0] at hge; linarith only [hge, hcn_in]
  have hLP_all_n : ∀ i : Fin (D n).N, ∀ z ∈ Ω, ‖(D n).P z‖ ≤ L_P * ‖z - (D n).zs i‖ := fun i z hz => by
    have hp0 : (D n).P ((D n).zs i) = 0 := by
      have := ((D n).hP_near i ((D n).zs i) (Metric.mem_closedBall_self (D n).hr_pos.le)).2
      simp at this; exact this
    rw [hDP n] at hp0 ⊢; dsimp only
    rw [show P_ref z - c n = P_ref z - P_ref ((D n).zs i) by rw [sub_eq_zero.mp hp0]]
    exact hLP_all z (subset_closure hz) ((D n).zs i) (subset_closure ((D n).hzs_mem i))
  have hWS_n : ‖∑ i ∈ S' n, Vvec hΩ (D n) i‖ ≤ C_ζ :=
    step5_WS_le hΩ hc hcl_r hr_pos hζ_cd hζ_cs hζ_one hζ_ts (D n) (S' n) hKnz rfl
      (hε_pos n) hk_lo_pos ha_lo_pos hχ_hi_pos hw_hi_pos rfl rfl hCζ_def hcn_K
      (fun _ hz => hk_min hz) (fun _ hz => ha_min hz) (fun _ hz => hK_min hz) (hDk n) (hDχ n) (hDP n)
  have hχ_lo_n := hχ_lo_ev n hε1
  have hk_bd_n : ∀ z ∈ closure Ω, (D n).k z ≤ k_hi := fun z hz => by rw [hDk n]; exact hk_hi_bd z hz
  have hx_small_n : ∀ i ∈ S' n, |evalCLM hΩ (D n) i (Y n) + hε_bd n| ≤ η / 4 := fun i hi =>
    step5_x_small hΩ (D n) hρ_avg_pos hLP_pos hk_hi_pos hχ_lo_pos hδz_pos (by linarith only [hδz_pos, h2δz_lt_ρ]) hη_pos
      hρ_sub_Ω hk_bd_n hχ_lo_n havg_lip_le hsd_1le (Hε n) (hHε_c n) (hHε_unif n)
      hhε_lo hhε_up hεM (Y n) ((hY_norm n).trans (by rw [hCmax_def]; exact le_max_left _ _)) havg_n i (hLP_all_n i) (hzero_close i hi)
  have hG_i0_n : ∀ i ∈ S' n, 2 * hε_bd n - η ≤ Gmat hΩ (D n) i i0 := fun i hi => by
    have hdiag_lo : 2 * hε_bd n - 3 * η / 4 ≤ Gmat hΩ (D n) i0 i0 := by
      linarith only [hsingle_neg n i0 hdi0, (abs_le.mp (hx_small_n i0 hi0)).2, hδn]
    exact step5_G_i0_lo hΩ (D n) hρ_avg_pos hLP_pos hk_hi_pos hχ_lo_pos hδz_pos h2δz_lt_ρ hη_pos
      hC_G_def (by rw [hCmax_def]; exact le_max_right _ _) hk_bd_n hχ_lo_n havg_lip_le hsd_2le hhε_hi
      (hG_diag_le n i0 hdi0) hdiag_lo (hLP_all_n i) (hLP_all_n i0) (hzero_close i hi) (hzero_close i0 hi0)
  have hgap_n : (3 * η + δ n / 2) * C_ζ ^ 2 < (2 * hε_bd n - hε_bd n - 2 * η) * c_gap := by
    have hη1 : η ≤ h_val / 8 := by rw [hη_def]; exact min_le_left _ _
    have hη2 : η * (8 * (C_ζ ^ 2 + 1)) ≤ (h_val / 2) * c_gap :=
      (le_div_iff₀ (by positivity : 0 < 8 * (C_ζ ^ 2 + 1))).mp (by rw [hη_def]; exact min_le_right _ _)
    have hlhs : (3 * η + δ n / 2) * C_ζ ^ 2 ≤ 4 * η * (C_ζ ^ 2 + 1) := by
      nlinarith only [hδn, hη_pos, sq_nonneg C_ζ]
    have hrhs : (h_val / 2) * c_gap ≤ (2 * hε_bd n - hε_bd n - 2 * η) * c_gap :=
      mul_le_mul_of_nonneg_right (by linarith only [hhε_lo, hη1, hη_pos]) hc_gap_pos.le
    nlinarith only [hlhs, hrhs, hη2, mul_pos hh_pos hc_gap_pos]
  rw [hc_gap_def] at hgap_n
  exact schur_cluster_contradiction hΩ (D n) (hHε_c n) (hHε_nn n) (uH n) (huH n) (d n)
    (hε_bd n) (δ n) (hHε_le n) (hdiff n) (S' n) i0 hi0 hdi0 hsum_neg
    (2 * hε_bd n) (hG_diag_le n) η C_ζ R L_P k_hi χ_lo
    hR_pos hLP_pos hk_hi_pos hχ_lo_pos hCζ_nn hk_bd_n hχ_lo_n (hLP_all_n i0)
    hWS_n hsmall (fun i hi => (hx_small_n i hi).trans (by linarith only [hη_pos])) hG_i0_n hgap_n

/-! ### `MB2` Strict Lower Bound: `0 < a z * B U_star z` on `closure Ω` -/

theorem mb2_strict_pos {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h_val : ℝ} {U_star : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H)
    (hH : ∀ z ∈ closure Ω, H z = h_val) (hh_pos : 0 < h_val)
    (hU_ok : okS U_star)
    (hmin : ∀ W, okS W → energy Ω k a s q H U_star ≤ energy Ω k a s q H W) :
    ∀ z ∈ closure Ω, 0 < a z * B U_star z := by
  have hmb1 := mb1_pointwise_barrier hΩ hc hU_ok hmin hh_pos.le
    (fun z hz => by rw [hH z hz, abs_of_pos hh_pos])
  have hnn_cl : ∀ z ∈ closure Ω, 0 ≤ a z * B U_star z := fun z hz => by
    have := hmb1 z hz; rw [hH z hz] at this; linarith [neg_le_of_abs_le this]
  have hfr_eq : ∀ z ∈ frontier Ω, a z * B U_star z = h_val := fun z hz => by
    have := Yfield_zero_on_frontier hΩ hc hU_ok hmin z hz
    dsimp [Yfield] at this; rw [hH z (frontier_subset_closure hz)] at this; linarith
  intro z' hz'
  refine lt_of_le_of_ne (hnn_cl z' hz') (Ne.symm fun hz'0 => ?_)
  have hz'_in : z' ∈ Ω := by
    by_contra hn
    have hfr : z' ∈ frontier Ω := ⟨hz', by rwa [hΩ.1.interior_eq]⟩
    linarith [hfr_eq z' hfr, hz'0, hh_pos]
  have hP_ne : ∃ z₁ ∈ Ω, U_star.1 z₁ ≠ 0 := by
    by_contra hno; push Not at hno
    have := Yfield_eq_zero_of_P_eq_zero hΩ hc hU_ok hmin hno z' hz'
    dsimp [Yfield] at this; rw [hH z' hz'] at this; linarith
  obtain ⟨z₁, hz₁, hP₁⟩ := hP_ne
  let Z : Set ℂ := {z ∈ Ω | a z * B U_star z = 0}
  have hpos_in : (Ω \ Z).Nonempty := by
    obtain ⟨w, hw⟩ := frontier_nonempty_of_smoothDom hΩ
    have hcaB : Continuous (fun z => a z * B U_star z) := hc.2.1.continuous.mul (contDiff_B hU_ok).continuous
    obtain ⟨ρ, hρ, hρ_c⟩ := Metric.continuousAt_iff.mp hcaB.continuousAt (h_val / 2) (half_pos hh_pos)
    obtain ⟨u, hu_Ω, hu_b⟩ := Metric.mem_closure_iff.mp hw.1 ρ hρ
    have hlt : |a u * B U_star u - h_val| < h_val / 2 := by
      have := hρ_c (by rwa [dist_comm] : dist u w < ρ)
      rw [Real.dist_eq, hfr_eq w hw] at this; exact this
    exact ⟨u, hu_Ω, fun ⟨_, hu0⟩ => by linarith [neg_le_of_abs_le hlt.le, hu0, hh_pos]⟩
  have hZ_rel : IsOpen (Ω \ Z) := by
    have : Ω \ Z = Ω ∩ {z | a z * B U_star z ≠ 0} := by ext z; simp [Z]; tauto
    rw [this]; exact hΩ.1.inter (isOpen_ne_fun (hc.2.1.continuous.mul (contDiff_B hU_ok).continuous) continuous_const)
  obtain ⟨z₀, hz₀_Ω, hz₀_fr⟩ := exists_frontier_in_open_connected (Z := Z) hΩ.1 hΩ.2.1 (fun _ h => h.1)
    ⟨z', hz'_in, hz'0⟩ hpos_in hZ_rel
  obtain ⟨hP_z0, r, m, hr_pos, hm_ge1, hcl_r, hP_nz, hflux⟩ :=
    zero_set_isolated_neg_deg hΩ hc hH hU_ok hmin (fun z hz => hnn_cl z (subset_closure hz)) hz₁ hP₁ hz₀_Ω hz₀_fr
  obtain ⟨MaB0, hMaB0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn
    (hc.2.1.continuous.mul (contDiff_B hU_ok).continuous).continuousOn
  let M_aB : ℝ := max MaB0 0
  have haB_bd : ∀ z ∈ closure Ω, |a z * B U_star z| ≤ M_aB := fun z hz =>
    (by simpa [Real.norm_eq_abs] using hMaB0 z hz : |a z * B U_star z| ≤ MaB0).trans (le_max_left _ _)
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_t : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpack := fun n => mk2_mb2_bundle_ext hΩ hc hU_ok hmin (hε_pos n) (hε_pos n) (hε_pos n)
  choose a_ext Hε_e hε_bd c D uH d hCe _ hae_pos hae_eq _ _ hhε_nn hHε_bd _ hhε_h _ hc_lt hDk _ hDχ hDP _ huH
    _ hsingle hpair hact hY_bd _ hY_en hY_L2i hY_L2 using hpack
  have hae_cd : ∀ n, ContDiff ℝ smTop (a_ext n) := fun n => (hCe n).2.1
  have hhε_t : Tendsto hε_bd atTop (𝓝 h_val) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (hε_t.mul_const M_aB)) (fun n => ?_) (fun n => ?_)
    · obtain ⟨w, hw⟩ := frontier_nonempty_of_smoothDom hΩ
      have h1 := hHε_bd n w (frontier_subset_closure hw)
      dsimp only at h1
      rw [hH w (frontier_subset_closure hw), mul_assoc, hfr_eq w hw] at h1
      nlinarith [le_abs_self (h_val + ε n * h_val), h1, hε_pos n, hh_pos]
    · have := hhε_h n h_val M_aB hH haB_bd; rwa [abs_of_pos hh_pos] at this
  have hHε_unif : ∀ n, ∀ z ∈ closure Ω, |(fun z => H z + ε n * a z * B U_star z) z - h_val| ≤ ε n * M_aB := fun n z hz => by
    dsimp only; rw [hH z hz, show h_val + ε n * a z * B U_star z - h_val = ε n * (a z * B U_star z) by ring,
      abs_mul, abs_of_pos (hε_pos n)]
    exact mul_le_mul_of_nonneg_left (haB_bd z hz) (hε_pos n).le
  let Y_lim : ℂ → ℝ := fun z => a z * B U_star z
  have hY_lim_cd : ContDiff ℝ smTop Y_lim := hc.2.1.mul (contDiff_B hU_ok)
  have hY_lim_i : IntegrableOn Y_lim Ω := intOn_of_contOn_compact hΩ.2.2.1 hY_lim_cd.continuous.continuousOn
  have hY_lim_z0 : Y_lim z₀ = 0 :=
    (isClosed_eq hY_lim_cd.continuous continuous_const).closure_subset_iff.mpr
      (fun _ (h : _ ∈ Z) => h.2) hz₀_fr.1
  have hC_Y_pos : 0 ≤ Real.sqrt ((energy Ω k a s q H U_star + 1) / Real.pi) := Real.sqrt_nonneg _
  exact cluster_contradiction_core hΩ hc hh_pos (hae_cd 0) (hae_pos 0) (hae_eq 0) hU_ok.1 hr_pos hm_ge1 hcl_r hP_z0 hP_nz
    hY_lim_i hY_lim_cd.continuous.continuousOn (fun z hz => hnn_cl z (subset_closure hz)) hY_lim_z0
    (fun ζ hζ_cd _ _ hζ_one hζ_ts => by
      have heq_a : ∫ z in Ω, ((a_ext 0 z)⁻¹ * ζ z * Y_lim z -
          (dx (fun z => (k z * ‖U_star.1 z‖ ^ 2)⁻¹ * dx ζ z) z +
           dy (fun z => (k z * ‖U_star.1 z‖ ^ 2)⁻¹ * dy ζ z) z) * Y_lim z) =
          ∫ z in Ω, ((a z)⁻¹ * ζ z * Y_lim z -
          (dx (fun z => (k z * ‖U_star.1 z‖ ^ 2)⁻¹ * dx ζ z) z +
           dy (fun z => (k z * ‖U_star.1 z‖ ^ 2)⁻¹ * dy ζ z) z) * Y_lim z) :=
        setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by rw [hae_eq 0 z (subset_closure hz)]
      rw [heq_a]
      have hibp := flux_ibp_of_contDiffOn hΩ ⟨hc.1, hc.2.1, hc.2.1, hc.2.1, hc.2.1,
        fun z hz => ⟨(hc.2.2.2.2.2 z hz).1, (hc.2.2.2.2.2 z hz).2.1, (hc.2.2.2.2.2 z hz).2.1, (hc.2.2.2.2.2 z hz).2.1⟩⟩
        hU_ok.1 hr_pos hcl_r hP_nz hY_lim_cd.contDiffOn hζ_cd hζ_one hζ_ts
      rw [hibp]
      have hrew : ∫ z in Ω, ((a z)⁻¹ * Y_lim z * ζ z + (dx Y_lim z * dx ζ z + dy Y_lim z * dy ζ z) / (k z * ‖U_star.1 z‖ ^ 2)) =
          ∫ z in Ω, (B U_star z * ζ z + (dx (fun w => a w * B U_star w) z * dx ζ z + dy (fun w => a w * B U_star w) z * dy ζ z) / (k z * ‖U_star.1 z‖ ^ 2)) :=
        setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by
          rw [inv_mul_cancel_left₀ (hc.2.2.2.2.2 z (subset_closure hz)).2.1.ne']
      rw [hrew]
      exact hflux ζ hζ_cd (fun z hz => hζ_one z (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])))
        (fun z hz => image_eq_zero_of_notMem_tsupport fun ht => by
          have := Metric.mem_ball.mp (hζ_ts ht); rw [dist_eq_norm] at this; linarith))
    hC_Y_pos (le_max_right _ _) D (fun n z => H z + ε n * a z * B U_star z) uH d c ε hε_bd (fun _ => 0)
    hε_pos hε_t
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hc_lt n).le) hε_t)
    (fun n => (hc.2.2.2.2.1.continuous.add ((continuous_const.mul hc.2.1.continuous).mul (contDiff_B hU_ok).continuous)).continuousOn)
    (fun n z hz => by rw [hH z hz]; nlinarith [hh_pos, hε_pos n, hnn_cl z hz])
    (fun n z hz => (le_abs_self _).trans (hHε_bd n z hz))
    hHε_unif hhε_t (fun _ => le_rfl) tendsto_const_nhds
    hDk hDχ hDP huH
    (fun n i j => by have := hpair n i j; linarith)
    (fun n i _ => by have := (hsingle n i).1; linarith)
    (fun n i hi => (hact n i hi).1)
    hY_bd
    (fun n => by
      have hsq : ‖(∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n‖ ^ 2 ≤ (energy Ω k a s q H U_star + 1) / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]; linarith [hY_en n]
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq)
    (fun g hg_cd _ _ => by
      obtain ⟨Mg0, hMg0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hg_cd.continuous.continuousOn
      let Mg := max Mg0 0
      have hvol_lt : volume Ω < ⊤ := (measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (g := fun n =>
        Mg * (Real.sqrt (ε n * (volume Ω).toReal) + ε n * M_aB * (volume Ω).toReal)) (fun n => ?_) ?_)
      · have hχ_lo_n : ∃ χl > 0, ∀ z ∈ closure Ω, χl ≤ (D n).χ z := exists_chi_min hΩ (D n)
        obtain ⟨χl, hχl, hχlb⟩ := hχ_lo_n
        obtain ⟨hi0, _⟩ := setIntegral_abs_comp0_le hΩ (D n) hχl hχlb hΩ.1.measurableSet (Set.Subset.refl _) ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1
        have hiH : IntegrableOn (fun z => H z + ε n * a z * B U_star z) Ω :=
          intOn_of_contOn_compact hΩ.2.2.1
            (hc.2.2.2.2.1.continuous.add ((continuous_const.mul hc.2.1.continuous).mul (contDiff_B hU_ok).continuous)).continuousOn
        have hi_mul : ∀ {f : ℂ → ℝ}, IntegrableOn f Ω → IntegrableOn (fun z => g z * f z) Ω := fun {f} hf =>
          (hf.norm.const_mul Mg).mono' (hg_cd.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
            ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right ((by simpa [Real.norm_eq_abs] using hMg0 z (subset_closure hz) : |g z| ≤ Mg0).trans (le_max_left _ _)) (abs_nonneg _))
        have hsub_eq : (∫ z in Ω, g z * (comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z + (H z + ε n * a z * B U_star z))) -
            ∫ z in Ω, g z * Y_lim z =
            ∫ z in Ω, g z * ((comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)) + ε n * a z * B U_star z) := by
          have hiA : IntegrableOn (fun z => g z * (comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z + (H z + ε n * a z * B U_star z))) Ω :=
            hi_mul (hi0.add hiH)
          have hiB : IntegrableOn (fun z => g z * Y_lim z) Ω := hi_mul hY_lim_i
          rw [← MeasureTheory.integral_sub hiA hiB]
          exact setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by dsimp [Y_lim]; ring
        rw [hsub_eq]; refine (norm_integral_le_integral_norm _).trans ?_
        have hdif_l2 : IntegrableOn (fun z => (comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)) ^ 2) Ω := hY_L2i n
        have hdif_i : IntegrableOn (fun z => |comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)|) Ω :=
          (hi0.sub (hY_lim_i.sub (intOn_of_contOn_compact hΩ.2.2.1 hc.2.2.2.2.1.continuous.continuousOn))).abs
        have hcs : ∫ z in Ω, |comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)| ≤
            Real.sqrt (ε n * (volume Ω).toReal) := by
          have : ∀ t > 0, ∫ z in Ω, |comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)| ≤
              (2 * t)⁻¹ * ε n + (t / 2) * (volume Ω).toReal := fun t ht => by
            have hc_i : IntegrableOn (fun _ : ℂ => t / 2) Ω := integrableOn_const (C := t / 2) hvol_lt.ne
            have hm := setIntegral_mono_on hdif_i ((hdif_l2.const_mul (2 * t)⁻¹).add hc_i)
              hΩ.1.measurableSet fun z _ => by
                have ha := sq_nonneg (Real.sqrt t⁻¹ * |comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)| - Real.sqrt t)
                rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ht.le, sq_abs] at ha
                have hprod : Real.sqrt t⁻¹ * Real.sqrt t = 1 := by rw [← Real.sqrt_mul (by positivity), inv_mul_cancel₀ ht.ne', Real.sqrt_one]
                have hmid : 2 * (Real.sqrt t⁻¹ * |comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)|) * Real.sqrt t =
                    2 * |comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)| := by
                  calc _ = 2 * |comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)| * (Real.sqrt t⁻¹ * Real.sqrt t) := by ring
                    _ = _ := by rw [hprod, mul_one]
                have hsq_eq : (2 * t)⁻¹ * (comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)) ^ 2 =
                    (t⁻¹ * (comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)) ^ 2) / 2 := by ring
                dsimp only [Pi.add_apply]; linarith
            have hadd_eq : ∫ z in Ω, ((2 * t)⁻¹ * (comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)) ^ 2 + t / 2) =
                (∫ z in Ω, (2 * t)⁻¹ * (comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)) ^ 2) +
                ∫ _ in Ω, (t / 2 : ℝ) :=
              MeasureTheory.integral_add (hdif_l2.const_mul (2 * t)⁻¹) hc_i
            change ∫ z in Ω, |comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)| ≤
                ∫ z in Ω, ((2 * t)⁻¹ * (comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)) ^ 2 + t / 2) at hm
            rw [hadd_eq, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real] at hm
            linarith [hm, mul_le_mul_of_nonneg_left (hY_L2 n) (inv_nonneg.mpr (by linarith : 0 ≤ 2 * t))]
          by_cases hv : (volume Ω).toReal = 0
          · have ht_lim : Tendsto (fun m : ℕ => (2 * ((m : ℝ) + 1))⁻¹ * ε n + (((m : ℝ) + 1) / 2) * (volume Ω).toReal) atTop (𝓝 0) := by
              rw [hv]; simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2⁻¹ * ε n)).congr fun m => by ring
            exact (ge_of_tendsto ht_lim (Filter.Eventually.of_forall fun m => this ((m : ℝ) + 1) (by positivity))).trans (Real.sqrt_nonneg _)
          · have hv_p : 0 < (volume Ω).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv)
            let t := Real.sqrt (ε n / (volume Ω).toReal)
            have ht : 0 < t := Real.sqrt_pos.mpr (div_pos (hε_pos n) hv_p)
            refine (this t ht).trans_eq ?_
            dsimp [t]; rw [Real.sqrt_div (hε_pos n).le]
            have hs1 : 0 < Real.sqrt (ε n) := Real.sqrt_pos.mpr (hε_pos n)
            have hs2 : 0 < Real.sqrt (volume Ω).toReal := Real.sqrt_pos.mpr hv_p
            rw [Real.sqrt_mul (hε_pos n).le]; field_simp [hs1.ne', hs2.ne']
            rw [Real.sq_sqrt (hε_pos n).le, Real.sq_sqrt hv_p.le]; ring
        have hdom_i : IntegrableOn (fun z => Mg * (|comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)| + ε n * M_aB)) Ω :=
          (hdif_i.add (integrableOn_const (C := ε n * M_aB) hvol_lt.ne)).const_mul Mg
        have hle1 : ∫ z in Ω, ‖g z * ((comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)) + ε n * a z * B U_star z)‖ ≤
            ∫ z in Ω, Mg * (|comp0 ((∑ i, (d n i : ℝ) • Gvec hΩ (D n) i) - uH n).1 z - (a z * B U_star z - H z)| + ε n * M_aB) := by
          refine setIntegral_mono_on ?_ hdom_i hΩ.1.measurableSet fun z hz => ?_
          · exact (hi_mul ((hi0.sub (hY_lim_i.sub (intOn_of_contOn_compact hΩ.2.2.1 hc.2.2.2.2.1.continuous.continuousOn))).add
              (intOn_of_contOn_compact hΩ.2.2.1 ((continuous_const.mul hc.2.1.continuous).mul (contDiff_B hU_ok).continuous).continuousOn))).norm
          · rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul ((by simpa [Real.norm_eq_abs] using hMg0 z (subset_closure hz) : |g z| ≤ Mg0).trans (le_max_left _ _))
              ((abs_add_le _ _).trans (add_le_add le_rfl (by
                rw [mul_assoc, abs_mul, abs_of_pos (hε_pos n)]
                exact mul_le_mul_of_nonneg_left (haB_bd z (subset_closure hz)) (hε_pos n).le)))
              (abs_nonneg _) (le_max_right _ _)
        rw [integral_const_mul, MeasureTheory.integral_add hdif_i (integrableOn_const (C := ε n * M_aB) hvol_lt.ne),
            setIntegral_const, smul_eq_mul, Measure.real] at hle1
        nlinarith [hle1, hcs, le_max_right Mg0 0]
      · have ht1 : Tendsto (fun n => Real.sqrt (ε n * (volume Ω).toReal)) atTop (𝓝 0) := by
          simpa using (hε_t.mul_const (volume Ω).toReal).sqrt
        have ht2 : Tendsto (fun n => ε n * M_aB * (volume Ω).toReal) atTop (𝓝 0) := by
          simpa using (hε_t.mul_const M_aB).mul_const (volume Ω).toReal
        simpa using (ht1.add ht2).const_mul Mg)

end StrictPos
end GeoFreeBdy
