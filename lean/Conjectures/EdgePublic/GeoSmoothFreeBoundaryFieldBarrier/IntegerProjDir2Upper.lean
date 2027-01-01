import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Mollify
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRow
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridCohomology
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjSub
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjCollar
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2Ext
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2Pot
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2Final
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2UpperAux

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace IntProj

open WeightedX GridCohom Mollify


private lemma dir2_Y_norm_eq {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    (D : WeightData Ω) (Y : XSub hΩ D) {Y_sm : ℂ → ℝ}
    (hY_ae : Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)] comp0 Y.1)
    (hYx_ae : dx Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)] comp1 Y.1)
    (hYy_ae : dy Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)] comp2 Y.1)
    (hres_eq : volume.restrict (Ω \ Set.range D.zs) = volume.restrict Ω) :
    IntegrableOn (fun z => D.χ z * Y_sm z ^ 2) Ω volume ∧
    IntegrableOn (fun z => wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2)) Ω volume ∧
    Real.pi * ‖Y‖ ^ 2 =
      (1 / 2) * ∫ z in Ω, (D.χ z * Y_sm z ^ 2 + wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2)) := by
  have hY0_int : Integrable (fun z => comp0 Y.1 z ^ 2) (μχ D) := (memLp_comp0 Y.1).integrable_sq
  have hY1_int : Integrable (fun z => comp1 Y.1 z ^ 2) (μw D) := by
    have hm : Measurable (Prod.mk (1 : Fin 3) : ℂ → Fin 3 × ℂ) := measurable_prodMk_left
    have h1 : Integrable (fun p : Fin 3 × ℂ => ‖Y.1 p‖ ^ 2) (μtot D) :=
      (memLp_two_iff_integrable_sq (Lp.memLp Y.1).aestronglyMeasurable.norm).mp (Lp.memLp Y.1).norm
    exact ((h1.mono_measure ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl))).comp_measurable hm).congr
      (Filter.Eventually.of_forall fun z => by simp [comp1])
  have hY2_int : Integrable (fun z => comp2 Y.1 z ^ 2) (μw D) := by
    have hm : Measurable (Prod.mk (2 : Fin 3) : ℂ → Fin 3 × ℂ) := measurable_prodMk_left
    have h1 : Integrable (fun p : Fin 3 × ℂ => ‖Y.1 p‖ ^ 2) (μtot D) :=
      (memLp_two_iff_integrable_sq (Lp.memLp Y.1).aestronglyMeasurable.norm).mp (Lp.memLp Y.1).norm
    exact ((h1.mono_measure (Measure.le_add_left le_rfl)).comp_measurable hm).congr
      (Filter.Eventually.of_forall fun z => by simp [comp2])
  have hχY_int : IntegrableOn (fun z => D.χ z * Y_sm z ^ 2) Ω volume := by
    have h1 := (integrable_withDensity_iff_integrable_smul₀'
      (ENNReal.measurable_ofReal.comp (measurable_const.mul D.hχ_cd.continuous.measurable)).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hY0_int
    have h2 : Integrable (fun z => (2 * Real.pi)⁻¹ * (D.χ z * Y_sm z ^ 2)) (volume.restrict Ω) := by
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet, show Y_sm =ᵐ[volume.restrict Ω] comp0 Y.1 by rwa [← hres_eq]] with z hz hze
      simp only [Function.comp_apply, Pi.mul_apply, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (D.hχ_pos z (subset_closure hz)).le), hze]; ring
    exact (h2.const_mul (2 * Real.pi)).congr (Filter.Eventually.of_forall fun _ => by
      dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero), one_mul])
  have hwYx_int : IntegrableOn (fun z => wFun D z * dx Y_sm z ^ 2) Ω volume := by
    have h1 := (integrable_withDensity_iff_integrable_smul₀'
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_wFun D))).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hY1_int
    have h2 : Integrable (fun z => (2 * Real.pi)⁻¹ * (wFun D z * dx Y_sm z ^ 2)) (volume.restrict Ω) := by
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet, show dx Y_sm =ᵐ[volume.restrict Ω] comp1 Y.1 by rwa [← hres_eq]] with z hz hze
      have hwnn : 0 ≤ wFun D z := inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
      simp only [Function.comp_apply, Pi.mul_apply, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hwnn), hze]; ring
    exact (h2.const_mul (2 * Real.pi)).congr (Filter.Eventually.of_forall fun _ => by
      dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero), one_mul])
  have hwYy_int : IntegrableOn (fun z => wFun D z * dy Y_sm z ^ 2) Ω volume := by
    have h1 := (integrable_withDensity_iff_integrable_smul₀'
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_wFun D))).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hY2_int
    have h2 : Integrable (fun z => (2 * Real.pi)⁻¹ * (wFun D z * dy Y_sm z ^ 2)) (volume.restrict Ω) := by
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet, show dy Y_sm =ᵐ[volume.restrict Ω] comp2 Y.1 by rwa [← hres_eq]] with z hz hze
      have hwnn : 0 ≤ wFun D z := inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
      simp only [Function.comp_apply, Pi.mul_apply, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hwnn), hze]; ring
    exact (h2.const_mul (2 * Real.pi)).congr (Filter.Eventually.of_forall fun _ => by
      dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero), one_mul])
  have hi_wY : IntegrableOn (fun z => wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2)) Ω volume :=
    (hwYx_int.add hwYy_int).congr_fun (fun _ _ => by dsimp only [Pi.add_apply]; ring) hΩ.1.measurableSet
  refine ⟨hχY_int, hi_wY, ?_⟩
  have hsq : ‖Y‖ ^ 2 = (∫ z, comp0 Y.1 z ^ 2 ∂μχ D) + (∫ z, comp1 Y.1 z ^ 2 ∂μw D) +
      (∫ z, comp2 Y.1 z ^ 2 ∂μw D) := by
    rw [← real_inner_self_eq_norm_sq]
    change @inner ℝ (HSpace D) _ Y.1 Y.1 = _
    rw [inner_HSpace_eq_sum]; simp only [sq]
  have ht0 : ∫ z, comp0 Y.1 z ^ 2 ∂μχ D = (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * Y_sm z ^ 2 := by
    rw [integral_chi_mul_eq_μχ hΩ D]; apply congrArg ((2 * Real.pi)⁻¹ * ·)
    exact integral_congr_ae ((show Y_sm =ᵐ[volume.restrict Ω] comp0 Y.1 by rwa [← hres_eq]).mono fun z h => by dsimp only; rw [h])
  have ht1 : ∫ z, comp1 Y.1 z ^ 2 ∂μw D = (2 * Real.pi)⁻¹ * ∫ z in Ω, wFun D z * dx Y_sm z ^ 2 := by
    unfold μw; rw [integral_withDensity_eq_integral_toReal_smul
      (((measurable_wFun D).const_mul _).ennreal_ofReal) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet, show dx Y_sm =ᵐ[volume.restrict Ω] comp1 Y.1 by rwa [← hres_eq]] with z hz h
    have hwnn : 0 ≤ wFun D z := inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (by positivity) hwnn), h]; ring
  have ht2 : ∫ z, comp2 Y.1 z ^ 2 ∂μw D = (2 * Real.pi)⁻¹ * ∫ z in Ω, wFun D z * dy Y_sm z ^ 2 := by
    unfold μw; rw [integral_withDensity_eq_integral_toReal_smul
      (((measurable_wFun D).const_mul _).ennreal_ofReal) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet, show dy Y_sm =ᵐ[volume.restrict Ω] comp2 Y.1 by rwa [← hres_eq]] with z hz h
    have hwnn : 0 ≤ wFun D z := inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (by positivity) hwnn), h]; ring
  rw [hsq, ht0, ht1, ht2, ← mul_add, ← mul_add, ← integral_add hχY_int hwYx_int]
  have hi_01 : IntegrableOn (fun z => D.χ z * Y_sm z ^ 2 + wFun D z * dx Y_sm z ^ 2) Ω volume :=
    hχY_int.add hwYx_int
  rw [← integral_add hi_01 hwYy_int]
  have hinv : Real.pi * (2 * Real.pi)⁻¹ = 1 / 2 := by field_simp [Real.pi_ne_zero]
  rw [← mul_assoc, hinv]; apply congrArg ((1 / 2) * ·)
  exact setIntegral_congr_fun hΩ.1.measurableSet fun _ _ => by ring

private lemma dir2_grad_norm_int {Ω : Set ℂ} (hΩ : SmoothDom Ω) {k : ℂ → ℝ}
    (hk_cd : ContDiff ℝ smTop k) (hk_pos : ∀ z ∈ closure Ω, 0 < k z)
    (D : WeightData Ω) (hae_O : ∀ᵐ z ∂(volume.restrict Ω), z ∈ Ω \ Set.range D.zs)
    (hres_eq : volume.restrict (Ω \ Set.range D.zs) = volume.restrict Ω)
    {M_k : ℝ} (hk_hi : ∀ z ∈ closure Ω, k z ≤ M_k) :
    IntegrableOn (fun z => k z * (dx (fun w => ‖D.P w‖) z ^ 2 + dy (fun w => ‖D.P w‖) z ^ 2)) Ω volume := by
  let f : ℂ → ℝ := fun z => ‖D.P z‖
  let O_punc : Set ℂ := Ω \ Set.range D.zs
  have hO_open : IsOpen O_punc := hΩ.1.sdiff (Set.finite_range D.zs).isClosed
  have hP_ne_O : ∀ z ∈ O_punc, D.P z ≠ 0 := fun z ⟨hzΩ, hznz⟩ => by
    by_cases hfar : ∀ i, D.r ≤ dist z (D.zs i)
    · exact norm_pos_iff.mp (lt_of_lt_of_le D.hc_f_pos (D.hP_far z (subset_closure hzΩ) hfar))
    · push Not at hfar; obtain ⟨i, hi⟩ := hfar
      exact norm_pos_iff.mp (lt_of_lt_of_le
        (mul_pos D.hc_lo_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hznz ⟨i, h.symm⟩)))
        (D.hP_near i z (Metric.mem_closedBall.mpr hi.le)).1)
  have hgradP_c : Continuous (fun z => dx (fun w => (D.P w).re) z ^ 2 + dy (fun w => (D.P w).re) z ^ 2 +
      dx (fun w => (D.P w).im) z ^ 2 + dy (fun w => (D.P w).im) z ^ 2) :=
    ((((contDiff_dx (contDiff_re D.hP_cd)).continuous.pow 2).add
      ((contDiff_dy (contDiff_re D.hP_cd)).continuous.pow 2)).add
      ((contDiff_dx (contDiff_im D.hP_cd)).continuous.pow 2)).add
      ((contDiff_dy (contDiff_im D.hP_cd)).continuous.pow 2)
  have hgradP_int : IntegrableOn (fun z => dx (fun w => (D.P w).re) z ^ 2 + dy (fun w => (D.P w).re) z ^ 2 +
      dx (fun w => (D.P w).im) z ^ 2 + dy (fun w => (D.P w).im) z ^ 2) Ω volume :=
    (hgradP_c.continuousOn.integrableOn_compact hΩ.2.2.1).mono_set subset_closure
  have hf_grad_m : AEStronglyMeasurable (fun z => dx f z ^ 2 + dy f z ^ 2) (volume.restrict Ω) := by
    have hf_cd_at : ∀ z ∈ O_punc, ContDiffAt ℝ 1 f z := fun z hz => by
      have hns_pos : (D.P z).re ^ 2 + (D.P z).im ^ 2 ≠ 0 := by
        have : 0 < Complex.normSq (D.P z) := Complex.normSq_pos.mpr (hP_ne_O z hz)
        rw [Complex.normSq_apply] at this; linarith only [this]
      exact ((Real.contDiffAt_sqrt (n := 1) hns_pos).comp z
        ((((contDiff_re D.hP_cd).pow 2).add ((contDiff_im D.hP_cd).pow 2)).of_le
          (by change (1 : WithTop ℕ∞) ≤ WithTop.some (⊤ : WithTop ℕ); exact WithTop.coe_le_coe.mpr le_top)).contDiffAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by change ‖D.P w‖ = Real.sqrt _; rw [Complex.norm_def, Complex.normSq_apply]; simp [sq])
    have hcO : ContinuousOn (fun z => dx f z ^ 2 + dy f z ^ 2) O_punc := fun z hz => by
      have hf_cd := hf_cd_at z hz
      have hd_x : ContinuousAt (dx f) z := by
        have hev : dx f =ᶠ[nhds z] fun w => (fderiv ℝ f w) 1 :=
          Filter.eventually_of_mem (hO_open.mem_nhds hz) fun w hw =>
            dx_eq_fderiv ((hf_cd_at w hw).differentiableAt one_ne_zero)
        exact ((hf_cd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).congr hev.symm
      have hd_y : ContinuousAt (dy f) z := by
        have hev : dy f =ᶠ[nhds z] fun w => (fderiv ℝ f w) Complex.I :=
          Filter.eventually_of_mem (hO_open.mem_nhds hz) fun w hw =>
            dy_eq_fderiv ((hf_cd_at w hw).differentiableAt one_ne_zero)
        exact ((hf_cd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).congr hev.symm
      exact ((hd_x.pow 2).add (hd_y.pow 2)).continuousWithinAt
    rw [← hres_eq]; exact hcO.aestronglyMeasurable hO_open.measurableSet
  have hi_df : IntegrableOn (fun z => dx f z ^ 2 + dy f z ^ 2) Ω volume :=
    hgradP_int.mono' hf_grad_m (hae_O.mono fun z hz => by
      rw [Real.norm_of_nonneg (by positivity)]; exact grad_norm_sq_le_complex D.hP_cd (hP_ne_O z hz))
  exact (hi_df.const_mul M_k).mono' (hk_cd.continuous.aestronglyMeasurable.mul hf_grad_m)
    ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
      rw [Real.norm_of_nonneg (mul_nonneg (hk_pos z (subset_closure hz)).le (by positivity))]
      exact mul_le_mul_of_nonneg_right (hk_hi z (subset_closure hz)) (by positivity))

private lemma contDiff_cutoff_comp {N : ℕ} {zs : Fin N → ℂ} {δ : ℝ}
    {O : Set ℂ} (hOo : IsOpen O) {χ_Ω ζ_δ : ℂ → ℝ} {Ψ P_raw : ℂ → ℂ}
    (hχ : ContDiff ℝ smTop χ_Ω) (hζ : ContDiff ℝ smTop ζ_δ) (hΨ : ContDiff ℝ smTop Ψ)
    (hP : ContDiffOn ℝ smTop P_raw O)
    (hts : tsupport χ_Ω ⊆ Ψ ⁻¹' (O ∪ ⋃ i : Fin N, Metric.ball (zs i) (δ / 2)))
    (hζ_in : ∀ (i : Fin N) (w : ℂ), ‖w - zs i‖ ≤ δ / 2 → ζ_δ w = 0) :
    ContDiff ℝ smTop (fun z => (χ_Ω z : ℂ) * ((ζ_δ (Ψ z) : ℂ) * P_raw (Ψ z))) :=
  contDiff_iff_contDiffAt.mpr fun z => by
    by_cases hzt : z ∈ tsupport χ_Ω
    · rcases hts hzt with hzO | hzB
      · have hP_at : ContDiffAt ℝ smTop (fun w => P_raw (Ψ w)) z :=
          (hP.contDiffAt (hOo.mem_nhds hzO)).comp z hΨ.contDiffAt
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hχ.contDiffAt).mul
          ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (hζ.comp hΨ).contDiffAt).mul hP_at)
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzB
        have hev : (fun w => (χ_Ω w : ℂ) * ((ζ_δ (Ψ w) : ℂ) * P_raw (Ψ w))) =ᶠ[nhds z] fun _ => (0 : ℂ) :=
          Filter.eventually_of_mem ((Metric.isOpen_ball.preimage hΨ.continuous).mem_nhds hi) fun w hw => by
            have hwb : Ψ w ∈ Metric.ball (zs i) (δ / 2) := hw
            dsimp only
            rw [hζ_in i (Ψ w) (by have := Metric.mem_ball.mp hwb; rw [dist_eq_norm] at this; exact this.le)]
            simp
        exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isClosed_tsupport χ_Ω |>.isOpen_compl.mem_nhds hzt) fun w hw => by
          change (χ_Ω w : ℂ) * ((ζ_δ (Ψ w) : ℂ) * P_raw (Ψ w)) = 0
          rw [image_eq_zero_of_notMem_tsupport hw]; simp)

private lemma dir2_An_memLp {Ω : Set ℂ} (hΩ : SmoothDom Ω) {A₀₁ A₀₂ : ℂ → ℝ}
    (hA01_l2 : MemLp A₀₁ 2 (volume.restrict Ω)) (hA02_l2 : MemLp A₀₂ 2 (volume.restrict Ω))
    {K : ℕ} {p_h : Fin K → ℂ} {c_h : Fin K → ℝ}
    (hp_out : ∀ h : Fin K, p_h h ∉ closure Ω) :
    let A_new₁ : ℂ → ℝ := fun z => A₀₁ z - ∑ h : Fin K, c_h h * etaX (p_h h) z
    let A_new₂ : ℂ → ℝ := fun z => A₀₂ z - ∑ h : Fin K, c_h h * etaY (p_h h) z
    MemLp A_new₁ 2 (volume.restrict Ω) ∧
    MemLp A_new₂ 2 (volume.restrict Ω) ∧
    IntegrableOn (fun z => A_new₁ z ^ 2 + A_new₂ z ^ 2) Ω volume := by
  intro A_new₁ A_new₂
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure) hΩ.2.2.1.measure_lt_top⟩
  have hsum_l2 : ∀ {e : Fin K → ℂ → ℝ}, (∀ h, ContinuousOn (e h) (closure Ω)) →
      MemLp (fun z => ∑ h : Fin K, c_h h * e h z) 2 (volume.restrict Ω) := fun {e} he => by
    suffices ∀ S : Finset (Fin K), MemLp (fun z => ∑ h ∈ S, c_h h * e h z) 2 (volume.restrict Ω) from this Finset.univ
    intro S; induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn (he a)
      have ha_l2 : MemLp (fun z => c_h a * e a z) 2 (volume.restrict Ω) :=
        (MemLp.of_bound (((he a).mono subset_closure).aestronglyMeasurable hΩ.1.measurableSet) (max M 0)
          ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => (hM z (subset_closure hz)).trans (le_max_left _ _))).const_mul (c_h a)
      have := ha_l2.add ih
      exact this.ae_eq (Filter.Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; rw [Finset.sum_insert ha])
  have hns_p : ∀ (h : Fin K) (z : ℂ), z ∈ closure Ω → ‖z - p_h h‖ ^ 2 ≠ 0 :=
    fun h z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq => hp_out h (heq ▸ hz)))
  have hden_c : ∀ h : Fin K, Continuous (fun z : ℂ => ‖z - p_h h‖ ^ 2) :=
    fun _ => (continuous_id.sub continuous_const).norm.pow 2
  have hAn1_l2 : MemLp A_new₁ 2 (volume.restrict Ω) :=
    hA01_l2.sub (hsum_l2 (e := fun h => etaX (p_h h)) fun h =>
      (Complex.continuous_im.sub continuous_const).neg.continuousOn.div (hden_c h).continuousOn (hns_p h))
  have hAn2_l2 : MemLp A_new₂ 2 (volume.restrict Ω) :=
    hA02_l2.sub (hsum_l2 (e := fun h => etaY (p_h h)) fun h =>
      (Complex.continuous_re.sub continuous_const).continuousOn.div (hden_c h).continuousOn (hns_p h))
  exact ⟨hAn1_l2, hAn2_l2, hAn1_l2.integrable_sq.add hAn2_l2.integrable_sq⟩

private lemma fderiv_ofReal_mul_apply {ζ : ℂ → ℝ} {P : ℂ → ℂ} {z e : ℂ}
    (hζ : DifferentiableAt ℝ ζ z) (hP : DifferentiableAt ℝ P z) :
    fderiv ℝ (fun w => (ζ w : ℂ) * P w) z e =
      (fderiv ℝ ζ z e : ℂ) * P z + (ζ z : ℂ) * fderiv ℝ P z e := by
  have h1 : HasFDerivAt (fun w => (ζ w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ ζ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hζ.hasFDerivAt
  have h2 := h1.mul hP.hasFDerivAt
  change fderiv ℝ ((fun w => (ζ w : ℂ)) * P) z e = _
  rw [h2.fderiv, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  simp only [smul_eq_mul]; ring

private lemma dir2_pot_bd {s q : ℂ → ℝ} {P : ℂ → ℂ} {M_s M_q M_f C_pot : ℝ} {z : ℂ}
    (hs_hi : s z ≤ M_s) (hq_hi : |q z| ≤ M_q) (hP_bd : ‖P z‖ ≤ M_f)
    (hMs_nn : 0 ≤ M_s) (hMf_nn : 0 ≤ M_f)
    (hCpot : C_pot = M_s / 4 * (M_q + M_f ^ 2) ^ 2) :
    s z / 4 * (q z - ‖P z‖ ^ 2) ^ 2 ≤ C_pot := by
  have _ := hMf_nn
  rw [hCpot]
  have h1 : |q z - ‖P z‖ ^ 2| ≤ M_q + M_f ^ 2 :=
    (abs_sub _ _).trans (add_le_add hq_hi
      (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [hP_bd, norm_nonneg (P z), hMf_nn]))
  have h2 : (q z - ‖P z‖ ^ 2) ^ 2 ≤ (M_q + M_f ^ 2) ^ 2 := by
    have hnn := (abs_nonneg (q z - ‖P z‖ ^ 2)).trans h1
    calc _ = |q z - ‖P z‖ ^ 2| ^ 2 := (sq_abs _).symm
      _ ≤ _ := by nlinarith only [h1, abs_nonneg (q z - ‖P z‖ ^ 2), hnn]
  have hs4 : s z / 4 ≤ M_s / 4 := div_le_div_of_nonneg_right hs_hi (by norm_num)
  have hms4 : 0 ≤ M_s / 4 := div_nonneg hMs_nn (by norm_num)
  exact (mul_le_mul_of_nonneg_right hs4 (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left h2 hms4)

private lemma dir2_upper_norms {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {k a s q H _Hε B_star : ℂ → ℝ} {ε : ℝ}
    (hC : CoeffsOk Ω k a s q H) (hB_star_c : ContinuousOn B_star (closure Ω))
    (D : WeightData Ω) (Y : XSub hΩ D) {Y_sm A₀₁ A₀₂ : ℂ → ℝ}
    (hY_ae : Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)] comp0 Y.1)
    (hYx_ae : dx Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)] comp1 Y.1)
    (hYy_ae : dy Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)] comp2 Y.1)
    (hA01_l2 : MemLp A₀₁ 2 (volume.restrict Ω)) (hA02_l2 : MemLp A₀₂ 2 (volume.restrict Ω))
    {K : ℕ} {p_h : Fin K → ℂ} {c_h : Fin K → ℝ}
    (hp_out : ∀ h : Fin K, p_h h ∉ closure Ω)
    (hres_eq : volume.restrict (Ω \ Set.range D.zs) = volume.restrict Ω)
    (hae_O : ∀ᵐ z ∂(volume.restrict Ω), z ∈ Ω \ Set.range D.zs)
    {M_k : ℝ} (hk_hi : ∀ z ∈ closure Ω, k z ≤ M_k) :
    let f : ℂ → ℝ := fun z => ‖D.P z‖
    let A_new₁ : ℂ → ℝ := fun z => A₀₁ z - ∑ h : Fin K, c_h h * etaX (p_h h) z
    let A_new₂ : ℂ → ℝ := fun z => A₀₂ z - ∑ h : Fin K, c_h h * etaY (p_h h) z
    let C_const : ℝ := (1 / 2) * ∫ z in Ω,
      (k z * (dx f z ^ 2 + dy f z ^ 2) + s z / 4 * (q z - f z ^ 2) ^ 2 +
        ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2)
    IntegrableOn (fun z => k z * (dx f z ^ 2 + dy f z ^ 2)) Ω volume ∧
    IntegrableOn (fun z => D.χ z * Y_sm z ^ 2) Ω volume ∧
    IntegrableOn (fun z => wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2)) Ω volume ∧
    MemLp A_new₁ 2 (volume.restrict Ω) ∧
    MemLp A_new₂ 2 (volume.restrict Ω) ∧
    IntegrableOn (fun z => A_new₁ z ^ 2 + A_new₂ z ^ 2) Ω volume ∧
    IntegrableOn (fun z => s z / 4 * (q z - f z ^ 2) ^ 2) Ω volume ∧
    IntegrableOn (fun z => ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) Ω volume ∧
    C_const + Real.pi * ‖Y‖ ^ 2 =
      (1 / 2) * ∫ z in Ω, (k z * (dx f z ^ 2 + dy f z ^ 2) + wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2) +
        s z / 4 * (q z - f z ^ 2) ^ 2 + D.χ z * Y_sm z ^ 2 +
        ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) := by
  intro f A_new₁ A_new₂ C_const
  have ha_pos : ∀ z ∈ closure Ω, 0 < a z := fun z hz => (hC.2.2.2.2.2 z hz).2.1
  have hk_pos : ∀ z ∈ closure Ω, 0 < k z := fun z hz => (hC.2.2.2.2.2 z hz).1
  have hi_kf := dir2_grad_norm_int hΩ hC.1 hk_pos D hae_O hres_eq hk_hi
  obtain ⟨hχY_int, hi_wY, hY_norm_eq⟩ := dir2_Y_norm_eq hΩ D Y hY_ae hYx_ae hYy_ae hres_eq
  obtain ⟨hAn1_l2, hAn2_l2, hi_An⟩ := dir2_An_memLp hΩ hA01_l2 hA02_l2 (c_h := c_h) hp_out
  have hi_pot_f : IntegrableOn (fun z => s z / 4 * (q z - f z ^ 2) ^ 2) Ω volume :=
    (((hC.2.2.1.continuous.div_const 4).mul ((hC.2.2.2.1.continuous.sub (D.hP_cd.continuous.norm.pow 2)).pow 2)).continuousOn.integrableOn_compact hΩ.2.2.1).mono_set subset_closure
  have hi_const : IntegrableOn (fun z => ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) Ω volume :=
    (((continuousOn_const.mul hC.2.1.continuous.continuousOn).mul
      ((hB_star_c.sub (hC.2.2.2.2.1.continuous.continuousOn.div hC.2.1.continuous.continuousOn
        fun z hz => (ha_pos z hz).ne')).pow 2)).integrableOn_compact hΩ.2.2.1).mono_set subset_closure
  have htarget_eq : C_const + Real.pi * ‖Y‖ ^ 2 =
      (1 / 2) * ∫ z in Ω, (k z * (dx f z ^ 2 + dy f z ^ 2) + wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2) +
        s z / 4 * (q z - f z ^ 2) ^ 2 + D.χ z * Y_sm z ^ 2 +
        ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) := by
    change C_const + Real.pi * ‖Y.1‖ ^ 2 = _
    dsimp [C_const]
    rw [show ‖Y.1‖ = ‖Y‖ from rfl, hY_norm_eq, ← mul_add]
    have hi_l : IntegrableOn (fun z => k z * (dx f z ^ 2 + dy f z ^ 2) + s z / 4 * (q z - f z ^ 2) ^ 2 +
        ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) Ω volume := (hi_kf.add hi_pot_f).add hi_const
    have hi_r : IntegrableOn (fun z => D.χ z * Y_sm z ^ 2 + wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2)) Ω volume :=
      hχY_int.add hi_wY
    rw [← integral_add hi_l hi_r]
    apply congrArg ((1 / 2) * ·)
    exact setIntegral_congr_fun hΩ.1.measurableSet fun _ _ => by ring
  exact ⟨hi_kf, hχY_int, hi_wY, hAn1_l2, hAn2_l2, hi_An, hi_pot_f, hi_const, htarget_eq⟩

private lemma dir2_col_pt_bound {Ω : Set ℂ} {k s q : ℂ → ℝ} {M_k M_s M_q M_f C_Ψ C_pot : ℝ}
    {P_raw P_glob : ℂ → ℂ} {Ψη : ℂ → ℂ} {A_new₁ A_new₂ g_dom : ℂ → ℝ} {O : Set ℂ} {z : ℂ}
    (hΩ_open : IsOpen Ω) (hzΩ : z ∈ Ω) (hO_open : IsOpen O) (hO_z : Ψη z ∈ O)
    (hPraw_cd : ContDiffOn ℝ smTop P_raw O) (hΨ_cd : ContDiff ℝ smTop Ψη)
    (hPglob_cd : ContDiff ℝ smTop P_glob)
    (hPglob_ev : P_glob =ᶠ[nhds z] fun w => P_raw (Ψη w))
    (hΨ_fd : ‖fderiv ℝ Ψη z‖ ≤ C_Ψ) (hCΨ_pos : 0 < C_Ψ)
    (hPraw_grad : ‖deriv (fun t : ℝ => P_raw (Ψη z + (t : ℂ))) 0‖ ^ 2 +
      ‖deriv (fun t : ℝ => P_raw (Ψη z + Complex.I * (t : ℂ))) 0‖ ^ 2 ≤ g_dom (Ψη z))
    (hPglob_bd : ‖P_glob z‖ ≤ M_f) (hMf_nn : 0 ≤ M_f)
    (hk_hi : k z ≤ M_k) (hMk_nn : 0 ≤ M_k)
    (hs_hi : s z ≤ M_s) (hMs_nn : 0 ≤ M_s)
    (hq_hi : |q z| ≤ M_q) (hMq_nn : 0 ≤ M_q)
    (hCpot : C_pot = M_s / 4 * (M_q + M_f ^ 2) ^ 2) :
    k z * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) +
      s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 ≤
    M_k * 8 * C_Ψ ^ 2 * g_dom (Ψη z) + 2 * M_k * M_f ^ 2 * (A_new₁ z ^ 2 + A_new₂ z ^ 2) + C_pot := by
  have _ := hΩ_open; have _ := hzΩ; have _ := hCΨ_pos; have _ := hMf_nn; have _ := hMq_nn
  let derivX : (ℂ → ℂ) → ℂ → ℂ := fun g w => deriv (fun t : ℝ => g (w + (t : ℂ))) 0
  let derivY : (ℂ → ℂ) → ℂ → ℂ := fun g w => deriv (fun t : ℝ => g (w + Complex.I * (t : ℂ))) 0
  have hPd := (hPraw_cd.contDiffAt (hO_open.mem_nhds hO_z)).differentiableAt smTop_ne_zero
  have hΨd := hΨ_cd.differentiable smTop_ne_zero z
  have hlin_bd : ∀ e : ℂ, ‖e‖ = 1 →
      ‖fderiv ℝ P_glob z e‖ ^ 2 ≤ 2 * C_Ψ ^ 2 * (‖derivX P_raw (Ψη z)‖ ^ 2 + ‖derivY P_raw (Ψη z)‖ ^ 2) := fun e he => by
    rw [hPglob_ev.fderiv_eq]
    change ‖(fderiv ℝ (P_raw ∘ Ψη) z) e‖ ^ 2 ≤ _
    rw [fderiv_comp z hPd hΨd, ContinuousLinearMap.comp_apply]
    let v : ℂ := fderiv ℝ Ψη z e
    have hv_bd : ‖v‖ ≤ C_Ψ := by
      calc ‖fderiv ℝ Ψη z e‖ ≤ ‖fderiv ℝ Ψη z‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C_Ψ * 1 := by rw [he]; exact mul_le_mul_of_nonneg_right hΨ_fd zero_le_one
        _ = C_Ψ := mul_one _
    have hv_eq : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    change ‖fderiv ℝ P_raw (Ψη z) v‖ ^ 2 ≤ _
    have heq_m : fderiv ℝ P_raw (Ψη z) v =
        v.re • derivX P_raw (Ψη z) + v.im • derivY P_raw (Ψη z) := by
      conv_lhs => rw [hv_eq]
      rw [map_add, map_smul, map_smul, ← deriv_x_eq_fderiv hPd, ← deriv_y_eq_fderiv hPd]
    rw [heq_m]
    have htri : ‖v.re • derivX P_raw (Ψη z) + v.im • derivY P_raw (Ψη z)‖ ≤
        |v.re| * ‖derivX P_raw (Ψη z)‖ + |v.im| * ‖derivY P_raw (Ψη z)‖ :=
      (norm_add_le _ _).trans (by simp [Real.norm_eq_abs])
    have hsq : (|v.re| * ‖derivX P_raw (Ψη z)‖ + |v.im| * ‖derivY P_raw (Ψη z)‖) ^ 2 ≤
        2 * (v.re ^ 2 * ‖derivX P_raw (Ψη z)‖ ^ 2 + v.im ^ 2 * ‖derivY P_raw (Ψη z)‖ ^ 2) := by
      have := sq_nonneg (|v.re| * ‖derivX P_raw (Ψη z)‖ - |v.im| * ‖derivY P_raw (Ψη z)‖)
      nlinarith only [this, sq_abs v.re, sq_abs v.im]
    have hre2 : v.re ^ 2 ≤ C_Ψ ^ 2 := by
      have := (Complex.abs_re_le_norm v).trans hv_bd
      calc v.re ^ 2 = |v.re| ^ 2 := (sq_abs _).symm
        _ ≤ C_Ψ ^ 2 := by nlinarith only [this, abs_nonneg v.re, hCΨ_pos]
    have him2 : v.im ^ 2 ≤ C_Ψ ^ 2 := by
      have := (Complex.abs_im_le_norm v).trans hv_bd
      calc v.im ^ 2 = |v.im| ^ 2 := (sq_abs _).symm
        _ ≤ C_Ψ ^ 2 := by nlinarith only [this, abs_nonneg v.im, hCΨ_pos]
    nlinarith only [htri, norm_nonneg (v.re • derivX P_raw (Ψη z) + v.im • derivY P_raw (Ψη z)),
      abs_nonneg v.re, abs_nonneg v.im, norm_nonneg (derivX P_raw (Ψη z)), norm_nonneg (derivY P_raw (Ψη z)),
      hsq, hre2, him2, sq_nonneg ‖derivX P_raw (Ψη z)‖, sq_nonneg ‖derivY P_raw (Ψη z)‖]
  have hgrad_bd : ‖derivX P_glob z‖ ^ 2 + ‖derivY P_glob z‖ ^ 2 ≤ 4 * C_Ψ ^ 2 * g_dom (Ψη z) := by
    dsimp [derivX, derivY]
    rw [deriv_x_eq_fderiv (hPglob_cd.differentiable smTop_ne_zero z),
        deriv_y_eq_fderiv (hPglob_cd.differentiable smTop_ne_zero z)]
    have h1 := hlin_bd 1 norm_one
    have h2 := hlin_bd Complex.I Complex.norm_I
    nlinarith only [h1, h2, hPraw_grad, sq_nonneg C_Ψ]
  have hcov_bd : ‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2 ≤
      2 * (‖derivX P_glob z‖ ^ 2 + ‖derivY P_glob z‖ ^ 2) + 2 * M_f ^ 2 * (A_new₁ z ^ 2 + A_new₂ z ^ 2) := by
    have h1 : ∀ (u : ℂ) (aa : ℝ), ‖u - Complex.I * (aa : ℂ) * P_glob z‖ ^ 2 ≤
        2 * ‖u‖ ^ 2 + 2 * M_f ^ 2 * aa ^ 2 := fun u aa => by
      have ht : ‖u - Complex.I * (aa : ℂ) * P_glob z‖ ≤ ‖u‖ + M_f * |aa| := by
        calc _ ≤ ‖u‖ + ‖Complex.I * (aa : ℂ) * P_glob z‖ := norm_sub_le _ _
          _ = ‖u‖ + |aa| * ‖P_glob z‖ := by simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ _ := by nlinarith only [hPglob_bd, abs_nonneg aa]
      have hsq : (‖u‖ + M_f * |aa|) ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * (M_f * |aa|) ^ 2 := by
        nlinarith only [sq_nonneg (‖u‖ - M_f * |aa|)]
      have hda : (M_f * |aa|) ^ 2 = M_f ^ 2 * aa ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith only [ht, norm_nonneg (u - Complex.I * (aa : ℂ) * P_glob z), norm_nonneg u, hMf_nn, abs_nonneg aa, hsq, hda]
    dsimp [covX, covY]
    linarith only [h1 (derivX P_glob z) (A_new₁ z), h1 (derivY P_glob z) (A_new₂ z)]
  have hpot_bd : s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 ≤ C_pot := by
    rw [hCpot]
    have h1 : |q z - ‖P_glob z‖ ^ 2| ≤ M_q + M_f ^ 2 :=
      (abs_sub _ _).trans (add_le_add hq_hi
        (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [hPglob_bd, norm_nonneg (P_glob z), hMf_nn]))
    have h2 : (q z - ‖P_glob z‖ ^ 2) ^ 2 ≤ (M_q + M_f ^ 2) ^ 2 := by
      calc _ = |q z - ‖P_glob z‖ ^ 2| ^ 2 := (sq_abs _).symm
        _ ≤ _ := by nlinarith only [h1, abs_nonneg (q z - ‖P_glob z‖ ^ 2), hMq_nn, hMf_nn]
    calc s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2
        ≤ (M_s / 4) * (q z - ‖P_glob z‖ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs_hi (by norm_num)) (sq_nonneg _)
      _ ≤ M_s / 4 * (M_q + M_f ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hk_cov : k z * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) ≤
      M_k * (8 * C_Ψ ^ 2 * g_dom (Ψη z) + 2 * M_f ^ 2 * (A_new₁ z ^ 2 + A_new₂ z ^ 2)) := by
    calc _ ≤ M_k * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hk_hi (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hcov_bd, hgrad_bd]) hMk_nn
  linarith only [hk_cov, hpot_bd]

private lemma dir2_col_int_bound {Ω S_dom S_eq T_im T_all : Set ℂ} {Ψη : ℂ → ℂ}
    {lhs_fn rem_fn g_dom g_col : ℂ → ℝ} {M_k C_Ψ C_col : ℝ}
    (hΩ_m : MeasurableSet Ω) (hS_open : IsOpen S_dom) (hSeq_m : MeasurableSet S_eq)
    (hT_m : MeasurableSet T_all) (hdisj_S : Disjoint S_dom S_eq)
    (hS_sub : S_dom ⊆ T_all) (hSeq_sub : S_eq ⊆ T_all) (hTim_sub : T_im ⊆ T_all)
    (hT_sub : T_all ⊆ Ω)
    (hMk_nn : 0 ≤ M_k) (hCcol_pos : 0 < C_col)
    (hi_lhs : IntegrableOn lhs_fn Ω volume) (hrem_int : IntegrableOn rem_fn Ω volume)
    (hg_col_int : IntegrableOn g_col Ω volume)
    (hlhs_nn : ∀ z ∈ S_dom ∪ S_eq, 0 ≤ lhs_fn z)
    (hrem_nn : ∀ z : ℂ, 0 ≤ rem_fn z)
    (hgd_nn : ∀ z ∈ Ω, 0 ≤ g_dom z)
    (hg_col_nn : ∀ z ∈ Ω, 0 ≤ g_col z)
    (hg_col_eq : ∀ z, g_col z = rem_fn z + M_k * 8 * C_Ψ ^ 2 * (C_col + 1) * g_dom z)
    (hΨ_in : ∀ z ∈ S_dom, Ψη z ∈ Ω)
    (hcol_dom : ∀ z ∈ S_dom, lhs_fn z ≤ rem_fn z + M_k * 8 * C_Ψ ^ 2 * g_dom (Ψη z))
    (hcol_eq : ∀ z ∈ S_eq, lhs_fn z ≤ rem_fn z + M_k * 8 * C_Ψ ^ 2 * g_dom z)
    (hΨ_lint : ∀ g : ℂ → ENNReal, ∫⁻ z in S_dom, g (Ψη z) ≤ ENNReal.ofReal C_col * ∫⁻ z in T_im, g z) :
    (∫ z in S_dom ∪ S_eq, lhs_fn z) ≤ ∫ z in T_all, g_col z := by
  have _ := hΩ_m
  have hScol_m : MeasurableSet (S_dom ∪ S_eq) := hS_open.measurableSet.union hSeq_m
  have hrem_aem : ∀ {S : Set ℂ}, S ⊆ Ω → AEMeasurable (fun z => ENNReal.ofReal (rem_fn z)) (volume.restrict S) :=
    fun hS => ENNReal.measurable_ofReal.comp_aemeasurable
      ((hrem_int.mono_set hS).aestronglyMeasurable.aemeasurable)
  have hS1 : ∫⁻ z in S_dom, ENNReal.ofReal (lhs_fn z) ≤
      (∫⁻ z in S_dom, ENNReal.ofReal (rem_fn z)) +
      ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2) * ENNReal.ofReal C_col *
        ∫⁻ z in T_all, ENNReal.ofReal (g_dom z) := by
    have h1 : ∫⁻ z in S_dom, ENNReal.ofReal (lhs_fn z) ≤
        ∫⁻ z in S_dom, (ENNReal.ofReal (rem_fn z) +
          ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2) * ENNReal.ofReal (g_dom (Ψη z))) :=
      setLIntegral_mono' hS_open.measurableSet fun z hz => by
        have hgd0 : 0 ≤ g_dom (Ψη z) := hgd_nn _ (hΨ_in z hz)
        calc ENNReal.ofReal (lhs_fn z)
            ≤ ENNReal.ofReal (rem_fn z + M_k * 8 * C_Ψ ^ 2 * g_dom (Ψη z)) :=
              ENNReal.ofReal_le_ofReal (hcol_dom z hz)
          _ = ENNReal.ofReal (rem_fn z) +
              ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2) * ENNReal.ofReal (g_dom (Ψη z)) := by
              rw [ENNReal.ofReal_add (hrem_nn z) (by positivity), ENNReal.ofReal_mul (by positivity)]
    rw [lintegral_add_left' (hrem_aem (hS_sub.trans hT_sub)), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    have h2 := hΨ_lint (fun w => ENNReal.ofReal (g_dom w))
    have h3 : ∫⁻ z in T_im, ENNReal.ofReal (g_dom z) ≤ ∫⁻ z in T_all, ENNReal.ofReal (g_dom z) :=
      lintegral_mono_set hTim_sub
    have h4 : ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2) * ∫⁻ z in S_dom, ENNReal.ofReal (g_dom (Ψη z)) ≤
        ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2) * ENNReal.ofReal C_col * ∫⁻ z in T_all, ENNReal.ofReal (g_dom z) := by
      rw [mul_assoc (ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2))]
      exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 zero_le)) zero_le
    exact h1.trans (add_le_add le_rfl h4)
  have hS2 : ∫⁻ z in S_eq, ENNReal.ofReal (lhs_fn z) ≤
      (∫⁻ z in S_eq, ENNReal.ofReal (rem_fn z)) +
      ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2) * ∫⁻ z in T_all, ENNReal.ofReal (g_dom z) := by
    have h1 : ∫⁻ z in S_eq, ENNReal.ofReal (lhs_fn z) ≤
        ∫⁻ z in S_eq, (ENNReal.ofReal (rem_fn z) +
          ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2) * ENNReal.ofReal (g_dom z)) :=
      setLIntegral_mono' hSeq_m fun z hz => by
        have hgd0 : 0 ≤ g_dom z := hgd_nn z (hT_sub (hSeq_sub hz))
        calc ENNReal.ofReal (lhs_fn z)
            ≤ ENNReal.ofReal (rem_fn z + M_k * 8 * C_Ψ ^ 2 * g_dom z) :=
              ENNReal.ofReal_le_ofReal (hcol_eq z hz)
          _ = ENNReal.ofReal (rem_fn z) +
              ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2) * ENNReal.ofReal (g_dom z) := by
              rw [ENNReal.ofReal_add (hrem_nn z) (by positivity), ENNReal.ofReal_mul (by positivity)]
    rw [lintegral_add_left' (hrem_aem (hSeq_sub.trans hT_sub)), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (lintegral_mono_set hSeq_sub) zero_le))
  have htot_l : ∫⁻ z in S_dom ∪ S_eq, ENNReal.ofReal (lhs_fn z) ≤
      ∫⁻ z in T_all, ENNReal.ofReal (g_col z) := by
    have hrem_sum : (∫⁻ z in S_dom, ENNReal.ofReal (rem_fn z)) +
        (∫⁻ z in S_eq, ENNReal.ofReal (rem_fn z)) ≤
        ∫⁻ z in T_all, ENNReal.ofReal (rem_fn z) := by
      rw [← lintegral_union hSeq_m hdisj_S]
      exact lintegral_mono_set (Set.union_subset hS_sub hSeq_sub)
    have hcoef : ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2) * ENNReal.ofReal C_col +
        ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2) =
        ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2 * (C_col + 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    calc ∫⁻ z in S_dom ∪ S_eq, ENNReal.ofReal (lhs_fn z)
        ≤ (∫⁻ z in S_dom, ENNReal.ofReal (lhs_fn z)) + (∫⁻ z in S_eq, ENNReal.ofReal (lhs_fn z)) :=
          lintegral_union_le _ _ _
      _ ≤ ((∫⁻ z in S_dom, ENNReal.ofReal (rem_fn z)) +
            ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2) * ENNReal.ofReal C_col * ∫⁻ z in T_all, ENNReal.ofReal (g_dom z)) +
          ((∫⁻ z in S_eq, ENNReal.ofReal (rem_fn z)) +
            ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2) * ∫⁻ z in T_all, ENNReal.ofReal (g_dom z)) := add_le_add hS1 hS2
      _ = (∫⁻ z in S_dom, ENNReal.ofReal (rem_fn z)) + (∫⁻ z in S_eq, ENNReal.ofReal (rem_fn z)) +
          (ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2) * ENNReal.ofReal C_col +
            ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2)) * ∫⁻ z in T_all, ENNReal.ofReal (g_dom z) := by
          rw [add_add_add_comm, ← add_mul]
      _ ≤ (∫⁻ z in T_all, ENNReal.ofReal (rem_fn z)) +
          ENNReal.ofReal (M_k * 8 * C_Ψ ^ 2 * (C_col + 1)) * ∫⁻ z in T_all, ENNReal.ofReal (g_dom z) := by
          rw [hcoef]; exact add_le_add hrem_sum le_rfl
      _ = ∫⁻ z in T_all, ENNReal.ofReal (g_col z) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_add_left' (hrem_aem hT_sub)]
          refine setLIntegral_congr_fun hT_m fun z hz => ?_
          have hgd0 : 0 ≤ g_dom z := hgd_nn z (hT_sub hz)
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (hrem_nn z) (by positivity)]
          congr 1; exact (hg_col_eq z).symm
  have hL_eq : ENNReal.ofReal (∫ z in S_dom ∪ S_eq, lhs_fn z) =
      ∫⁻ z in S_dom ∪ S_eq, ENNReal.ofReal (lhs_fn z) :=
    ofReal_integral_eq_lintegral_ofReal
      (hi_lhs.mono_set (Set.union_subset (hS_sub.trans hT_sub) (hSeq_sub.trans hT_sub)))
      ((ae_restrict_mem hScol_m).mono hlhs_nn)
  have hR_eq : ENNReal.ofReal (∫ z in T_all, g_col z) =
      ∫⁻ z in T_all, ENNReal.ofReal (g_col z) :=
    ofReal_integral_eq_lintegral_ofReal (hg_col_int.mono_set hT_sub)
      ((ae_restrict_mem hT_m).mono fun z hz => hg_col_nn z (hT_sub hz))
  rw [← hL_eq, ← hR_eq] at htot_l
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hT_m fun z hz => hg_col_nn z (hT_sub hz))).mp htot_l

private lemma dir2_B_real_memLp {Ω O_punc : Set ℂ} {χ Hε Y_sm : ℂ → ℝ} {M_Y σ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_cpct : IsCompact (closure Ω)) (hO_open : IsOpen O_punc)
    (hO_sub : O_punc ⊆ Ω) (hres_eq : volume.restrict O_punc = volume.restrict Ω)
    (hae_O : ∀ᵐ z ∂(volume.restrict Ω), z ∈ O_punc)
    (hχ_cd : ContDiff ℝ smTop χ) (hHε_cd : ContDiff ℝ smTop Hε)
    (hY_sm_cd : ContDiffOn ℝ smTop Y_sm O_punc) (hY_sm_bd : ∀ z ∈ O_punc, |Y_sm z| ≤ M_Y)
    (hσ_pos : 0 < σ) :
    let B_real : ℂ → ℝ := fun z => if z ∈ O_punc then χ z * (Y_sm z + Hε z) else 0
    MemLp B_real 2 (volume.restrict Ω) ∧ MemLp (moll σ B_real) 2 (volume.restrict Ω) := by
  intro B_real
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure) hΩ_cpct.measure_lt_top⟩
  obtain ⟨Mχ, hMχ⟩ := hΩ_cpct.exists_bound_of_continuousOn hχ_cd.continuous.continuousOn
  obtain ⟨MH, hMH⟩ := hΩ_cpct.exists_bound_of_continuousOn hHε_cd.continuous.continuousOn
  let M_B : ℝ := max Mχ 0 * (max M_Y 0 + max MH 0)
  have hMB_nn : 0 ≤ M_B := by positivity
  have hB_bd_all : ∀ z : ℂ, |B_real z| ≤ M_B := fun z => by
    dsimp [B_real]; split_ifs with hz
    · rw [abs_mul]
      exact mul_le_mul ((show |χ z| ≤ Mχ by simpa [Real.norm_eq_abs] using hMχ z (subset_closure (hO_sub hz))).trans (le_max_left _ _))
        ((abs_add_le _ _).trans (add_le_add ((hY_sm_bd z hz).trans (le_max_left _ _))
          ((show |Hε z| ≤ MH by simpa [Real.norm_eq_abs] using hMH z (subset_closure (hO_sub hz))).trans (le_max_left _ _))))
        (abs_nonneg _) (le_max_right _ _)
    · simpa using hMB_nn
  have hB_l2 : MemLp B_real 2 (volume.restrict Ω) := by
    have hm : AEStronglyMeasurable B_real (volume.restrict Ω) := by
      rw [← hres_eq]
      exact ((hχ_cd.continuous.continuousOn.mul (hY_sm_cd.continuousOn.add hHε_cd.continuous.continuousOn)).congr
        fun z hz => by dsimp [B_real]; exact ite_eq_left hz).aestronglyMeasurable hO_open.measurableSet
    exact MemLp.of_bound hm M_B (hae_O.mono fun z _ => by rw [Real.norm_eq_abs]; exact hB_bd_all z)
  have hBm_l2 : MemLp (moll σ B_real) 2 (volume.restrict Ω) := by
    have hB_int_all : Integrable B_real volume := by
      have hm : AEStronglyMeasurable B_real volume := by
        have hY_ext : Measurable (O_punc.indicator Y_sm) := measurable_of_isOpen fun U hU => by
          have heq : O_punc.indicator Y_sm ⁻¹' U =
              (O_punc ∩ (Y_sm ⁻¹' U)) ∪ (if (0 : ℝ) ∈ U then O_puncᶜ else ∅) := by
            ext z; by_cases hz : z ∈ O_punc <;> simp [hz]
          rw [heq]
          have h1 : IsOpen (O_punc ∩ (Y_sm ⁻¹' U)) :=
            isOpen_iff_mem_nhds.mpr fun z hz =>
              Filter.inter_mem (hO_open.mem_nhds hz.1)
                ((hY_sm_cd.continuousOn.continuousAt (hO_open.mem_nhds hz.1)).preimage_mem_nhds (hU.mem_nhds hz.2))
          refine h1.measurableSet.union ?_
          split_ifs
          · exact hO_open.isClosed_compl.measurableSet
          · exact MeasurableSet.empty
        have h_ind_m : Measurable (O_punc.indicator fun z => χ z * (O_punc.indicator Y_sm z + Hε z)) :=
          (hχ_cd.continuous.measurable.mul (hY_ext.add hHε_cd.continuous.measurable)).indicator hO_open.measurableSet
        exact h_ind_m.aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun z => by dsimp [B_real]; by_cases hz : z ∈ O_punc <;> simp [hz])
      refine (integrableOn_const (C := M_B) hΩ_cpct.measure_lt_top.ne).integrable_indicator hΩ_cpct.isClosed.measurableSet |>.mono' hm ?_
      exact Filter.Eventually.of_forall fun z => by
        by_cases hz : z ∈ closure Ω
        · rw [Set.indicator_of_mem hz, Real.norm_eq_abs]; exact hB_bd_all z
        · have hno : z ∉ O_punc := fun h => hz (subset_closure (hO_sub h))
          rw [Set.indicator_of_notMem hz]; simp [B_real, hno]
    have hc : Continuous (moll σ B_real) :=
      (moll_contDiff_top_real hσ_pos hΩ_cpct hB_int_all (fun z hz => by
        have hno : z ∉ O_punc := fun h => hz (subset_closure (hO_sub h))
        simp [B_real, hno])).continuous
    obtain ⟨M, hM⟩ := hΩ_cpct.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable (max M 0)
      ((ae_restrict_mem hΩ_open.measurableSet).mono fun z hz => (hM z (subset_closure hz)).trans (le_max_left _ _))
  exact ⟨hB_l2, hBm_l2⟩

private lemma dir2_cut_pt_bound {Ω O : Set ℂ} {k s q f Y_sm wF : ℂ → ℝ}
    {P_raw P_glob : ℂ → ℂ} {A₁ A₂ ζ_δ : ℂ → ℝ} {zs : ℂ}
    {δ c_hi M_β M_k M_s M_q M_f C_pot : ℝ} {z : ℂ}
    (hzΩ : z ∈ Ω) (hz_in_O : z ∈ O) (hO_open : IsOpen O)
    (hPraw_cd : ContDiffOn ℝ smTop P_raw O) (hζδ_cd : ContDiff ℝ smTop ζ_δ)
    (hPglob_cd : ContDiff ℝ smTop P_glob)
    (hPglob_ev : P_glob =ᶠ[nhds z] fun w => (ζ_δ w : ℂ) * P_raw w)
    (hPraw_norm : ‖P_raw z‖ = f z)
    (hPraw_en : k z * (‖covX (P_raw, A₁, A₂) z‖ ^ 2 + ‖covY (P_raw, A₁, A₂) z‖ ^ 2) =
      k z * (dx f z ^ 2 + dy f z ^ 2) + wF z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2))
    (hζ_rg : 0 ≤ ζ_δ z ∧ ζ_δ z ≤ 1)
    (hζ_grad : dx ζ_δ z ^ 2 + dy ζ_δ z ^ 2 ≤ 4 * M_β ^ 2 / δ ^ 2)
    (hδ_pos : 0 < δ) (hc_hi_nn : 0 ≤ c_hi) (hf_near : f z ≤ c_hi * δ)
    (hk_pos : 0 < k z) (hk_hi : k z ≤ M_k)
    (hs_hi : s z ≤ M_s) (hq_hi : |q z| ≤ M_q) (hPglob_bd : ‖P_glob z‖ ≤ M_f)
    (hMs_nn : 0 ≤ M_s) (hMf_nn : 0 ≤ M_f)
    (hCpot : C_pot = M_s / 4 * (M_q + M_f ^ 2) ^ 2) :
    k z * (‖covX (P_glob, A₁, A₂) z‖ ^ 2 + ‖covY (P_glob, A₁, A₂) z‖ ^ 2) +
      s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 ≤
    2 * (k z * (dx f z ^ 2 + dy f z ^ 2) + wF z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2)) +
      (2 * M_k * (4 * M_β ^ 2 * c_hi ^ 2) + C_pot) := by
  have _ := hzΩ; have _ := hc_hi_nn
  have hP_d := (hPraw_cd.contDiffAt (hO_open.mem_nhds hz_in_O)).differentiableAt smTop_ne_zero
  have hζ_d := hζδ_cd.differentiable smTop_ne_zero z
  have hcx_eq : covX (P_glob, A₁, A₂) z = (dx ζ_δ z : ℂ) * P_raw z + (ζ_δ z : ℂ) * covX (P_raw, A₁, A₂) z := by
    dsimp [covX]
    rw [deriv_x_eq_fderiv (hPglob_cd.differentiable smTop_ne_zero z),
        hPglob_ev.fderiv_eq, fderiv_ofReal_mul_apply hζ_d hP_d,
        ← dx_eq_fderiv hζ_d, ← deriv_x_eq_fderiv hP_d, hPglob_ev.self_of_nhds]; dsimp only; ring
  have hcy_eq : covY (P_glob, A₁, A₂) z = (dy ζ_δ z : ℂ) * P_raw z + (ζ_δ z : ℂ) * covY (P_raw, A₁, A₂) z := by
    dsimp [covY]
    rw [deriv_y_eq_fderiv (hPglob_cd.differentiable smTop_ne_zero z),
        hPglob_ev.fderiv_eq, fderiv_ofReal_mul_apply hζ_d hP_d,
        ← dy_eq_fderiv hζ_d, ← deriv_y_eq_fderiv hP_d, hPglob_ev.self_of_nhds]; dsimp only; ring
  have _ := zs
  have h2sq : ∀ (u v : ℂ), ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v => by
    have ht := norm_add_le u v
    nlinarith only [ht, norm_nonneg (u + v), norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]
  have hP_near_hi : ‖P_raw z‖ ≤ c_hi * δ := by rw [hPraw_norm]; exact hf_near
  have hζ_term : (dx ζ_δ z ^ 2 + dy ζ_δ z ^ 2) * ‖P_raw z‖ ^ 2 ≤ 4 * M_β ^ 2 * c_hi ^ 2 := by
    have hp2 : ‖P_raw z‖ ^ 2 ≤ c_hi ^ 2 * δ ^ 2 := by
      nlinarith only [hP_near_hi, norm_nonneg (P_raw z), hc_hi_nn, hδ_pos]
    calc _ ≤ (4 * M_β ^ 2 / δ ^ 2) * (c_hi ^ 2 * δ ^ 2) := mul_le_mul hζ_grad hp2 (sq_nonneg _) (by positivity)
      _ = 4 * M_β ^ 2 * c_hi ^ 2 := by field_simp [hδ_pos.ne']
  have hcov_bd : ‖covX (P_glob, A₁, A₂) z‖ ^ 2 + ‖covY (P_glob, A₁, A₂) z‖ ^ 2 ≤
      2 * (4 * M_β ^ 2 * c_hi ^ 2) + 2 * (‖covX (P_raw, A₁, A₂) z‖ ^ 2 + ‖covY (P_raw, A₁, A₂) z‖ ^ 2) := by
    have hx := h2sq ((dx ζ_δ z : ℂ) * P_raw z) ((ζ_δ z : ℂ) * covX (P_raw, A₁, A₂) z)
    have hy := h2sq ((dy ζ_δ z : ℂ) * P_raw z) ((ζ_δ z : ℂ) * covY (P_raw, A₁, A₂) z)
    rw [← hcx_eq] at hx; rw [← hcy_eq] at hy
    have hζ2 : ζ_δ z ^ 2 ≤ 1 := by nlinarith only [hζ_rg.1, hζ_rg.2]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hx hy
    nlinarith only [hx, hy, hζ_term, hζ2, sq_nonneg ‖covX (P_raw, A₁, A₂) z‖, sq_nonneg ‖covY (P_raw, A₁, A₂) z‖]
  have hpot_bd : s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 ≤ C_pot :=
    dir2_pot_bd hs_hi hq_hi hPglob_bd hMs_nn hMf_nn hCpot
  have hk_mul : k z * (‖covX (P_glob, A₁, A₂) z‖ ^ 2 + ‖covY (P_glob, A₁, A₂) z‖ ^ 2) ≤
      k z * (2 * (4 * M_β ^ 2 * c_hi ^ 2)) + 2 * (k z * (dx f z ^ 2 + dy f z ^ 2) + wF z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hcov_bd hk_pos.le
    linarith only [this, hPraw_en]
  have hk_c : k z * (2 * (4 * M_β ^ 2 * c_hi ^ 2)) ≤ 2 * M_k * (4 * M_β ^ 2 * c_hi ^ 2) := by
    have := mul_le_mul_of_nonneg_right hk_hi (by positivity : 0 ≤ 2 * (4 * M_β ^ 2 * c_hi ^ 2))
    linarith only [this]
  linarith only [hk_mul, hk_c, hpot_bd]

private lemma dir2_punct_cutoff {Ω : Set ℂ} (D : WeightData Ω) {β : ℂ → ℝ} {β1 : ℝ → ℝ}
    {M_β δ : ℝ} (hβ1_cd : ContDiff ℝ smTop β1) (hMβ_nn : 0 ≤ M_β)
    (hβ1_rg : ∀ t, 0 ≤ β1 t ∧ β1 t ≤ 1)
    (hβ1_one : ∀ t, 0 ≤ t → t ≤ 1 / 4 → β1 t = 1)
    (hβ1_zero : ∀ t, 1 ≤ t → β1 t = 0)
    (hβ1_d : ∀ t, |deriv β1 t| ≤ M_β)
    (hδ_pos : 0 < δ)
    (hδ_disj : ∀ i j : Fin D.N, i ≠ j → ∀ z ∈ Metric.ball (D.zs i) δ, δ < dist z (D.zs j)) :
    let ζ_δ : ℂ → ℝ := fun z =>
      1 - ∑ i : Fin D.N, β1 (((z.re - (D.zs i).re) ^ 2 + (z.im - (D.zs i).im) ^ 2) / δ ^ 2)
    ContDiff ℝ smTop ζ_δ ∧
    (∀ z : ℂ, (∀ i : Fin D.N, δ ≤ ‖z - D.zs i‖) → ζ_δ z = 1) ∧
    (∀ (i : Fin D.N) (z : ℂ), ‖z - D.zs i‖ ≤ δ / 2 → ζ_δ z = 0) ∧
    (∀ z : ℂ, 0 ≤ ζ_δ z ∧ ζ_δ z ≤ 1) ∧
    (∀ (i : Fin D.N) (z : ℂ), z ∈ Metric.ball (D.zs i) δ →
      dx ζ_δ z ^ 2 + dy ζ_δ z ^ 2 ≤ 4 * M_β ^ 2 / δ ^ 2) := by
  have _ := β
  intro ζ_δ
  have hζδ_cd : ContDiff ℝ smTop ζ_δ :=
    contDiff_const.sub (ContDiff.sum fun i _ => hβ1_cd.comp
      ((((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
        ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)).div_const (δ ^ 2)))
  have hζδ_out : ∀ z : ℂ, (∀ i : Fin D.N, δ ≤ ‖z - D.zs i‖) → ζ_δ z = 1 := fun z hz => by
    dsimp [ζ_δ]; suffices ∑ i : Fin D.N, β1 (((z.re - (D.zs i).re) ^ 2 + (z.im - (D.zs i).im) ^ 2) / δ ^ 2) = 0 by rw [this, sub_zero]
    refine Finset.sum_eq_zero fun i _ => hβ1_zero _ ?_
    have hns : (z.re - (D.zs i).re) ^ 2 + (z.im - (D.zs i).im) ^ 2 = ‖z - D.zs i‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [hns, le_div_iff₀ (sq_pos_of_pos hδ_pos), one_mul]
    nlinarith only [hz i, hδ_pos]
  have hζδ_in : ∀ (i : Fin D.N) (z : ℂ), ‖z - D.zs i‖ ≤ δ / 2 → ζ_δ z = 0 := fun i z hz => by
    dsimp [ζ_δ]
    have hsum : ∑ j : Fin D.N, β1 (((z.re - (D.zs j).re) ^ 2 + (z.im - (D.zs j).im) ^ 2) / δ ^ 2) = 1 := by
      rw [Finset.sum_eq_single i]
      · refine hβ1_one _ (div_nonneg (by positivity) (sq_nonneg δ)) ?_
        have hns : (z.re - (D.zs i).re) ^ 2 + (z.im - (D.zs i).im) ^ 2 = ‖z - D.zs i‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        rw [hns, div_le_iff₀ (sq_pos_of_pos hδ_pos)]; nlinarith only [hz, norm_nonneg (z - D.zs i), hδ_pos]
      · intro j _ hji; refine hβ1_zero _ ?_
        have hgt := hδ_disj i j hji.symm z (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith only [hz, hδ_pos]))
        rw [dist_eq_norm] at hgt
        have hns : (z.re - (D.zs j).re) ^ 2 + (z.im - (D.zs j).im) ^ 2 = ‖z - D.zs j‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        rw [hns, le_div_iff₀ (sq_pos_of_pos hδ_pos), one_mul]; nlinarith only [hgt, hδ_pos]
      · intro h; exact absurd (Finset.mem_univ i) h
    linarith only [hsum]
  have hζδ_rg : ∀ z : ℂ, 0 ≤ ζ_δ z ∧ ζ_δ z ≤ 1 := fun z => by
    by_cases hin : ∃ i : Fin D.N, ‖z - D.zs i‖ < δ
    · obtain ⟨i, hi⟩ := hin
      have hsum : ∑ j : Fin D.N, β1 (((z.re - (D.zs j).re) ^ 2 + (z.im - (D.zs j).im) ^ 2) / δ ^ 2) =
          β1 (((z.re - (D.zs i).re) ^ 2 + (z.im - (D.zs i).im) ^ 2) / δ ^ 2) := by
        refine Finset.sum_eq_single i (fun j _ hji => hβ1_zero _ ?_) (fun h => absurd (Finset.mem_univ i) h)
        have hgt := hδ_disj i j hji.symm z (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
        rw [dist_eq_norm] at hgt
        have hns : (z.re - (D.zs j).re) ^ 2 + (z.im - (D.zs j).im) ^ 2 = ‖z - D.zs j‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        rw [hns, le_div_iff₀ (sq_pos_of_pos hδ_pos), one_mul]; nlinarith only [hgt, hδ_pos]
      dsimp [ζ_δ]; rw [hsum]
      have hbr := hβ1_rg (((z.re - (D.zs i).re) ^ 2 + (z.im - (D.zs i).im) ^ 2) / δ ^ 2)
      exact ⟨by linarith only [hbr.2], by linarith only [hbr.1]⟩
    · push Not at hin; rw [hζδ_out z hin]; exact ⟨zero_le_one, le_rfl⟩
  have hζδ_grad : ∀ (i : Fin D.N) (z : ℂ), z ∈ Metric.ball (D.zs i) δ →
      dx ζ_δ z ^ 2 + dy ζ_δ z ^ 2 ≤ 4 * M_β ^ 2 / δ ^ 2 := fun i z hz => by
    have hev : ζ_δ =ᶠ[nhds z] fun w =>
        1 - β1 (((w.re - (D.zs i).re) ^ 2 + (w.im - (D.zs i).im) ^ 2) / δ ^ 2) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      dsimp [ζ_δ]; congr 1
      refine Finset.sum_eq_single i (fun j _ hji => hβ1_zero _ ?_) (fun h => absurd (Finset.mem_univ i) h)
      have hgt := hδ_disj i j hji.symm w hw; rw [dist_eq_norm] at hgt
      have hns : (w.re - (D.zs j).re) ^ 2 + (w.im - (D.zs j).im) ^ 2 = ‖w - D.zs j‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      rw [hns, le_div_iff₀ (sq_pos_of_pos hδ_pos), one_mul]; nlinarith only [hgt, hδ_pos]
    let g_i : ℂ → ℝ := fun w => β1 (((w.re - (D.zs i).re) ^ 2 + (w.im - (D.zs i).im) ^ 2) / δ ^ 2)
    have hgi_d : DifferentiableAt ℝ g_i z :=
      (hβ1_cd.comp ((((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
        ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)).div_const (δ ^ 2))).differentiable smTop_ne_zero z
    have hdx_eq : dx ζ_δ z = -(dx g_i z) := by
      rw [dx_eq_fderiv (hζδ_cd.differentiable smTop_ne_zero z), hev.fderiv_eq,
          fderiv_const_sub, neg_apply, ← dx_eq_fderiv hgi_d]
    have hdy_eq : dy ζ_δ z = -(dy g_i z) := by
      rw [dy_eq_fderiv (hζδ_cd.differentiable smTop_ne_zero z), hev.fderiv_eq,
          fderiv_const_sub, neg_apply, ← dy_eq_fderiv hgi_d]
    rw [hdx_eq, hdy_eq, neg_sq, neg_sq]
    exact radial_grad_bound hβ1_cd hδ_pos hβ1_d hMβ_nn (D.zs i) z (by
      have := Metric.mem_ball.mp hz; rw [dist_eq_norm] at this; exact this.le)
  exact ⟨hζδ_cd, hζδ_out, hζδ_in, hζδ_rg, hζδ_grad⟩

private lemma dir2_cov_memLp {Ω : Set ℂ} (hΩ : SmoothDom Ω) {P : ℂ → ℂ} {A : ℂ → ℝ}
    {M_f : ℝ} (hP_cd : ContDiff ℝ smTop P) (hA_l2 : MemLp A 2 (volume.restrict Ω))
    (hP_bd : ∀ z ∈ Ω, ‖P z‖ ≤ M_f) (e : ℂ) :
    MemLp (fun z => ‖deriv (fun t : ℝ => P (z + (t : ℂ) * e)) 0 - Complex.I * (A z : ℂ) * P z‖)
      2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure) hΩ.2.2.1.measure_lt_top⟩
  have hde_eq : ∀ z : ℂ, deriv (fun t : ℝ => P (z + (t : ℂ) * e)) 0 = fderiv ℝ P z e := fun z => by
    have hline : HasDerivAt (fun t : ℝ => z + (t : ℂ) * e) e 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const e).const_add z
      simpa using this
    have hP_fd : HasFDerivAt P (fderiv ℝ P z) (z + ((0 : ℝ) : ℂ) * e) := by
      simpa using (hP_cd.differentiable smTop_ne_zero z).hasFDerivAt
    exact (hP_fd.comp_hasDerivAt 0 hline).deriv
  have hc : Continuous (fun z => fderiv ℝ P z e) :=
    (hP_cd.continuous_fderiv smTop_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hc.norm.continuousOn
  have hd_l2 : MemLp (fun z => ‖fderiv ℝ P z e‖) 2 (volume.restrict Ω) :=
    MemLp.of_bound hc.norm.aestronglyMeasurable (max M 0)
      ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => (hM z (subset_closure hz)).trans (le_max_left _ _))
  refine (hd_l2.add (hA_l2.norm.const_mul M_f)).mono' ?_ ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => ?_)
  · simp_rw [hde_eq]
    exact (hc.aestronglyMeasurable.sub ((aestronglyMeasurable_const.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hA_l2.aestronglyMeasurable)).mul
      hP_cd.continuous.aestronglyMeasurable)).norm
  · rw [Real.norm_of_nonneg (norm_nonneg _), hde_eq z]; dsimp [Pi.add_apply]
    calc ‖fderiv ℝ P z e - Complex.I * (A z : ℂ) * P z‖
        ≤ ‖fderiv ℝ P z e‖ + ‖Complex.I * (A z : ℂ) * P z‖ := norm_sub_le _ _
      _ = ‖fderiv ℝ P z e‖ + ‖A z‖ * ‖P z‖ := by simp [Complex.norm_I, Complex.norm_real]
      _ ≤ ‖fderiv ℝ P z e‖ + M_f * ‖A z‖ := by nlinarith only [hP_bd z hz, norm_nonneg (A z)]

private lemma dir2_choose_and_assemble {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {k a s q H Hε B_star Y_sm A₀₁ A₀₂ A_new₁ A_new₂ : ℂ → ℝ}
    {P_glob : ℂ → ℂ} {ε τ R_big M_k M_a M_f : ℝ} {K : ℕ} {p_h : Fin K → ℂ}
    (hε : 0 < ε) (hτ : 0 < τ) (hR_big : 0 < R_big)
    (hC : CoeffsOk Ω k a s q H) (hHε : ContDiff ℝ smTop Hε)
    (hHε_eq : ∀ z, Hε z = H z + ε * a z * B_star z)
    (D : WeightData Ω) (hDk : D.k = k) (hDχ : D.χ = fun z => ((1 + ε) * a z)⁻¹)
    (Y : XSub hΩ D) (hY_ae : Y_sm =ᵐ[volume.restrict (Ω \ Set.range D.zs)] comp0 Y.1)
    (hres_eq : volume.restrict (Ω \ Set.range D.zs) = volume.restrict Ω)
    (hae_O : ∀ᵐ z ∂(volume.restrict Ω), z ∈ Ω \ Set.range D.zs)
    (hY_sm_cd : ContDiffOn ℝ smTop Y_sm (Ω \ Set.range D.zs)) {M_Y : ℝ}
    (hY_sm_bd : ∀ z ∈ Ω \ Set.range D.zs, |Y_sm z| ≤ M_Y)
    (hcl_sub : closure Ω ⊆ Metric.ball (0 : ℂ) (R_big - 2))
    (hA01_l2 : MemLp A₀₁ 2 (volume.restrict Ω)) (hA02_l2 : MemLp A₀₂ 2 (volume.restrict Ω))
    (hPglob_cd : ContDiff ℝ smTop P_glob)
    (hMk_nn : 0 ≤ M_k) (hMa_nn : 0 ≤ M_a) (hMf_nn : 0 ≤ M_f)
    (hk_hi : ∀ z ∈ closure Ω, k z ≤ M_k) (ha_hi : ∀ z ∈ closure Ω, a z ≤ M_a)
    (hPglob_bd : ∀ z ∈ Ω, ‖P_glob z‖ ≤ M_f)
    (hcov_l2_x : MemLp (fun z => ‖covX (P_glob, A_new₁, A_new₂) z‖) 2 (volume.restrict Ω))
    (hcov_l2_y : MemLp (fun z => ‖covY (P_glob, A_new₁, A_new₂) z‖) 2 (volume.restrict Ω))
    (hχY_int : IntegrableOn (fun z => D.χ z * Y_sm z ^ 2) Ω volume)
    (hA0_moll : ∀ τ_σ > 0, ∃ (σ : ℝ) (A₁s A₂s : ℂ → ℝ), 0 < σ ∧
      ContDiffOn ℝ smTop A₁s (Metric.ball (0 : ℂ) R_big) ∧
      ContDiffOn ℝ smTop A₂s (Metric.ball (0 : ℂ) R_big) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R_big, dx A₂s z - dy A₁s z =
        moll σ (fun z => if z ∈ Ω \ Set.range D.zs then D.χ z * (Y_sm z + Hε z) else 0) z) ∧
      (∫ z in Ω, ((A₁s z - A₀₁ z) ^ 2 + (A₂s z - A₀₂ z) ^ 2)) ≤ τ_σ ∧
      (∫ z in Ω, (moll σ (fun z => if z ∈ Ω \ Set.range D.zs then D.χ z * (Y_sm z + Hε z) else 0) z -
        (if z ∈ Ω \ Set.range D.zs then D.χ z * (Y_sm z + Hε z) else 0)) ^ 2) ≤ τ_σ)
    {c_h : Fin K → ℝ} {r_p : Fin K → ℝ}
    (hp_h : ∀ h, p_h h ∉ closure Ω ∧ 0 < r_p h ∧ Disjoint (Metric.closedBall (p_h h) (2 * r_p h)) (closure Ω))
    (hAn1_eq : ∀ z, A_new₁ z = A₀₁ z - ∑ h : Fin K, c_h h * etaX (p_h h) z)
    (hAn2_eq : ∀ z, A_new₂ z = A₀₂ z - ∑ h : Fin K, c_h h * etaY (p_h h) z)
    {C_const : ℝ}
    (hP_en_bd : (1 / 2) * ∫ z in Ω, ((k z * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 +
        ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) + s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2) +
        D.χ z * Y_sm z ^ 2 + ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) ≤
      C_const + Real.pi * ‖Y‖ ^ 2 + 2 * (τ / 3)) :
    ∃ (A₁ A₂ : ℂ → ℝ),
      okS (P_glob, A₁, A₂) ∧
      energy Ω k a s q H (P_glob, A₁, A₂) + (ε / 2) * ∫ z in Ω, a z * (B (P_glob, A₁, A₂) z - B_star z) ^ 2 ≤
        C_const + Real.pi * ‖Y‖ ^ 2 + τ ∧
      ∫ z in Ω, (B (P_glob, A₁, A₂) z - D.χ z * (comp0 Y.1 z + Hε z)) ^ 2 ≤ τ := by
  let B_real : ℂ → ℝ := fun z => if z ∈ Ω \ Set.range D.zs then D.χ z * (Y_sm z + Hε z) else 0
  have hO_open : IsOpen (Ω \ Set.range D.zs) := hΩ.1.sdiff (Set.finite_range D.zs).isClosed
  let I_cov : ℝ := (∫ z in Ω, ‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2) +
    (∫ z in Ω, ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2)
  have hIcov_nn : 0 ≤ I_cov := add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  let I_χY : ℝ := ∫ z in Ω, D.χ z * Y_sm z ^ 2
  have hIχY_nn : 0 ≤ I_χY := setIntegral_nonneg hΩ.1.measurableSet fun z hz =>
    mul_nonneg (D.hχ_pos z (subset_closure hz)).le (sq_nonneg _)
  let α_k : ℝ := (τ / 6) / ((M_k + 1) * (I_cov + 1))
  have hαk_pos : 0 < α_k := by positivity
  let α_b : ℝ := (τ / 6) / (I_χY + 1)
  have hαb_pos : 0 < α_b := by positivity
  let τ_σ : ℝ := min τ (min ((τ / 6) / ((M_k + 1) * (1 + α_k⁻¹) * (M_f ^ 2 + 1)))
    ((τ / 6) / (((1 + ε) * M_a + 1) * (1 + α_b⁻¹))))
  have hτσ_pos : 0 < τ_σ := lt_min hτ (lt_min (by positivity) (by positivity))
  obtain ⟨σ, A₁s, A₂s, hσ_pos, hA1s_cd, hA2s_cd, hσ_curl, hA_diff, hB_diff⟩ := hA0_moll τ_σ hτσ_pos
  obtain ⟨hBε_l2, hBm_l2⟩ := dir2_B_real_memLp hΩ.1 hΩ.2.2.1 hO_open (fun _ hz => hz.1) hres_eq hae_O
    D.hχ_cd hHε hY_sm_cd hY_sm_bd hσ_pos
  have hB_eq_r : ∀ z ∈ Ω \ Set.range D.zs, B_real z = D.χ z * (Y_sm z + Hε z) := fun z hz => ite_eq_left hz
  have hBε_l2' : MemLp B_real 2 (volume.restrict Ω) :=
    hBε_l2.ae_eq (Filter.Eventually.of_forall fun z => by
      dsimp only [B_real]; by_cases hz : z ∈ Ω \ Set.range D.zs <;> simp [hz])
  have hBm_l2' : MemLp (moll σ B_real) 2 (volume.restrict Ω) :=
    hBm_l2.ae_eq (Filter.Eventually.of_forall fun z => by
      congr 2; ext w; dsimp only [B_real]; by_cases hw : w ∈ Ω \ Set.range D.zs <;> simp [hw])
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure) hΩ.2.2.1.measure_lt_top⟩
  have hAs_l2_x : MemLp (fun z => A₁s z - A₀₁ z) 2 (volume.restrict Ω) := by
    obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn (hA1s_cd.continuousOn.mono
      (hcl_sub.trans (Metric.ball_subset_ball (by linarith only []))))
    exact (MemLp.of_bound ((hA1s_cd.continuousOn.mono (subset_closure.trans (hcl_sub.trans
      (Metric.ball_subset_ball (by linarith only []))))).aestronglyMeasurable hΩ.1.measurableSet) (max M 0)
      ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => (hM z (subset_closure hz)).trans (le_max_left _ _))).sub hA01_l2
  have hAs_l2_y : MemLp (fun z => A₂s z - A₀₂ z) 2 (volume.restrict Ω) := by
    obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn (hA2s_cd.continuousOn.mono
      (hcl_sub.trans (Metric.ball_subset_ball (by linarith only []))))
    exact (MemLp.of_bound ((hA2s_cd.continuousOn.mono (subset_closure.trans (hcl_sub.trans
      (Metric.ball_subset_ball (by linarith only []))))).aestronglyMeasurable hΩ.1.measurableSet) (max M 0)
      ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => (hM z (subset_closure hz)).trans (le_max_left _ _))).sub hA02_l2
  have hsmall_k : (1 / 2) * (M_k * (α_k * I_cov + (1 + α_k⁻¹) * M_f ^ 2 * τ_σ)) ≤ (τ / 3) / 2 := by
    have h1 : M_k * (α_k * I_cov) ≤ τ / 6 := by
      have : M_k * I_cov ≤ (M_k + 1) * (I_cov + 1) := by nlinarith only [hMk_nn, hIcov_nn]
      calc M_k * (α_k * I_cov) = α_k * (M_k * I_cov) := by ring
        _ ≤ α_k * ((M_k + 1) * (I_cov + 1)) := mul_le_mul_of_nonneg_left this hαk_pos.le
        _ = τ / 6 := by dsimp [α_k]; field_simp [(by positivity : (M_k + 1) * (I_cov + 1) ≠ 0)]
    have h2 : M_k * ((1 + α_k⁻¹) * M_f ^ 2 * τ_σ) ≤ τ / 6 := by
      have hle : τ_σ ≤ (τ / 6) / ((M_k + 1) * (1 + α_k⁻¹) * (M_f ^ 2 + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have hcoef : M_k * (1 + α_k⁻¹) * M_f ^ 2 ≤ (M_k + 1) * (1 + α_k⁻¹) * (M_f ^ 2 + 1) := by
        have hp : 0 ≤ 1 + α_k⁻¹ := by positivity
        nlinarith only [hMk_nn, sq_nonneg M_f, hp]
      calc _ = (M_k * (1 + α_k⁻¹) * M_f ^ 2) * τ_σ := by ring
        _ ≤ ((M_k + 1) * (1 + α_k⁻¹) * (M_f ^ 2 + 1)) * τ_σ := mul_le_mul_of_nonneg_right hcoef hτσ_pos.le
        _ ≤ ((M_k + 1) * (1 + α_k⁻¹) * (M_f ^ 2 + 1)) * ((τ / 6) / ((M_k + 1) * (1 + α_k⁻¹) * (M_f ^ 2 + 1))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = τ / 6 := mul_div_cancel₀ _ (by positivity)
    linarith only [h1, h2]
  have hsmall_b : (1 / 2) * (α_b * I_χY + (1 + ε) * M_a * (1 + α_b⁻¹) * τ_σ) ≤ (τ / 3) / 2 := by
    have h1 : α_b * I_χY ≤ τ / 6 := by
      calc α_b * I_χY ≤ α_b * (I_χY + 1) := mul_le_mul_of_nonneg_left (by linarith only []) hαb_pos.le
        _ = τ / 6 := by dsimp [α_b]; field_simp [(by positivity : I_χY + 1 ≠ 0)]
    have h2 : (1 + ε) * M_a * (1 + α_b⁻¹) * τ_σ ≤ τ / 6 := by
      have hle : τ_σ ≤ (τ / 6) / (((1 + ε) * M_a + 1) * (1 + α_b⁻¹)) := (min_le_right _ _).trans (min_le_right _ _)
      have hcoef : (1 + ε) * M_a * (1 + α_b⁻¹) ≤ ((1 + ε) * M_a + 1) * (1 + α_b⁻¹) := by
        have hp : 0 ≤ 1 + α_b⁻¹ := by positivity
        nlinarith only [hp]
      calc _ ≤ ((1 + ε) * M_a + 1) * (1 + α_b⁻¹) * τ_σ := mul_le_mul_of_nonneg_right hcoef hτσ_pos.le
        _ ≤ ((1 + ε) * M_a + 1) * (1 + α_b⁻¹) * ((τ / 6) / (((1 + ε) * M_a + 1) * (1 + α_b⁻¹))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = τ / 6 := mul_div_cancel₀ _ (by positivity)
    linarith only [h1, h2]
  obtain ⟨A₁, A₂, hok, hB_eq, hE_bd⟩ := dir2_assemble_step hΩ hε hC hHε hHε_eq D hDk hDχ
    hB_eq_r hR_big hcl_sub hA01_l2 hA02_l2 hp_h hPglob_cd hA1s_cd hA2s_cd trivial hσ_curl hτσ_pos
    hA_diff hB_diff (by positivity : 0 < τ / 3) M_f hMf_nn hPglob_bd
    hAn1_eq hAn2_eq hcov_l2_x hcov_l2_y hχY_int hBε_l2' hAs_l2_x hAs_l2_y hBm_l2'
    M_k M_a hMk_nn hMa_nn hk_hi ha_hi α_k hαk_pos α_b hαb_pos hsmall_k hsmall_b
  refine ⟨A₁, A₂, hok, by linarith only [hE_bd, hP_en_bd], ?_⟩
  have hcongr : ∫ z in Ω, (B (P_glob, A₁, A₂) z - D.χ z * (comp0 Y.1 z + Hε z)) ^ 2 =
      ∫ z in Ω, (moll σ B_real z - B_real z) ^ 2 := by
    refine integral_congr_ae ?_
    have hY_ae' : Y_sm =ᵐ[volume.restrict Ω] comp0 Y.1 := by rwa [← hres_eq]
    filter_upwards [hae_O, hY_ae'] with z hz hzy
    rw [hB_eq z hz.1, hB_eq_r z hz, hzy]
  rw [hcongr]; exact hB_diff.trans (min_le_left _ _)

private lemma dir2_norm_diff_bound {Ω U_δ T_η : Set ℂ} (hΩ : SmoothDom Ω) {τ : ℝ} (hτ : 0 < τ)
    (D : WeightData Ω) {P_glob : ℂ → ℂ} {f_cut g_col : ℂ → ℝ} {M_f : ℝ}
    (hPglob_cd : ContDiff ℝ smTop P_glob)
    (hPglob_bd : ∀ z ∈ Ω, ‖P_glob z‖ ≤ M_f)
    (hf_hi : ∀ z ∈ closure Ω, ‖D.P z‖ ≤ M_f)
    (hMf_nn : 0 ≤ M_f)
    (_hδ_pos : 0 < (1 : ℝ)) (hUδ_m : MeasurableSet U_δ)
    (hUδ_sub : U_δ ⊆ Ω)
    (hf_cut_int : IntegrableOn f_cut Ω volume)
    (hf_cut_nn : ∀ z ∈ Ω, 0 ≤ f_cut z)
    (hf_cut_ge : ∀ z ∈ Ω, 4 * M_f ^ 2 ≤ f_cut z)
    (hδ_le : ∫ z in U_δ, f_cut z ≤ τ / 2)
    (hTη_m : MeasurableSet T_η)
    (hTη_sub : T_η ⊆ Ω)
    (hg_col_int : IntegrableOn g_col Ω volume)
    (hg_col_nn : ∀ z ∈ Ω, 0 ≤ g_col z)
    (hg_col_ge : ∀ z ∈ Ω, 4 * M_f ^ 2 ≤ g_col z)
    (hη_le : ∫ z in T_η, g_col z ≤ τ / 2)
    (hPeq_out : ∀ z ∈ Ω, z ∉ U_δ → z ∉ T_η → ‖P_glob z‖ = ‖D.P z‖) :
    ∫ z in Ω, (‖P_glob z‖ - ‖D.P z‖) ^ 2 ≤ τ := by
  have _ := hτ; have _ := hMf_nn
  have hdiff_i : IntegrableOn (fun z => (‖P_glob z‖ - ‖D.P z‖) ^ 2) Ω volume :=
    (((hPglob_cd.continuous.norm.sub D.hP_cd.continuous.norm).pow 2).continuousOn.integrableOn_compact hΩ.2.2.1).mono_set subset_closure
  have hU_i : IntegrableOn (U_δ.indicator f_cut) Ω volume := hf_cut_int.indicator hUδ_m
  have hT_i : IntegrableOn (T_η.indicator g_col) Ω volume := hg_col_int.indicator hTη_m
  have hpt_d : ∀ z ∈ Ω, (‖P_glob z‖ - ‖D.P z‖) ^ 2 ≤ U_δ.indicator f_cut z + T_η.indicator g_col z := fun z hz => by
    have hU_nn : 0 ≤ U_δ.indicator f_cut z := Set.indicator_nonneg (fun w hw => hf_cut_nn w (hUδ_sub hw)) z
    have hT_nn : 0 ≤ T_η.indicator g_col z := Set.indicator_nonneg (fun w hw => hg_col_nn w (hTη_sub hw)) z
    have h4_bd : (‖P_glob z‖ - ‖D.P z‖) ^ 2 ≤ 4 * M_f ^ 2 := by
      have h1 : |‖P_glob z‖ - ‖D.P z‖| ≤ 2 * M_f :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
          linarith only [hPglob_bd z hz, hf_hi z (subset_closure hz)])
      calc _ = |‖P_glob z‖ - ‖D.P z‖| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * M_f) ^ 2 := by nlinarith only [h1, abs_nonneg (‖P_glob z‖ - ‖D.P z‖), hMf_nn]
        _ = 4 * M_f ^ 2 := by ring
    by_cases hzu : z ∈ U_δ
    · rw [Set.indicator_of_mem hzu]; linarith only [h4_bd, hf_cut_ge z hz, hT_nn]
    · by_cases hzt : z ∈ T_η
      · rw [Set.indicator_of_mem hzt]; linarith only [h4_bd, hg_col_ge z hz, hU_nn]
      · rw [hPeq_out z hz hzu hzt, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
        linarith only [hU_nn, hT_nn]
  have hU_eq : ∫ z in U_δ, f_cut z = ∫ z in Ω, U_δ.indicator f_cut z := by
    rw [setIntegral_indicator hUδ_m, Set.inter_eq_self_of_subset_right hUδ_sub]
  have hT_eq : ∫ z in T_η, g_col z = ∫ z in Ω, T_η.indicator g_col z := by
    rw [setIntegral_indicator hTη_m, Set.inter_eq_self_of_subset_right hTη_sub]
  have hle := setIntegral_mono_on hdiff_i (hU_i.add hT_i) hΩ.1.measurableSet hpt_d
  have hadd := integral_add hU_i hT_i
  change ∫ z in Ω, (‖P_glob z‖ - ‖D.P z‖) ^ 2 ≤ ∫ z in Ω, U_δ.indicator f_cut z + T_η.indicator g_col z at hle
  rw [hadd, ← hU_eq, ← hT_eq] at hle
  linarith only [hle, hδ_le, hη_le]

private lemma dir2_Pglob_le_gen {Ω O : Set ℂ} {D : WeightData Ω} {P_raw P_glob : ℂ → ℂ}
    {χ_Ω ζ_δ : ℂ → ℝ} {Ψ : ℂ → ℂ} {δ M_P : ℝ}
    (hχ_one : ∀ z ∈ closure Ω, χ_Ω z = 1)
    (hζ_rg : ∀ w, 0 ≤ ζ_δ w ∧ ζ_δ w ≤ 1)
    (hζ_in : ∀ (i : Fin D.N) (w : ℂ), ‖w - D.zs i‖ ≤ δ / 2 → ζ_δ w = 0)
    (hPraw_norm : ∀ w ∈ O, ‖P_raw w‖ = ‖D.P w‖)
    (hΨ_in : ∀ z ∈ closure Ω, Ψ z ∈ Ω)
    (hW : ∀ z ∈ closure Ω, Ψ z ∈ O ∨ Ψ z ∈ ⋃ i : Fin D.N, Metric.ball (D.zs i) (δ / 2))
    (hδ_pos : 0 < δ)
    (hPglob_eq : ∀ z, P_glob z = (χ_Ω z : ℂ) * ((ζ_δ (Ψ z) : ℂ) * P_raw (Ψ z)))
    (hMP : ∀ z ∈ closure Ω, ‖D.P z‖ ≤ M_P) :
    ∀ z ∈ Ω, ‖P_glob z‖ ≤ M_P := fun z hz => by
  have _ := hδ_pos
  rw [hPglob_eq z, hχ_one z (subset_closure hz)]
  simp only [Complex.ofReal_one, one_mul, norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (hζ_rg _).1]
  rcases hW z (subset_closure hz) with hO | hB
  · rw [hPraw_norm (Ψ z) hO]
    calc ζ_δ (Ψ z) * ‖D.P (Ψ z)‖ ≤ 1 * ‖D.P (Ψ z)‖ := mul_le_mul_of_nonneg_right (hζ_rg _).2 (norm_nonneg _)
      _ ≤ M_P := by rw [one_mul]; exact hMP _ (subset_closure (hΨ_in z (subset_closure hz)))
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hB
    have h0 := hζ_in i (Ψ z) (by have := Metric.mem_ball.mp hi; rw [dist_eq_norm] at this; exact this.le)
    rw [h0, zero_mul]
    exact (norm_nonneg (D.P z)).trans (hMP z (subset_closure hz))

theorem fixed_mod_upper_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {k a s q H Hε B_star : ℂ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hC : CoeffsOk Ω k a s q H) (hHε : ContDiff ℝ smTop Hε)
    (hHε_eq : ∀ z, Hε z = H z + ε * a z * B_star z)
    (hB_star_c : ContinuousOn B_star (closure Ω))
    (D : WeightData Ω) (hDk : D.k = k) (hDχ : D.χ = fun z => ((1 + ε) * a z)⁻¹)
    (uH : XSub hΩ D)
    (huH : ∀ V : XSub hΩ D, @inner ℝ (XSub hΩ D) _ uH V = ∫ z, Hε z * comp0 V.1 z ∂μχ D)
    (d : Fin D.N → ℤ) {M_Y : ℝ} (hMY : 0 ≤ M_Y)
    (hY_bd : ∀ᵐ z ∂μχ D, |comp0 (((∑ i, (d i : ℝ) • Gvec hΩ D i) - uH).1) z| ≤ M_Y)
    {τ : ℝ} (hτ : 0 < τ) :
    let f : ℂ → ℝ := fun z => ‖D.P z‖
    let C_const : ℝ := (1 / 2) * ∫ z in Ω,
      (k z * (dx f z ^ 2 + dy f z ^ 2) + s z / 4 * (q z - f z ^ 2) ^ 2 +
        ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2)
    ∃ (P : ℂ → ℂ) (A₁ A₂ : ℂ → ℝ),
      okS (P, A₁, A₂) ∧
      energy Ω k a s q H (P, A₁, A₂) + (ε / 2) * ∫ z in Ω, a z * (B (P, A₁, A₂) z - B_star z) ^ 2 ≤
        C_const + Real.pi * ‖(∑ i, (d i : ℝ) • Gvec hΩ D i) - uH‖ ^ 2 + τ ∧
      (∫ z in Ω, (B (P, A₁, A₂) z -
        D.χ z * (comp0 (((∑ i, (d i : ℝ) • Gvec hΩ D i) - uH).1) z + Hε z)) ^ 2) ≤ τ ∧
      (∀ M_P : ℝ, (∀ z ∈ closure Ω, ‖D.P z‖ ≤ M_P) → ∀ z ∈ Ω, ‖P z‖ ≤ M_P) ∧
      (∫ z in Ω, (‖P z‖ - ‖D.P z‖) ^ 2) ≤ τ := by
  intro f C_const
  let Y : XSub hΩ D := (∑ i, (d i : ℝ) • Gvec hΩ D i) - uH
  let O_punc : Set ℂ := Ω \ Set.range D.zs
  have hO_open : IsOpen O_punc := hΩ.1.sdiff (Set.finite_range D.zs).isClosed
  have hzero_range : volume (Set.range D.zs) = 0 := (Set.finite_range D.zs).measure_zero volume
  have hres_eq : volume.restrict O_punc = volume.restrict Ω :=
    Measure.restrict_congr_set (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hzero_range)
      fun z hz => by exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩)
  have hae_O : ∀ᵐ z ∂(volume.restrict Ω), z ∈ O_punc :=
    (ae_restrict_mem hΩ.1.measurableSet).and (ae_iff.mpr (le_antisymm
      ((Measure.restrict_apply_le _ _).trans (by
        rw [show {x | ¬x ∉ Set.range D.zs} = Set.range D.zs from by ext; simp, hzero_range])) bot_le))
  -- Step 1: Smooth representative `Y_sm` on `O_punc`
  obtain ⟨Y_sm, hY_sm_cd, hY_ae, hYx_ae, hYy_ae, hY_sm_bd, hY_pde⟩ :=
    dir2_smooth_Y_rep hΩ D hHε hMY d uH huH hY_bd
  -- Step 2: Biot–Savart pair `(A₀₁, A₀₂)` and mollified approximations for `B_ε_real`
  let B_real : ℂ → ℝ := fun z => if z ∈ O_punc then D.χ z * (Y_sm z + Hε z) else 0
  obtain ⟨R_big, A₀₁, A₀₂, hR_big, hcl_sub, hA01_cd, hA02_cd, hA01_l2, hA02_l2, hA0_curl, hA0_wcurl, hA0_moll⟩ :=
    dir2_biot_savart_pair hΩ D hHε hMY hY_sm_cd hY_sm_bd
  -- Step 3–5: Fixed hole periods `c_h` independent of compact `K_sub ⊆ O_punc`
  obtain ⟨K, p_h, c_h, r_p, hp_h, hex_pot⟩ :=
    dir2_exact_potential hΩ D hHε d uH huH hY_sm_cd hY_ae hYx_ae hYy_ae hY_pde
      hA01_cd hA02_cd hA01_l2 hA02_l2 (fun z hz => (hA0_curl z hz).1) hA0_wcurl
  let A_new₁ : ℂ → ℝ := fun z => A₀₁ z - ∑ h : Fin K, c_h h * etaX (p_h h) z
  let A_new₂ : ℂ → ℝ := fun z => A₀₂ z - ∑ h : Fin K, c_h h * etaY (p_h h) z
  -- Basic coefficient bounds on compact nonempty `closure Ω`
  have ha_pos : ∀ z ∈ closure Ω, 0 < a z := fun z hz => (hC.2.2.2.2.2 z hz).2.1
  have hk_pos : ∀ z ∈ closure Ω, 0 < k z := fun z hz => (hC.2.2.2.2.2 z hz).1
  have hcl_ne : (closure Ω).Nonempty := (frontier_nonempty_of_smoothDom hΩ).mono frontier_subset_closure
  obtain ⟨zc, hzc, hkc_min⟩ := hΩ.2.2.1.exists_isMinOn hcl_ne hC.1.continuous.continuousOn
  let c_k : ℝ := k zc
  have hc_k_pos : 0 < c_k := hk_pos zc hzc
  have hk_lo : ∀ z ∈ closure Ω, c_k ≤ k z := fun z hz => hkc_min hz
  obtain ⟨Mk0, hMk0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hC.1.continuous.continuousOn
  let M_k : ℝ := max Mk0 0
  have hMk_nn : 0 ≤ M_k := le_max_right _ _
  have hk_hi : ∀ z ∈ closure Ω, k z ≤ M_k := fun z hz =>
    (le_abs_self _).trans ((show |k z| ≤ Mk0 from by simpa [Real.norm_eq_abs] using hMk0 z hz).trans (le_max_left _ _))
  obtain ⟨Ma0, hMa0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hC.2.1.continuous.continuousOn
  let M_a : ℝ := max Ma0 0
  have hMa_nn : 0 ≤ M_a := le_max_right _ _
  have ha_hi : ∀ z ∈ closure Ω, a z ≤ M_a := fun z hz =>
    (le_abs_self _).trans ((show |a z| ≤ Ma0 from by simpa [Real.norm_eq_abs] using hMa0 z hz).trans (le_max_left _ _))
  obtain ⟨Ms0, hMs0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hC.2.2.1.continuous.continuousOn
  let M_s : ℝ := max Ms0 0
  have hMs_nn : 0 ≤ M_s := le_max_right _ _
  have hs_hi : ∀ z ∈ closure Ω, s z ≤ M_s := fun z hz =>
    (le_abs_self _).trans ((show |s z| ≤ Ms0 from by simpa [Real.norm_eq_abs] using hMs0 z hz).trans (le_max_left _ _))
  obtain ⟨Mq0, hMq0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hC.2.2.2.1.continuous.continuousOn
  let M_q : ℝ := max Mq0 0
  have hMq_nn : 0 ≤ M_q := le_max_right _ _
  have hq_hi : ∀ z ∈ closure Ω, |q z| ≤ M_q := fun z hz =>
    (show |q z| ≤ Mq0 from by simpa [Real.norm_eq_abs] using hMq0 z hz).trans (le_max_left _ _)
  obtain ⟨Mf0, hMf0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn D.hP_cd.continuous.norm.continuousOn
  let M_f : ℝ := max Mf0 0
  have hMf_nn : 0 ≤ M_f := le_max_right _ _
  have hf_hi : ∀ z ∈ closure Ω, f z ≤ M_f := fun z hz =>
    (show f z ≤ Mf0 from by simpa [f, Real.norm_of_nonneg (norm_nonneg _)] using hMf0 z hz).trans (le_max_left _ _)
  obtain ⟨hi_kf, hχY_int, hi_wY, hAn1_l2, hAn2_l2, hi_An, hi_pot_f, hi_const, htarget_eq⟩ :=
    dir2_upper_norms hΩ (_Hε := Hε) (ε := ε) hC hB_star_c D Y hY_ae hYx_ae hYy_ae hA01_l2 hA02_l2
      (fun h => (hp_h h).1) hres_eq hae_O hk_hi
  -- Step 7a: Separation distances `d_fr`, `d_pt` and smooth radial 1D cutoff `β`
  obtain ⟨β, M_β, hβ_cd, hMβ_nn, hβ_rg, hβ_one, hβ_zero, hβ_d⟩ := smooth_radial_cutoff_1d
  obtain ⟨d_fr, hdfr_pos, hdfr⟩ : ∃ d_fr > 0, ∀ i : Fin D.N, d_fr ≤ Metric.infDist (D.zs i) (frontier Ω) := by
    by_cases hN : D.N = 0
    · exact ⟨1, one_pos, fun i => absurd i.isLt (by omega)⟩
    have hfr_ne := frontier_nonempty_of_smoothDom hΩ
    have hpos : ∀ i : Fin D.N, 0 < Metric.infDist (D.zs i) (frontier Ω) := fun i =>
      (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp fun h => h.2 (by rw [hΩ.1.interior_eq]; exact D.hzs_mem i)
    obtain ⟨im, _, hmin⟩ := Finset.univ.exists_min_image (fun i : Fin D.N => Metric.infDist (D.zs i) (frontier Ω))
      ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
    exact ⟨Metric.infDist (D.zs im) (frontier Ω), hpos im, fun i => hmin i (Finset.mem_univ _)⟩
  -- Step 7b: Choose `δ > 0` small enough for the vortex cutoff error `≤ τ / 3`
  let C_pot : ℝ := M_s / 4 * (M_q + M_f ^ 2) ^ 2
  have hCpot_nn : 0 ≤ C_pot := by positivity
  let f_cut : ℂ → ℝ := fun z => 2 * (k z * (dx f z ^ 2 + dy f z ^ 2) + wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2)) +
    (2 * M_k * (4 * M_β ^ 2 * D.c_hi ^ 2) + C_pot + 4 * M_f ^ 2)
  have hf_cut_int : IntegrableOn f_cut Ω volume :=
    ((hi_kf.add hi_wY).const_mul 2).add (integrableOn_const (by
      exact (lt_of_le_of_lt (measure_mono subset_closure) hΩ.2.2.1.measure_lt_top).ne))
  have hf_cut_nn : ∀ z ∈ Ω, 0 ≤ f_cut z := fun z hz => by
    have hw : 0 ≤ wFun D z := inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
    have hk0 := (hk_pos z (subset_closure hz)).le
    exact add_nonneg
      (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hk0 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg hw (add_nonneg (sq_nonneg _) (sq_nonneg _)))))
      (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMk_nn) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg M_β)) (sq_nonneg D.c_hi))) hCpot_nn) (mul_nonneg (by norm_num) (sq_nonneg M_f)))
  let U_ball : ℝ → Set ℂ := fun t => (⋃ i : Fin D.N, Metric.ball (D.zs i) t) ∩ Ω
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_small_setIntegral_vanish hΩ.1.measurableSet hf_cut_int hf_cut_nn U_ball
    (fun _ _ => (isOpen_iUnion fun _ => Metric.isOpen_ball).measurableSet.inter hΩ.1.measurableSet)
    (fun _ _ => Set.inter_subset_right)
    (hae_O.mono fun z hz => by
      by_cases hN : D.N = 0
      · exact ⟨1, one_pos, fun t _ _ hm => by obtain ⟨i, _⟩ := Set.mem_iUnion.mp hm.1; exact absurd i.isLt (by omega)⟩
      · obtain ⟨im, _, hmin⟩ := Finset.univ.exists_min_image (fun i : Fin D.N => dist z (D.zs i))
          ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
        have hpos : 0 < dist z (D.zs im) := dist_pos.mpr fun h => hz.2 ⟨im, h.symm⟩
        refine ⟨dist z (D.zs im), hpos, fun t _ hlt hm => ?_⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm.1
        have h1 := hmin i (Finset.mem_univ _)
        rw [Metric.mem_ball] at hi; linarith only [h1, hi, hlt])
    (by positivity : 0 < τ / 2)
  let δ : ℝ := min (δ₀ / 2) (min (D.r / 2) (d_fr / 4))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (lt_min (half_pos D.hr_pos) (by linarith only [hdfr_pos]))
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  have hδ_le_r2 : δ ≤ D.r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_fr : δ ≤ d_fr / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_disj : ∀ i j : Fin D.N, i ≠ j → ∀ z ∈ Metric.ball (D.zs i) δ, δ < dist z (D.zs j) := fun i j hij z hz => by
    have h1 : 4 * D.r ≤ dist (D.zs i) (D.zs j) := D.hsep i j hij
    have h2 : dist z (D.zs i) < δ := Metric.mem_ball.mp hz
    rw [dist_comm] at h2
    have h3 := dist_triangle (D.zs i) z (D.zs j)
    linarith only [h1, h2, h3, hδ_le_r2, D.hr_pos]
  let ζ_δ : ℂ → ℝ := fun z =>
    1 - ∑ i : Fin D.N, β (((z.re - (D.zs i).re) ^ 2 + (z.im - (D.zs i).im) ^ 2) / δ ^ 2)
  obtain ⟨hζδ_cd, hζδ_out, hζδ_in, hζδ_rg, hζδ_grad⟩ :=
    dir2_punct_cutoff (β := fun _ => 0) D hβ_cd hMβ_nn hβ_rg hβ_one hβ_zero hβ_d hδ_pos hδ_disj
  -- Step 7c: Collar map `Ψ η` and choose `η > 0` small enough for collar error `≤ τ / 3`
  obtain ⟨η₀, c_s, C_s, C_col, C_col', C_Ψ, Ψ, hη₀, hcs_pos, hCs_pos, hCcol_pos, hCcol'_pos, hCΨ_pos,
    hΨ_cd, hΨ_in, hΨ_id, hΨ_fd, hΨ_lint⟩ := exists_collar_map hΩ
  let g_dom : ℂ → ℝ := fun z =>
    (2 / c_k) * (k z * (dx f z ^ 2 + dy f z ^ 2) + wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2)) +
      2 * M_f ^ 2 * (A_new₁ z ^ 2 + A_new₂ z ^ 2)
  have hg_dom_int : IntegrableOn g_dom Ω volume :=
    ((hi_kf.add hi_wY).const_mul (2 / c_k)).add (hi_An.const_mul (2 * M_f ^ 2))
  have hg_dom_nn : ∀ z ∈ Ω, 0 ≤ g_dom z := fun z hz => by
    have hw : 0 ≤ wFun D z := inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
    have hk0 := (hk_pos z (subset_closure hz)).le
    exact add_nonneg
      (mul_nonneg (div_nonneg (by norm_num) hc_k_pos.le)
        (add_nonneg (mul_nonneg hk0 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (mul_nonneg hw (add_nonneg (sq_nonneg _) (sq_nonneg _)))))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg M_f)) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  let C_T : ℝ := max C_col' (2 * C_s)
  have hCT_pos : 0 < C_T := lt_of_lt_of_le hCcol'_pos (le_max_left _ _)
  let T_all : ℝ → Set ℂ := fun t => {z ∈ Ω | Metric.infDist z (frontier Ω) < C_T * t}
  let g_col : ℂ → ℝ := fun z =>
    (2 * M_k * M_f ^ 2 * (A_new₁ z ^ 2 + A_new₂ z ^ 2) + (C_pot + 4 * M_f ^ 2)) +
      M_k * 8 * C_Ψ ^ 2 * (C_col + 1) * g_dom z
  have hg_col_int : IntegrableOn g_col Ω volume :=
    ((hi_An.const_mul (2 * M_k * M_f ^ 2)).add (integrableOn_const (C := C_pot + 4 * M_f ^ 2)
      (hs := (measure_mono subset_closure |>.trans_lt hΩ.2.2.1.measure_lt_top).ne))).add
      (hg_dom_int.const_mul (M_k * 8 * C_Ψ ^ 2 * (C_col + 1)))
  have hg_col_nn : ∀ z ∈ Ω, 0 ≤ g_col z := fun z hz => add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMk_nn) (sq_nonneg M_f)) (add_nonneg (sq_nonneg _) (sq_nonneg _))) (add_nonneg hCpot_nn (mul_nonneg (by norm_num) (sq_nonneg M_f))))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hMk_nn (by norm_num)) (sq_nonneg C_Ψ)) (by linarith only [hCcol_pos])) (hg_dom_nn z hz))
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := exists_small_setIntegral_vanish hΩ.1.measurableSet hg_col_int hg_col_nn T_all
    (fun _ _ => hΩ.1.measurableSet.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const).measurableSet)
    (fun _ _ z hz => hz.1)
    ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
      have hpos : 0 < Metric.infDist z (frontier Ω) :=
        (isClosed_frontier.notMem_iff_infDist_pos (frontier_nonempty_of_smoothDom hΩ)).mp
          fun h => h.2 (by rw [hΩ.1.interior_eq]; exact hz)
      refine ⟨Metric.infDist z (frontier Ω) / C_T, div_pos hpos hCT_pos, fun t _ hlt hm => ?_⟩
      have h1 : C_T * t < Metric.infDist z (frontier Ω) := by
        calc C_T * t < C_T * (Metric.infDist z (frontier Ω) / C_T) := mul_lt_mul_of_pos_left hlt hCT_pos
          _ = Metric.infDist z (frontier Ω) := mul_div_cancel₀ _ hCT_pos.ne'
      linarith only [h1, hm.2])
    (by positivity : 0 < τ / 2)
  let η : ℝ := min (min (η₀ / 2) (η₁ / 2)) (d_fr / (4 * C_T))
  have hη_pos : 0 < η := lt_min (lt_min (half_pos hη₀) (half_pos hη₁_pos)) (div_pos hdfr_pos (by positivity))
  have hη_lt₀ : η < η₀ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hη₀)
  have hη_lt₁ : η < η₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hη₁_pos)
  have hCTη_lt : C_T * η < d_fr / 2 := by
    have hle : η ≤ d_fr / (4 * C_T) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hle hCT_pos.le
    have hval : C_T * (d_fr / (4 * C_T)) = d_fr / 4 := by field_simp [hCT_pos.ne']
    linarith only [this, hval, hdfr_pos]
  have hCsη_lt : C_s * η < d_fr / 2 := by
    have : C_s ≤ C_T := (by linarith only [hCs_pos] : C_s ≤ 2 * C_s).trans (le_max_right _ _)
    nlinarith only [this, hη_pos, hCTη_lt]
  have hCcη_lt : C_col' * η < d_fr / 2 := by
    have : C_col' ≤ C_T := le_max_left _ _
    nlinarith only [this, hη_pos, hCTη_lt]
  -- Step 7d: Apply `dir2_exact_potential` on `K_η` and `dir2_unit_factor` on `O`
  let K_η : Set ℂ := {z ∈ closure Ω | c_s * η / 2 ≤ Metric.infDist z (frontier Ω)} \
    ⋃ i : Fin D.N, Metric.ball (D.zs i) (δ / 4)
  have hKη_cpct : IsCompact K_η := hΩ.2.2.1.of_isClosed_subset
    ((isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt _))).sdiff
      (isOpen_iUnion fun _ => Metric.isOpen_ball))
    (fun z hz => hz.1.1)
  have hKη_sub : K_η ⊆ O_punc := fun z hz => by
    have hzΩ : z ∈ Ω := by
      by_contra hnot
      have hfr : z ∈ frontier Ω := ⟨hz.1.1, fun hi => hnot (interior_subset hi)⟩
      have h0 : Metric.infDist z (frontier Ω) = 0 := Metric.infDist_zero_of_mem hfr
      linarith only [hz.1.2, h0, mul_pos hcs_pos hη_pos]
    refine ⟨hzΩ, fun ⟨i, hi⟩ => hz.2 (Set.mem_iUnion.mpr ⟨i, by rw [← hi]; exact Metric.mem_ball_self (by linarith only [hδ_pos])⟩)⟩
  obtain ⟨O, φ, hO_isOpen, hKη_O, hO_O, hφ_cd, hφ_grad⟩ := hex_pot K_η hKη_cpct hKη_sub
  obtain ⟨P_raw, hPraw_cd, hPraw_norm, hPraw_en⟩ :
      ∃ P_raw : ℂ → ℂ,
        ContDiffOn ℝ smTop P_raw O ∧
        (∀ z ∈ O, ‖P_raw z‖ = f z) ∧
        (∀ z ∈ O, D.k z * (‖covX (P_raw, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_raw, A_new₁, A_new₂) z‖ ^ 2) =
          D.k z * (dx f z ^ 2 + dy f z ^ 2) + wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2)) :=
    ⟨_, dir2_unit_factor hO_isOpen hO_O hφ_cd hφ_grad⟩
  -- Build `χ_Ω` supported inside `W := (Ψ η)⁻¹' (O ∪ ⋃ B_{δ/2}(zs i)) ∩ ball 0 (R_big - 1)`
  let W_good : Set ℂ := O ∪ ⋃ i : Fin D.N, Metric.ball (D.zs i) (δ / 2)
  have hWg_open : IsOpen W_good := hO_isOpen.union (isOpen_iUnion fun _ => Metric.isOpen_ball)
  let W : Set ℂ := (Ψ η) ⁻¹' W_good ∩ Metric.ball (0 : ℂ) (R_big - 1)
  have hW_open : IsOpen W := (hWg_open.preimage (hΨ_cd η hη_pos hη_lt₀).continuous).inter Metric.isOpen_ball
  have hcl_W : closure Ω ⊆ W := fun z hz => by
    refine ⟨?_, Metric.ball_subset_ball (by linarith only []) (hcl_sub hz)⟩
    obtain ⟨hmem, hdist⟩ := hΨ_in η hη_pos hη_lt₀ z hz
    by_cases hball : Ψ η z ∈ ⋃ i : Fin D.N, Metric.ball (D.zs i) (δ / 2)
    · exact Or.inr hball
    · refine Or.inl (hKη_O ⟨⟨subset_closure hmem, by linarith only [hdist, mul_pos hcs_pos hη_pos]⟩, fun hm => hball ?_⟩)
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
      exact Set.mem_iUnion.mpr ⟨i, Metric.ball_subset_ball (by linarith only [hδ_pos]) hi⟩
  obtain ⟨χ_Ω, hχΩ_cd, _, hχΩ_one, hχΩ_ts⟩ := exists_cutoff_with_tsupport hΩ.2.2.1 hW_open hcl_W
    ⟨((R_big : ℝ) : ℂ), fun h => by
      have := Metric.mem_ball.mp h.2; rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR_big.le] at this
      linarith only [this]⟩
  -- Global smooth field `P_glob := χ_Ω * (ζ_δ ∘ Ψ η) * (P_raw ∘ Ψ η)`
  let P_glob : ℂ → ℂ := fun z => (χ_Ω z : ℂ) * ((ζ_δ (Ψ η z) : ℂ) * P_raw (Ψ η z))
  have hΨ_cont : Continuous (Ψ η) := (hΨ_cd η hη_pos hη_lt₀).continuous
  have hPglob_cd : ContDiff ℝ smTop P_glob :=
    contDiff_cutoff_comp hO_isOpen hχΩ_cd hζδ_cd (hΨ_cd η hη_pos hη_lt₀) hPraw_cd
      (fun z hz => (hχΩ_ts hz).1) hζδ_in
  -- Collar image properties on `S_dom` and `S_eq`
  let S_dom : Set ℂ := {z ∈ Ω | Metric.infDist z (frontier Ω) < C_s * η}
  let S_eq : Set ℂ := {z ∈ Ω | Metric.infDist z (frontier Ω) = C_s * η}
  let T_im : Set ℂ := {z ∈ Ω | c_s * η ≤ Metric.infDist z (frontier Ω) ∧ Metric.infDist z (frontier Ω) < C_col' * η}
  have hS_open : IsOpen S_dom := hΩ.1.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
  have hTm : MeasurableSet T_im := hΩ.1.measurableSet.inter
    ((isClosed_le continuous_const (Metric.continuous_infDist_pt _)).measurableSet.inter
      (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const).measurableSet)
  have hΨ_avoids_ball : ∀ z ∈ S_dom, ∀ i : Fin D.N, 3 * δ / 2 ≤ ‖Ψ η z - D.zs i‖ := fun z hz i => by
    by_contra hlt; push Not at hlt
    refine collar_avoids_open hS_open hTm Metric.isOpen_ball hΨ_cont
      (Set.disjoint_left.mpr fun w hw hwb => ?_) (hΨ_lint η hη_pos hη_lt₀) z hz
      (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt)
    have htri := Metric.infDist_le_infDist_add_dist (x := D.zs i) (y := w) (s := frontier Ω)
    have hfr := hdfr i
    rw [Metric.mem_ball, dist_comm] at hwb
    linarith only [htri, hfr, hw.2.2, hwb, hCcη_lt, hδ_le_fr, hdfr_pos]
  have hΨ_in_O : ∀ z ∈ S_dom ∪ S_eq, Ψ η z ∈ O ∧ ∀ i : Fin D.N, δ < ‖Ψ η z - D.zs i‖ := fun z hz => by
    rcases hz with hzd | hze
    · have hgt : ∀ i : Fin D.N, δ < ‖Ψ η z - D.zs i‖ := fun i =>
        lt_of_lt_of_le (by linarith only [hδ_pos]) (hΨ_avoids_ball z hzd i)
      obtain ⟨hmem, hdist⟩ := hΨ_in η hη_pos hη_lt₀ z (subset_closure hzd.1)
      refine ⟨hKη_O ⟨⟨subset_closure hmem, by linarith only [hdist, mul_pos hcs_pos hη_pos]⟩, fun hm => ?_⟩, hgt⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm; rw [Metric.mem_ball, dist_eq_norm] at hi
      linarith only [hi, hgt i, hδ_pos]
    · have heq : Ψ η z = z := hΨ_id η hη_pos hη_lt₀ z hze.1 hze.2.ge
      have hgt : ∀ i : Fin D.N, δ < ‖Ψ η z - D.zs i‖ := fun i => by
        rw [heq]; have htri := Metric.infDist_le_infDist_add_dist (x := D.zs i) (y := z) (s := frontier Ω)
        rw [dist_comm, dist_eq_norm] at htri
        linarith only [htri, hdfr i, hze.2, hCsη_lt, hδ_le_fr, hdfr_pos]
      obtain ⟨hmem, hdist⟩ := hΨ_in η hη_pos hη_lt₀ z (subset_closure hze.1)
      refine ⟨hKη_O ⟨⟨subset_closure hmem, by linarith only [hdist, mul_pos hcs_pos hη_pos]⟩, fun hm => ?_⟩, hgt⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm; rw [Metric.mem_ball, dist_eq_norm] at hi
      linarith only [hi, hgt i, hδ_pos]
  have hPglob_bd : ∀ z ∈ Ω, ‖P_glob z‖ ≤ M_f := fun z hz => by
    have hχ1 : χ_Ω z = 1 := hχΩ_one z (subset_closure hz)
    dsimp [P_glob]; rw [hχ1]; simp only [Complex.ofReal_one, one_mul, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (hζδ_rg _).1]
    have hmem_W := hcl_W (subset_closure hz)
    rcases hmem_W.1 with hO | hB
    · rw [hPraw_norm (Ψ η z) hO]
      calc ζ_δ (Ψ η z) * f (Ψ η z) ≤ 1 * f (Ψ η z) := mul_le_mul_of_nonneg_right (hζδ_rg _).2 (norm_nonneg _)
        _ ≤ M_f := by rw [one_mul]; exact hf_hi _ (subset_closure (hΨ_in η hη_pos hη_lt₀ z (subset_closure hz)).1)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hB
      have h0 := hζδ_in i (Ψ η z) (by have := Metric.mem_ball.mp hi; rw [dist_eq_norm] at this; exact this.le)
      dsimp only at h0; dsimp only [ζ_δ]; rw [h0, zero_mul]; exact hMf_nn
  -- On `S_dom ∪ S_eq`, `P_glob =ᶠ P_raw ∘ Ψ η`
  have hPglob_ev_col : ∀ z ∈ S_dom ∪ S_eq, P_glob =ᶠ[nhds z] fun w => P_raw (Ψ η w) := fun z hz => by
    have h1 : ∀ᶠ w in nhds z, w ∈ Ω := hΩ.1.mem_nhds (hz.elim (fun h => h.1) (fun h => h.1))
    have h2 : ∀ᶠ w in nhds z, ∀ i : Fin D.N, δ < ‖Ψ η w - D.zs i‖ :=
      Filter.eventually_all.mpr fun i =>
        ((hΨ_cont.sub continuous_const).norm.continuousAt).eventually (Ioi_mem_nhds ((hΨ_in_O z hz).2 i))
    filter_upwards [h1, h2] with w hw1 hw2
    have hζ1 := hζδ_out (Ψ η w) (fun i => (hw2 i).le)
    dsimp only at hζ1; dsimp only [P_glob, ζ_δ]; rw [hχΩ_one w (subset_closure hw1), hζ1]; simp
  -- On `Ω \ (S_dom ∪ S_eq)`, `P_glob =ᶠ ζ_δ * P_raw`
  have hPglob_ev_int : ∀ z ∈ Ω \ (S_dom ∪ S_eq), P_glob =ᶠ[nhds z] fun w => (ζ_δ w : ℂ) * P_raw w := fun z hz => by
    have hgt : C_s * η < Metric.infDist z (frontier Ω) := by
      have hne : Metric.infDist z (frontier Ω) ≠ C_s * η := fun heq => hz.2 (Or.inr ⟨hz.1, heq⟩)
      have hge : C_s * η ≤ Metric.infDist z (frontier Ω) := by
        by_contra hlt; push Not at hlt; exact hz.2 (Or.inl ⟨hz.1, hlt⟩)
      exact lt_of_le_of_ne hge hne.symm
    have hnb : ∀ᶠ w in nhds z, w ∈ Ω ∧ C_s * η < Metric.infDist w (frontier Ω) :=
      Filter.inter_mem (hΩ.1.mem_nhds hz.1)
        ((isOpen_lt continuous_const (Metric.continuous_infDist_pt _)).mem_nhds hgt)
    filter_upwards [hnb] with w hw
    dsimp [P_glob]; rw [hχΩ_one w (subset_closure hw.1), hΨ_id η hη_pos hη_lt₀ w hw.1 hw.2.le]; simp
  -- Pointwise derivative bound for `P_raw` on `O_punc` and `P_raw ∘ Ψ η` on `S_dom ∪ S_eq`
  let derivX : (ℂ → ℂ) → ℂ → ℂ := fun g z => deriv (fun t : ℝ => g (z + (t : ℂ))) 0
  let derivY : (ℂ → ℂ) → ℂ → ℂ := fun g z => deriv (fun t : ℝ => g (z + Complex.I * (t : ℂ))) 0
  have hPraw_grad_le : ∀ w ∈ O,
      ‖derivX P_raw w‖ ^ 2 + ‖derivY P_raw w‖ ^ 2 ≤ g_dom w := by
    intro w hw
    have hw_en := hPraw_en w hw
    have hkf_nn : 0 ≤ D.k w * (dx f w ^ 2 + dy f w ^ 2) :=
      mul_nonneg (D.hk_pos w (subset_closure (hO_O hw).1)).le (by positivity)
    have hwY_nn : 0 ≤ wFun D w * (dx Y_sm w ^ 2 + dy Y_sm w ^ 2) :=
      mul_nonneg (inv_nonneg.mpr (mul_nonneg (D.hk_pos w (subset_closure (hO_O hw).1)).le (sq_nonneg _))) (by positivity)
    have hcov_sum : ‖covX (P_raw, A_new₁, A_new₂) w‖ ^ 2 + ‖covY (P_raw, A_new₁, A_new₂) w‖ ^ 2 ≤
        c_k⁻¹ * (k w * (dx f w ^ 2 + dy f w ^ 2) + wFun D w * (dx Y_sm w ^ 2 + dy Y_sm w ^ 2)) := by
      have h1 : c_k * (‖covX (P_raw, A_new₁, A_new₂) w‖ ^ 2 + ‖covY (P_raw, A_new₁, A_new₂) w‖ ^ 2) ≤
          D.k w * (‖covX (P_raw, A_new₁, A_new₂) w‖ ^ 2 + ‖covY (P_raw, A_new₁, A_new₂) w‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by rw [hDk]; exact hk_lo w (subset_closure (hO_O hw).1)) (by positivity)
      rw [hw_en, hDk] at h1
      have := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc_k_pos).le
      rwa [inv_mul_cancel_left₀ hc_k_pos.ne'] at this
    have hdx_le : ‖derivX P_raw w‖ ^ 2 ≤ 2 * ‖covX (P_raw, A_new₁, A_new₂) w‖ ^ 2 + 2 * M_f ^ 2 * A_new₁ w ^ 2 := by
      have heq : derivX P_raw w = covX (P_raw, A_new₁, A_new₂) w + Complex.I * (A_new₁ w : ℂ) * P_raw w := by
        dsimp [covX]; ring
      rw [heq]
      have htri : ‖covX (P_raw, A_new₁, A_new₂) w + Complex.I * (A_new₁ w : ℂ) * P_raw w‖ ≤
          ‖covX (P_raw, A_new₁, A_new₂) w‖ + M_f * |A_new₁ w| := by
        calc _ ≤ ‖covX (P_raw, A_new₁, A_new₂) w‖ + ‖Complex.I * (A_new₁ w : ℂ) * P_raw w‖ := norm_add_le _ _
          _ = ‖covX (P_raw, A_new₁, A_new₂) w‖ + |A_new₁ w| * f w := by
                simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, hPraw_norm w hw]
          _ ≤ _ := by nlinarith only [hf_hi w (subset_closure (hO_O hw).1), abs_nonneg (A_new₁ w)]
      have hsq : (‖covX (P_raw, A_new₁, A_new₂) w‖ + M_f * |A_new₁ w|) ^ 2 ≤
          2 * ‖covX (P_raw, A_new₁, A_new₂) w‖ ^ 2 + 2 * (M_f * |A_new₁ w|) ^ 2 := by
        nlinarith only [sq_nonneg (‖covX (P_raw, A_new₁, A_new₂) w‖ - M_f * |A_new₁ w|)]
      have hda : (M_f * |A_new₁ w|) ^ 2 = M_f ^ 2 * A_new₁ w ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith only [htri, norm_nonneg (covX (P_raw, A_new₁, A_new₂) w + Complex.I * (A_new₁ w : ℂ) * P_raw w),
        norm_nonneg (covX (P_raw, A_new₁, A_new₂) w), hMf_nn, abs_nonneg (A_new₁ w), hsq, hda]
    have hdy_le : ‖derivY P_raw w‖ ^ 2 ≤ 2 * ‖covY (P_raw, A_new₁, A_new₂) w‖ ^ 2 + 2 * M_f ^ 2 * A_new₂ w ^ 2 := by
      have heq : derivY P_raw w = covY (P_raw, A_new₁, A_new₂) w + Complex.I * (A_new₂ w : ℂ) * P_raw w := by
        dsimp [covY]; ring
      rw [heq]
      have htri : ‖covY (P_raw, A_new₁, A_new₂) w + Complex.I * (A_new₂ w : ℂ) * P_raw w‖ ≤
          ‖covY (P_raw, A_new₁, A_new₂) w‖ + M_f * |A_new₂ w| := by
        calc _ ≤ ‖covY (P_raw, A_new₁, A_new₂) w‖ + ‖Complex.I * (A_new₂ w : ℂ) * P_raw w‖ := norm_add_le _ _
          _ = ‖covY (P_raw, A_new₁, A_new₂) w‖ + |A_new₂ w| * f w := by
                simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, hPraw_norm w hw]
          _ ≤ _ := by nlinarith only [hf_hi w (subset_closure (hO_O hw).1), abs_nonneg (A_new₂ w)]
      have hsq : (‖covY (P_raw, A_new₁, A_new₂) w‖ + M_f * |A_new₂ w|) ^ 2 ≤
          2 * ‖covY (P_raw, A_new₁, A_new₂) w‖ ^ 2 + 2 * (M_f * |A_new₂ w|) ^ 2 := by
        nlinarith only [sq_nonneg (‖covY (P_raw, A_new₁, A_new₂) w‖ - M_f * |A_new₂ w|)]
      have hda : (M_f * |A_new₂ w|) ^ 2 = M_f ^ 2 * A_new₂ w ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith only [htri, norm_nonneg (covY (P_raw, A_new₁, A_new₂) w + Complex.I * (A_new₂ w : ℂ) * P_raw w),
        norm_nonneg (covY (P_raw, A_new₁, A_new₂) w), hMf_nn, abs_nonneg (A_new₂ w), hsq, hda]
    dsimp [g_dom]; rw [div_eq_mul_inv]; linarith only [hdx_le, hdy_le, hcov_sum]
  -- Pointwise chain-rule bound on `S_dom ∪ S_eq`
  have hcol_pt : ∀ z ∈ S_dom ∪ S_eq,
      k z * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) +
        s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 ≤
      M_k * 8 * C_Ψ ^ 2 * g_dom (Ψ η z) + 2 * M_k * M_f ^ 2 * (A_new₁ z ^ 2 + A_new₂ z ^ 2) + C_pot := fun z hz => by
    have hzΩ : z ∈ Ω := hz.elim (fun h => h.1) (fun h => h.1)
    exact dir2_col_pt_bound hΩ.1 hzΩ hO_isOpen (hΨ_in_O z hz).1 hPraw_cd (hΨ_cd η hη_pos hη_lt₀)
      hPglob_cd (hPglob_ev_col z hz) (hΨ_fd η hη_pos hη_lt₀ z (subset_closure hzΩ)) hCΨ_pos
      (hPraw_grad_le (Ψ η z) (hΨ_in_O z hz).1) (hPglob_bd z hzΩ) hMf_nn
      (hk_hi z (subset_closure hzΩ)) hMk_nn (hs_hi z (subset_closure hzΩ)) hMs_nn
      (hq_hi z (subset_closure hzΩ)) hMq_nn rfl
  -- Pointwise bound on `Ω \ (S_dom ∪ S_eq)`
  let U_δ : Set ℂ := U_ball δ
  have hUδ_m : MeasurableSet U_δ := (isOpen_iUnion fun _ => Metric.isOpen_ball).measurableSet.inter hΩ.1.measurableSet
  have hScol_m : MeasurableSet (S_dom ∪ S_eq) := hS_open.measurableSet.union
    (hΩ.1.measurableSet.inter (isClosed_eq (Metric.continuous_infDist_pt _) continuous_const).measurableSet)
  have hint_exact : ∀ z ∈ O_punc, z ∉ S_dom ∪ S_eq → z ∉ U_δ →
      k z * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) +
        s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 =
      k z * (dx f z ^ 2 + dy f z ^ 2) + wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2) +
        s z / 4 * (q z - f z ^ 2) ^ 2 := fun z hzO hzC hzU => by
    have hgt : ∀ i : Fin D.N, δ ≤ ‖z - D.zs i‖ := fun i => by
      by_contra hlt; push Not at hlt
      exact hzU ⟨Set.mem_iUnion.mpr ⟨i, by rw [Metric.mem_ball, dist_eq_norm]; exact hlt⟩, hzO.1⟩
    have hnot_eq : ∀ i : Fin D.N, δ / 4 < ‖z - D.zs i‖ := fun i => lt_of_lt_of_le (by linarith only [hδ_pos]) (hgt i)
    have hz_in_O : z ∈ O := by
      have hge : C_s * η ≤ Metric.infDist z (frontier Ω) := by
        by_contra hlt; push Not at hlt; exact hzC (Or.inl ⟨hzO.1, hlt⟩)
      have hd := (hΨ_in η hη_pos hη_lt₀ z (subset_closure hzO.1)).2
      rw [hΨ_id η hη_pos hη_lt₀ z hzO.1 hge] at hd
      exact hKη_O ⟨⟨subset_closure hzO.1, by linarith only [hd, mul_pos hcs_pos hη_pos]⟩, fun hm => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm; rw [Metric.mem_ball, dist_eq_norm] at hi
        linarith only [hi, hnot_eq i]⟩
    have hζ1 : ζ_δ z = 1 := hζδ_out z hgt
    have hζ_d0 : dx ζ_δ z = 0 ∧ dy ζ_δ z = 0 := by
      have hle : ∀ w : ℂ, ζ_δ w ≤ ζ_δ z := fun w => by rw [hζ1]; exact (hζδ_rg w).2
      have hmax : IsLocalMax ζ_δ z := Filter.Eventually.of_forall hle
      have hf0 : fderiv ℝ ζ_δ z = 0 := hmax.fderiv_eq_zero
      exact ⟨by rw [dx_eq_fderiv (hζδ_cd.differentiable smTop_ne_zero z), hf0]; simp,
        by rw [dy_eq_fderiv (hζδ_cd.differentiable smTop_ne_zero z), hf0]; simp⟩
    have hP_d := (hPraw_cd.contDiffAt (hO_isOpen.mem_nhds hz_in_O)).differentiableAt smTop_ne_zero
    have hζ_d := hζδ_cd.differentiable smTop_ne_zero z
    have hcx : covX (P_glob, A_new₁, A_new₂) z = covX (P_raw, A_new₁, A_new₂) z := by
      dsimp [covX]
      rw [deriv_x_eq_fderiv (hPglob_cd.differentiable smTop_ne_zero z),
          (hPglob_ev_int z ⟨hzO.1, hzC⟩).fderiv_eq, fderiv_ofReal_mul_apply hζ_d hP_d,
          show (fderiv ℝ ζ_δ z) 1 = dx ζ_δ z from (dx_eq_fderiv hζ_d).symm, hζ_d0.1,
          ← deriv_x_eq_fderiv hP_d, (hPglob_ev_int z ⟨hzO.1, hzC⟩).self_of_nhds]
      dsimp only [ζ_δ]; rw [show 1 - ∑ i, β (((z.re - (D.zs i).re) ^ 2 + (z.im - (D.zs i).im) ^ 2) / δ ^ 2) = 1 from hζ1]; simp
    have hcy : covY (P_glob, A_new₁, A_new₂) z = covY (P_raw, A_new₁, A_new₂) z := by
      dsimp [covY]
      rw [deriv_y_eq_fderiv (hPglob_cd.differentiable smTop_ne_zero z),
          (hPglob_ev_int z ⟨hzO.1, hzC⟩).fderiv_eq, fderiv_ofReal_mul_apply hζ_d hP_d,
          show (fderiv ℝ ζ_δ z) Complex.I = dy ζ_δ z from (dy_eq_fderiv hζ_d).symm, hζ_d0.2,
          ← deriv_y_eq_fderiv hP_d, (hPglob_ev_int z ⟨hzO.1, hzC⟩).self_of_nhds]
      dsimp only [ζ_δ]; rw [show 1 - ∑ i, β (((z.re - (D.zs i).re) ^ 2 + (z.im - (D.zs i).im) ^ 2) / δ ^ 2) = 1 from hζ1]; simp
    have hnm : ‖P_glob z‖ = f z := by
      rw [(hPglob_ev_int z ⟨hzO.1, hzC⟩).self_of_nhds]; dsimp only
      rw [hζ1, Complex.ofReal_one, one_mul, hPraw_norm z hz_in_O]
    rw [hcx, hcy, hnm, ← hDk, hPraw_en z hz_in_O, hDk]
  have hcut_pt : ∀ z ∈ O_punc, z ∉ S_dom ∪ S_eq → z ∈ U_δ →
      k z * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) +
        s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 ≤ f_cut z := fun z hzO hzC hzU => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzU.1
    have hni : ‖z - D.zs i‖ < δ := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hi
    by_cases hin : ‖z - D.zs i‖ < δ / 2
    · have hev0 : P_glob =ᶠ[nhds z] 0 := by
        filter_upwards [hPglob_ev_int z ⟨hzO.1, hzC⟩,
          (Metric.isOpen_ball (x := D.zs i) (ε := δ / 2)).mem_nhds (by rw [Metric.mem_ball, dist_eq_norm]; exact hin)]
          with w hw1 hw2
        have h0 := hζδ_in i w (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hw2).le)
        dsimp only at h0; rw [hw1]; dsimp only [ζ_δ]; rw [h0]; simp only [Complex.ofReal_zero, zero_mul]; rfl
      have hc0 : covX (P_glob, A_new₁, A_new₂) z = 0 ∧ covY (P_glob, A_new₁, A_new₂) z = 0 := by
        constructor <;> [dsimp [covX]; dsimp [covY]] <;>
          [rw [deriv_x_eq_fderiv (hPglob_cd.differentiable smTop_ne_zero z), hev0.fderiv_eq, hev0.self_of_nhds];
           rw [deriv_y_eq_fderiv (hPglob_cd.differentiable smTop_ne_zero z), hev0.fderiv_eq, hev0.self_of_nhds]] <;> simp
      have hpot0 : s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2 ≤ C_pot :=
        dir2_pot_bd (hs_hi z (subset_closure hzO.1)) (hq_hi z (subset_closure hzO.1))
          (hPglob_bd z hzO.1) hMs_nn hMf_nn rfl
      rw [hc0.1, hc0.2]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero, zero_add]
      have h1 : 0 ≤ 2 * (k z * (dx f z ^ 2 + dy f z ^ 2) + wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2)) := by
        have hw : 0 ≤ wFun D z := inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hzO.1)).le (sq_nonneg _))
        have := (hk_pos z (subset_closure hzO.1)).le; positivity
      have h2 : 0 ≤ 2 * M_k * (4 * M_β ^ 2 * D.c_hi ^ 2) := by positivity
      dsimp [f_cut]; linarith only [hpot0, h1, h2, sq_nonneg M_f]
    · push Not at hin
      have hz_in_O : z ∈ O := by
        have hge : C_s * η ≤ Metric.infDist z (frontier Ω) := by
          by_contra hlt; push Not at hlt; exact hzC (Or.inl ⟨hzO.1, hlt⟩)
        have hd := (hΨ_in η hη_pos hη_lt₀ z (subset_closure hzO.1)).2
        rw [hΨ_id η hη_pos hη_lt₀ z hzO.1 hge] at hd
        exact hKη_O ⟨⟨subset_closure hzO.1, by linarith only [hd, mul_pos hcs_pos hη_pos]⟩, fun hm => by
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm; rw [Metric.mem_ball, dist_eq_norm] at hj
          by_cases hji : j = i
          · subst hji; linarith only [hin, hj, hδ_pos]
          · have hgt := hδ_disj i j (Ne.symm hji) z hi; rw [dist_eq_norm] at hgt; linarith only [hgt, hj, hδ_pos]⟩
      have hP_near_hi : f z ≤ D.c_hi * δ := by
        have hmem_cb : z ∈ Metric.closedBall (D.zs i) D.r := Metric.mem_closedBall.mpr (by
          rw [dist_eq_norm]; linarith only [hni, hδ_le_r2, D.hr_pos])
        calc f z ≤ D.c_hi * ‖z - D.zs i‖ := (D.hP_near i z hmem_cb).2
          _ ≤ D.c_hi * δ := mul_le_mul_of_nonneg_left hni.le (le_trans D.hc_lo_pos.le D.hc_le)
      have hk_en := hPraw_en z hz_in_O; rw [hDk] at hk_en
      exact (dir2_cut_pt_bound (zs := D.zs i) hzO.1 hz_in_O hO_isOpen hPraw_cd hζδ_cd hPglob_cd
        (hPglob_ev_int z ⟨hzO.1, hzC⟩) (hPraw_norm z hz_in_O) hk_en (hζδ_rg z) (hζδ_grad i z hi)
        hδ_pos (le_trans D.hc_lo_pos.le D.hc_le) hP_near_hi (hk_pos z (subset_closure hzO.1))
        (hk_hi z (subset_closure hzO.1)) (hs_hi z (subset_closure hzO.1)) (hq_hi z (subset_closure hzO.1))
        (hPglob_bd z hzO.1) hMs_nn hMf_nn rfl).trans (by dsimp [f_cut, C_pot]; linarith only [sq_nonneg M_f])
  -- `L²` membership of `covX/covY (P_glob, A_new)` on `Ω`
  have hcov_l2_x : MemLp (fun z => ‖covX (P_glob, A_new₁, A_new₂) z‖) 2 (volume.restrict Ω) :=
    (dir2_cov_memLp hΩ hPglob_cd hAn1_l2 hPglob_bd 1).ae_eq (Filter.Eventually.of_forall fun z => by
      dsimp only [covX]
      rw [show (fun t : ℝ => P_glob (z + (t : ℂ) * 1)) = fun t : ℝ => P_glob (z + (t : ℂ)) from
        funext fun t => by rw [mul_one]])
  have hcov_l2_y : MemLp (fun z => ‖covY (P_glob, A_new₁, A_new₂) z‖) 2 (volume.restrict Ω) :=
    (dir2_cov_memLp hΩ hPglob_cd hAn2_l2 hPglob_bd Complex.I).ae_eq (Filter.Eventually.of_forall fun z => by
      dsimp only [covY]
      rw [show (fun t : ℝ => P_glob (z + (t : ℂ) * Complex.I)) = fun t : ℝ => P_glob (z + Complex.I * (t : ℂ)) from
        funext fun t => by rw [mul_comm]])
  -- Integrate the 3-piece energy bound: `Ω \ (S_dom ∪ S_eq ∪ U_δ)`, `U_δ \ (S_dom ∪ S_eq)`, `S_dom ∪ S_eq`
  let lhs_fn : ℂ → ℝ := fun z =>
    k z * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2) +
      s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2
  let rhs0_fn : ℂ → ℝ := fun z =>
    k z * (dx f z ^ 2 + dy f z ^ 2) + wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2) +
      s z / 4 * (q z - f z ^ 2) ^ 2
  have hi_lhs : IntegrableOn lhs_fn Ω volume := by
    have hcs := hcov_l2_x.integrable_sq.add hcov_l2_y.integrable_sq
    have hkc : IntegrableOn (fun z => k z * (‖covX (P_glob, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_glob, A_new₁, A_new₂) z‖ ^ 2)) Ω volume :=
      (hcs.const_mul M_k).mono' (hC.1.continuous.aestronglyMeasurable.mul hcs.aestronglyMeasurable)
        ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => by
          rw [Real.norm_of_nonneg (mul_nonneg (hk_pos z (subset_closure hz)).le (by positivity))]
          exact mul_le_mul_of_nonneg_right (hk_hi z (subset_closure hz)) (by positivity))
    have hpt : IntegrableOn (fun z => s z / 4 * (q z - ‖P_glob z‖ ^ 2) ^ 2) Ω volume :=
      (((hC.2.2.1.continuous.div_const 4).mul ((hC.2.2.2.1.continuous.sub (hPglob_cd.continuous.norm.pow 2)).pow 2)).continuousOn.integrableOn_compact hΩ.2.2.1).mono_set subset_closure
    exact hkc.add hpt
  have hi_rhs0 : IntegrableOn rhs0_fn Ω volume := (hi_kf.add hi_wY).add hi_pot_f
  have hS_sub_T : S_dom ⊆ T_all η := fun z hz => ⟨hz.1, lt_of_lt_of_le hz.2
    (mul_le_mul_of_nonneg_right ((by linarith only [hCs_pos] : C_s ≤ 2 * C_s).trans (le_max_right _ _)) hη_pos.le)⟩
  have hSeq_sub_T : S_eq ⊆ T_all η := fun z hz => ⟨hz.1, by
    rw [hz.2]; exact mul_lt_mul_of_pos_right (lt_of_lt_of_le (by linarith only [hCs_pos] : C_s < 2 * C_s) (le_max_right _ _)) hη_pos⟩
  have hTim_sub_T : T_im ⊆ T_all η := fun z hz => ⟨hz.1, lt_of_lt_of_le hz.2.2
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hη_pos.le)⟩
  have hrem_int : IntegrableOn (fun z => 2 * M_k * M_f ^ 2 * (A_new₁ z ^ 2 + A_new₂ z ^ 2) + (C_pot + 4 * M_f ^ 2)) Ω volume :=
    (hi_An.const_mul (2 * M_k * M_f ^ 2)).add (integrableOn_const (C := C_pot + 4 * M_f ^ 2)
      (hs := (lt_of_le_of_lt (measure_mono subset_closure) hΩ.2.2.1.measure_lt_top).ne))
  have hcol_int : (∫ z in S_dom ∪ S_eq, lhs_fn z) ≤ ∫ z in T_all η, g_col z :=
    dir2_col_int_bound (lhs_fn := lhs_fn) (g_dom := g_dom) (g_col := g_col)
      (rem_fn := fun z => 2 * M_k * M_f ^ 2 * (A_new₁ z ^ 2 + A_new₂ z ^ 2) + (C_pot + 4 * M_f ^ 2))
      hΩ.1.measurableSet hS_open
      (hΩ.1.measurableSet.inter (isClosed_eq (Metric.continuous_infDist_pt _) continuous_const).measurableSet)
      (hΩ.1.measurableSet.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const).measurableSet)
      (Set.disjoint_left.mpr fun _ h1 h2 => (ne_of_lt h1.2) h2.2)
      hS_sub_T hSeq_sub_T hTim_sub_T (fun _ hz => hz.1) hMk_nn hCcol_pos hi_lhs
      hrem_int hg_col_int
      (fun z hz => by
        have hzΩ : z ∈ Ω := hz.elim (fun h => h.1) (fun h => h.1)
        have := (hk_pos z (subset_closure hzΩ)).le
        have := (hC.2.2.2.2.2 z (subset_closure hzΩ)).2.2.1.le
        dsimp [lhs_fn]; positivity)
      (fun _ => add_nonneg (mul_nonneg (by positivity) (by positivity)) (add_nonneg hCpot_nn (by positivity))) hg_dom_nn hg_col_nn
      (fun _ => rfl)
      (fun z hz => (hΨ_in η hη_pos hη_lt₀ z (subset_closure hz.1)).1)
      (fun z hz => by have hp := hcol_pt z (Or.inl hz); dsimp [lhs_fn]; linarith only [hp, sq_nonneg M_f])
      (fun z hz => by
        have hp := hcol_pt z (Or.inr hz)
        rw [hΨ_id η hη_pos hη_lt₀ z hz.1 hz.2.ge] at hp
        dsimp [lhs_fn]; linarith only [hp, sq_nonneg M_f])
      (hΨ_lint η hη_pos hη_lt₀)
  have hBε_eq_def : (fun z => if z ∈ Ω \ Set.range D.zs then D.χ z * (Y_sm z + Hε z) else 0) = B_real := rfl
  have _ := hBε_eq_def
  have hP_en_bd : (1 / 2) * ∫ z in Ω, (lhs_fn z + D.χ z * Y_sm z ^ 2 +
      ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) ≤ C_const + Real.pi * ‖Y‖ ^ 2 + 2 * (τ / 3) := by
    have hsplit : (∫ z in Ω, lhs_fn z) ≤
        (∫ z in Ω, rhs0_fn z) + (∫ z in U_δ, f_cut z) + (∫ z in S_dom ∪ S_eq, lhs_fn z) := by
      have hU_eq : ∫ z in U_δ, f_cut z = ∫ z in Ω, U_δ.indicator f_cut z := by
        rw [setIntegral_indicator hUδ_m, Set.inter_eq_self_of_subset_right (show U_δ ⊆ Ω from fun _ hz => hz.2)]
      have hS_eq : ∫ z in S_dom ∪ S_eq, lhs_fn z = ∫ z in Ω, (S_dom ∪ S_eq).indicator lhs_fn z := by
        rw [setIntegral_indicator hScol_m, Set.inter_eq_self_of_subset_right (show S_dom ∪ S_eq ⊆ Ω from fun _ hz => hz.elim (fun h => h.1) (fun h => h.1))]
      rw [hU_eq, hS_eq]
      have hU_i : IntegrableOn (U_δ.indicator f_cut) Ω volume := hf_cut_int.indicator hUδ_m
      have hS_i : IntegrableOn ((S_dom ∪ S_eq).indicator lhs_fn) Ω volume := hi_lhs.indicator hScol_m
      have hru_i : IntegrableOn (fun z => rhs0_fn z + U_δ.indicator f_cut z) Ω volume := hi_rhs0.add hU_i
      have ha1 := MeasureTheory.integral_add hi_rhs0 hU_i
      have ha2 := MeasureTheory.integral_add hru_i hS_i
      rw [← ha1, ← ha2]
      refine integral_mono_ae hi_lhs (hru_i.add hS_i) (hae_O.mono fun z hz => ?_)
      have hr0_nn : 0 ≤ rhs0_fn z := by
        have hw : 0 ≤ wFun D z := inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz.1)).le (sq_nonneg _))
        have hk0 := (hk_pos z (subset_closure hz.1)).le
        have hs0 := (hC.2.2.2.2.2 z (subset_closure hz.1)).2.2.1.le
        exact add_nonneg (add_nonneg (mul_nonneg hk0 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (mul_nonneg hw (add_nonneg (sq_nonneg _) (sq_nonneg _))))
          (mul_nonneg (div_nonneg hs0 (by norm_num)) (sq_nonneg _))
      have hU_nn : 0 ≤ U_δ.indicator f_cut z := Set.indicator_nonneg (fun w (hw : w ∈ U_δ) => hf_cut_nn w hw.2) z
      have hS_nn : 0 ≤ (S_dom ∪ S_eq).indicator lhs_fn z := Set.indicator_nonneg (fun w (hw : w ∈ S_dom ∪ S_eq) => by
        have hwΩ : w ∈ Ω := hw.elim (fun h => h.1) (fun h => h.1)
        have hk0 := (hk_pos w (subset_closure hwΩ)).le
        have hs0 := (hC.2.2.2.2.2 w (subset_closure hwΩ)).2.2.1.le
        exact add_nonneg (mul_nonneg hk0 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (mul_nonneg (div_nonneg hs0 (by norm_num)) (sq_nonneg _))) z
      dsimp only
      by_cases hzs : z ∈ S_dom ∪ S_eq
      · rw [Set.indicator_of_mem hzs]; linarith only [hr0_nn, hU_nn]
      · by_cases hzu : z ∈ U_δ
        · rw [Set.indicator_of_mem hzu]
          have hc := hcut_pt z hz hzs hzu
          change lhs_fn z ≤ f_cut z at hc
          linarith only [hc, hr0_nn, hS_nn]
        · have hex := hint_exact z hz hzs hzu
          change lhs_fn z = rhs0_fn z at hex
          linarith only [hex, hU_nn, hS_nn]
    have hδ_le : ∫ z in U_δ, f_cut z ≤ 2 * (τ / 3) := (hδ₀ δ hδ_pos hδ_lt_δ₀).trans (by linarith only [hτ])
    have hη_le : ∫ z in T_all η, g_col z ≤ 2 * (τ / 3) := (hη₁ η hη_pos hη_lt₁).trans (by linarith only [hτ])
    have hl_a : IntegrableOn (fun z => lhs_fn z + D.χ z * Y_sm z ^ 2) Ω volume := hi_lhs.add hχY_int
    have hr_a : IntegrableOn (fun z => rhs0_fn z + D.χ z * Y_sm z ^ 2) Ω volume := hi_rhs0.add hχY_int
    have hl_eq : ∫ z in Ω, (lhs_fn z + D.χ z * Y_sm z ^ 2 + ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) =
        (∫ z in Ω, lhs_fn z) + (∫ z in Ω, D.χ z * Y_sm z ^ 2) +
          (∫ z in Ω, ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) := by
      rw [integral_add hl_a hi_const, integral_add hi_lhs hχY_int]
    have hr_eq : ∫ z in Ω, (k z * (dx f z ^ 2 + dy f z ^ 2) + wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2) +
        s z / 4 * (q z - f z ^ 2) ^ 2 + D.χ z * Y_sm z ^ 2 + ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) =
        (∫ z in Ω, rhs0_fn z) + (∫ z in Ω, D.χ z * Y_sm z ^ 2) +
          (∫ z in Ω, ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) := by
      rw [integral_add hr_a hi_const, integral_add hi_rhs0 hχY_int]
    rw [htarget_eq, hl_eq, hr_eq]; linarith only [hsplit, hcol_int, hδ_le, hη_le]
  -- Step 7e: Choose `α_k, α_b, τ_σ > 0` small enough for `τ_E = τ / 3` and assemble!
  obtain ⟨A₁, A₂, hok, hE_bd, hB_bd⟩ := dir2_choose_and_assemble (Y_sm := Y_sm) (A₀₁ := A₀₁) (A₀₂ := A₀₂)
    (A_new₁ := A_new₁) (A_new₂ := A_new₂) (P_glob := P_glob) (C_const := C_const)
    hΩ hε hτ hR_big hC hHε hHε_eq D hDk hDχ
    Y hY_ae hres_eq hae_O hY_sm_cd hY_sm_bd
    hcl_sub hA01_l2 hA02_l2 hPglob_cd hMk_nn hMa_nn hMf_nn hk_hi ha_hi hPglob_bd
    hcov_l2_x hcov_l2_y hχY_int hA0_moll hp_h (fun _ => rfl) (fun _ => rfl) hP_en_bd
  have hP_le_gen : ∀ M_P : ℝ, (∀ z ∈ closure Ω, ‖D.P z‖ ≤ M_P) → ∀ z ∈ Ω, ‖P_glob z‖ ≤ M_P :=
    fun M_P hMP z hz =>
      dir2_Pglob_le_gen (O := O) (D := D) (P_raw := P_raw) (P_glob := P_glob)
        (χ_Ω := χ_Ω) (ζ_δ := ζ_δ) (Ψ := Ψ η) (δ := δ) (M_P := M_P)
        hχΩ_one hζδ_rg
        (fun i w hw => by
          have h0 := hζδ_in i w hw; dsimp only at h0; dsimp only [ζ_δ]; exact h0)
        hPraw_norm (fun w hw => (hΨ_in η hη_pos hη_lt₀ w hw).1)
        (fun w hw => (hcl_W hw).1) hδ_pos (fun _ => rfl) hMP z hz
  have hP_diff : ∫ z in Ω, (‖P_glob z‖ - ‖D.P z‖) ^ 2 ≤ τ :=
    dir2_norm_diff_bound (U_δ := U_δ) (T_η := T_all η) (P_glob := P_glob)
      (f_cut := f_cut) (g_col := g_col) (M_f := M_f)
      hΩ hτ D hPglob_cd hPglob_bd hf_hi hMf_nn one_pos hUδ_m
      (fun _ hz => hz.2)
      hf_cut_int hf_cut_nn (fun z hz => by
        have hw : 0 ≤ wFun D z := inv_nonneg.mpr (mul_nonneg (D.hk_pos z (subset_closure hz)).le (sq_nonneg _))
        have hk0 := (hk_pos z (subset_closure hz)).le
        have h1 : 0 ≤ 2 * (k z * (dx f z ^ 2 + dy f z ^ 2) + wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2)) :=
          mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hk0 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
            (mul_nonneg hw (add_nonneg (sq_nonneg _) (sq_nonneg _))))
        have h2 : 0 ≤ 2 * M_k * (4 * M_β ^ 2 * D.c_hi ^ 2) + C_pot := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMk_nn) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg M_β)) (sq_nonneg D.c_hi))) hCpot_nn
        dsimp [f_cut]; linarith only [h1, h2])
      (hδ₀ δ hδ_pos hδ_lt_δ₀)
      (hΩ.1.measurableSet.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const).measurableSet)
      (fun _ hz => hz.1)
      hg_col_int hg_col_nn (fun z hz => by
        have h1 : 0 ≤ 2 * M_k * M_f ^ 2 * (A_new₁ z ^ 2 + A_new₂ z ^ 2) + C_pot := add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMk_nn) (sq_nonneg M_f)) (add_nonneg (sq_nonneg _) (sq_nonneg _))) hCpot_nn
        have h2 : 0 ≤ M_k * 8 * C_Ψ ^ 2 * (C_col + 1) * g_dom z :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hMk_nn (by norm_num)) (sq_nonneg C_Ψ)) (by linarith only [hCcol_pos])) (hg_dom_nn z hz)
        dsimp [g_col]; linarith only [h1, h2])
      (hη₁ η hη_pos hη_lt₁)
      (fun z hz hzu hzt => by
        have hdist : C_s * η ≤ Metric.infDist z (frontier Ω) := by
          by_contra hlt; push Not at hlt
          exact hzt ⟨hz, lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right
            ((by linarith only [hCs_pos] : C_s ≤ 2 * C_s).trans (le_max_right _ _)) hη_pos.le)⟩
        have hball : ∀ i : Fin D.N, δ ≤ ‖z - D.zs i‖ := fun i => by
          by_contra hlt; push Not at hlt
          exact hzu ⟨Set.mem_iUnion.mpr ⟨i, by rw [Metric.mem_ball, dist_eq_norm]; exact hlt⟩, hz⟩
        have hψ_id_z := hΨ_id η hη_pos hη_lt₀ z hz hdist
        have hζ1 := hζδ_out z hball
        dsimp only at hζ1
        have hmem_W := hcl_W (subset_closure hz)
        have hzO : z ∈ O := by
          rcases hmem_W.1 with hO | hB
          · rwa [hψ_id_z] at hO
          · rw [hψ_id_z] at hB
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hB
            rw [Metric.mem_ball, dist_eq_norm] at hi
            linarith only [hi, hball i, hδ_pos]
        dsimp [P_glob, ζ_δ]; rw [hχΩ_one z (subset_closure hz), hψ_id_z, hζ1]
        simp only [Complex.ofReal_one, one_mul]; exact hPraw_norm z hzO)
  exact ⟨P_glob, A₁, A₂, hok, hE_bd, hB_bd, hP_le_gen, hP_diff⟩

end IntProj
end GeoFreeBdy
