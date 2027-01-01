import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.BlockElim
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedX

open MeasureTheory Filter Topology

namespace GeoFreeBdy
namespace WeightedX

/-- Lower bound on `χ` over `closure Ω`. -/
lemma exists_chi_min {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) :
    ∃ χ_lo : ℝ, 0 < χ_lo ∧ ∀ z ∈ closure Ω, χ_lo ≤ D.χ z := by
  by_cases hne : (closure Ω).Nonempty
  · obtain ⟨zm, hzm_mem, hzm_min⟩ := hΩ.2.2.1.exists_isMinOn hne D.hχ_cd.continuous.continuousOn
    exact ⟨D.χ zm, D.hχ_pos zm hzm_mem, fun z hz => hzm_min hz⟩
  · exact ⟨1, one_pos, fun z hz => False.elim (hne ⟨z, hz⟩)⟩

/-- Upper bound on `k` over `closure Ω`. -/
lemma exists_k_max {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) :
    ∃ k_hi : ℝ, 0 < k_hi ∧ ∀ z ∈ closure Ω, D.k z ≤ k_hi := by
  by_cases hne : (closure Ω).Nonempty
  · obtain ⟨M0, hM0⟩ := hΩ.2.2.1.exists_bound_of_continuousOn D.hk_cd.continuous.continuousOn
    refine ⟨max M0 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun z hz => ?_⟩
    exact ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM0 z hz)).trans (le_max_left _ _)
  · exact ⟨1, one_pos, fun z hz => False.elim (hne ⟨z, hz⟩)⟩

/-- `wFun D z ≥ (k_hi * c_hi²)⁻¹ * ‖z - zs i‖⁻²` on `B(zs i, r) \ {zs i}`. -/
lemma wFun_lb_near {Ω : Set ℂ} (D : WeightData Ω) {k_hi : ℝ} (hk_hi : 0 < k_hi)
    (hk_bd : ∀ z ∈ closure Ω, D.k z ≤ k_hi) (i : Fin D.N) :
    ∀ z ∈ Ω, ‖z - D.zs i‖ ≤ D.r → z ≠ D.zs i →
      (k_hi * D.c_hi ^ 2)⁻¹ * (‖z - D.zs i‖ ^ 2)⁻¹ ≤ wFun D z := by
  intro z hz hle hne
  have hP := (D.hP_near i z (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))).2
  have hc_hi_pos : 0 < D.c_hi := lt_of_lt_of_le D.hc_lo_pos D.hc_le
  have hP_pos : 0 < ‖D.P z‖ :=
    lt_of_lt_of_le (mul_pos D.hc_lo_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
      (D.hP_near i z (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))).1
  have hden_pos : 0 < D.k z * ‖D.P z‖ ^ 2 := mul_pos (D.hk_pos z (subset_closure hz)) (sq_pos_of_pos hP_pos)
  have hden_le : D.k z * ‖D.P z‖ ^ 2 ≤ k_hi * D.c_hi ^ 2 * ‖z - D.zs i‖ ^ 2 := by
    have hP2 : ‖D.P z‖ ^ 2 ≤ (D.c_hi * ‖z - D.zs i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP 2
    have h := mul_le_mul (hk_bd z (subset_closure hz)) hP2 (sq_nonneg _) hk_hi.le
    linarith [show k_hi * (D.c_hi * ‖z - D.zs i‖) ^ 2 = k_hi * D.c_hi ^ 2 * ‖z - D.zs i‖ ^ 2 by ring]
  unfold wFun
  rw [← mul_inv]
  exact inv_anti₀ hden_pos hden_le

/-- `L¹(S)` norm of `comp0 f` bounded by `C * ‖f‖` for any measurable `S ⊆ Ω`. -/
lemma setIntegral_abs_comp0_le {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {χ_lo : ℝ} (hχ_lo : 0 < χ_lo) (hχ_bd : ∀ z ∈ closure Ω, χ_lo ≤ D.χ z)
    {S : Set ℂ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Ω)
    (f : HSpace D) :
    IntegrableOn (comp0 f) S ∧
      ∫ z in S, |comp0 f z| ≤ Real.sqrt (2 * Real.pi / χ_lo * (volume S).toReal) * ‖f‖ := by
  have hS_lt : volume S < ⊤ := (measure_mono (hS_sub.trans subset_closure)).trans_lt hΩ.2.2.1.measure_lt_top
  have hmeas_c : AEStronglyMeasurable (comp0 f) (volume.restrict S) := by
    have hm : AEStronglyMeasurable f (μtot D) := Lp.aestronglyMeasurable f
    have hm_map : AEStronglyMeasurable f ((μχ D).map (Prod.mk 0)) :=
      hm.mono_measure (Measure.le_add_right (Measure.le_add_right le_rfl))
    have hqmp_mk : QuasiMeasurePreserving (Prod.mk (0 : Fin 3) : ℂ → Fin 3 × ℂ) (μχ D) ((μχ D).map (Prod.mk 0)) :=
      ⟨(measurable_const.prodMk measurable_id).aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
    have hm0 : AEStronglyMeasurable (comp0 f) (μχ D) :=
      hm_map.comp_quasiMeasurePreserving hqmp_mk
    have hqmp : (volume.restrict S) ≪ μχ D := Measure.AbsolutelyContinuous.mk fun A hAm hA0 => by
      have hsub0 : μχ D (A ∩ S) = 0 := measure_mono_null Set.inter_subset_left hA0
      unfold μχ at hsub0
      rw [withDensity_apply _ (hAm.inter hS_meas), Measure.restrict_restrict (hAm.inter hS_meas),
        Set.inter_eq_self_of_subset_left (Set.inter_subset_right.trans hS_sub)] at hsub0
      have hpos_c : 0 < ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) := ENNReal.ofReal_pos.mpr (by positivity)
      have hle : ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * volume (A ∩ S) ≤
          ∫⁻ z in A ∩ S, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono' (hAm.inter hS_meas) fun z hz =>
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hχ_bd z (subset_closure (hS_sub hz.2))) (by positivity))
      have hmul0 : ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * volume (A ∩ S) = 0 :=
        le_antisymm (hle.trans_eq hsub0) bot_le
      have hv0 : volume (A ∩ S) = 0 := (mul_eq_zero.mp hmul0).resolve_left hpos_c.ne'
      rwa [Measure.restrict_apply hAm]
    exact hm0.mono_ac hqmp
  have hL2 : ∫⁻ z in S, ‖comp0 f z‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * Real.pi / χ_lo) * ENNReal.ofReal (‖f‖ ^ 2) := by
    have hl_tot : ∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂(μtot D) = ENNReal.ofReal (‖f‖ ^ 2) := by
      have hsq : ‖f‖ ^ 2 = ∫ p, (f p) ^ 2 ∂(μtot D) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        dsimp only
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [hsq, ofReal_integral_eq_lintegral_ofReal (Lp.memLp f |>.integrable_sq)
        (Filter.Eventually.of_forall fun p => sq_nonneg _)]
      congr 1; ext p
      rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hl_0 : ∫⁻ z, ‖comp0 f z‖ₑ ^ (2 : ℝ) ∂(μχ D) ≤ ∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂(μtot D) := by
      unfold μtot
      have h1 : ∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂((μχ D).map (Prod.mk 0)) ≤
          ∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂((μχ D).map (Prod.mk 0) + (μw D).map (Prod.mk 1) + (μw D).map (Prod.mk 2)) :=
        lintegral_mono' (Measure.le_add_right (Measure.le_add_right le_rfl)) le_rfl
      have h2 : ∫⁻ p, ‖f p‖ₑ ^ (2 : ℝ) ∂((μχ D).map (Prod.mk 0)) = ∫⁻ z, ‖comp0 f z‖ₑ ^ (2 : ℝ) ∂(μχ D) :=
        lintegral_map' ((Lp.aestronglyMeasurable f).mono_measure
          (Measure.le_add_right (Measure.le_add_right le_rfl)) |>.eNorm.pow_const 2)
          (measurable_const.prodMk measurable_id).aemeasurable
      rw [← h2]; exact h1
    have hlow : ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * ∫⁻ z in S, ‖comp0 f z‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ z, ‖comp0 f z‖ₑ ^ (2 : ℝ) ∂(μχ D) := by
      unfold μχ
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _
        (f := fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z))
        (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_χ D)))
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      calc ∫⁻ z in S, ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * ‖comp0 f z‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ z in S, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) * ‖comp0 f z‖ₑ ^ (2 : ℝ) :=
            setLIntegral_mono_ae' hS_meas (Filter.Eventually.of_forall fun z hz =>
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                (hχ_bd z (subset_closure (hS_sub hz))) (by positivity))) bot_le)
        _ ≤ ∫⁻ z in Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) * ‖comp0 f z‖ₑ ^ (2 : ℝ) :=
            lintegral_mono_set hS_sub
    have hmul_eq : ENNReal.ofReal (2 * Real.pi / χ_lo) * ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have : 2 * Real.pi / χ_lo * ((2 * Real.pi)⁻¹ * χ_lo) = 1 := by field_simp [Real.pi_pos.ne', hχ_lo.ne']
      rw [this, ENNReal.ofReal_one]
    calc ∫⁻ z in S, ‖comp0 f z‖ₑ ^ (2 : ℝ)
        = ENNReal.ofReal (2 * Real.pi / χ_lo) * (ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * ∫⁻ z in S, ‖comp0 f z‖ₑ ^ (2 : ℝ)) := by
          rw [← mul_assoc, hmul_eq, one_mul]
      _ ≤ ENNReal.ofReal (2 * Real.pi / χ_lo) * ENNReal.ofReal (‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hlow.trans (hl_0.trans_eq hl_tot)) bot_le
  -- Cauchy–Schwarz on `S`: `∫_S |comp0 f| ≤ √(|S|) * √(∫_S |comp0 f|²)`
  have hmem2 : MemLp (comp0 f) 2 (volume.restrict S) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas_c]
    simp only [ENNReal.toReal_ofNat]
    exact hL2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hint : IntegrableOn (comp0 f) S := by
    have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS_lt⟩
    exact hmem2.integrable one_le_two
  refine ⟨hint, ?_⟩
  have hsq_int : ∫ z in S, comp0 f z ^ 2 ≤ 2 * Real.pi / χ_lo * ‖f‖ ^ 2 := by
    have h1 : ENNReal.ofReal (∫ z in S, comp0 f z ^ 2) = ∫⁻ z in S, ‖comp0 f z‖ₑ ^ (2 : ℝ) := by
      have hof := ofReal_integral_eq_lintegral_ofReal hmem2.integrable_sq (Filter.Eventually.of_forall fun z => sq_nonneg (comp0 f z))
      rw [hof]
      congr 1; ext z
      rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [← ENNReal.ofReal_mul (by positivity)] at hL2
    rw [← h1] at hL2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hL2
  have hcs : (∫ z in S, |comp0 f z|) ^ 2 ≤ (volume S).toReal * ∫ z in S, comp0 f z ^ 2 := by
    set L := ∫ z in S, |comp0 f z|
    set J := ∫ z in S, comp0 f z ^ 2
    by_cases hSv : (volume S).toReal = 0
    · have hv0 : volume S = 0 := (ENNReal.toReal_eq_zero_iff _).mp hSv |>.resolve_right hS_lt.ne
      simp [L, hv0]
    · have hS_pos : 0 < (volume S).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hSv)
      have hquad : ∀ α : ℝ, 0 ≤ α ^ 2 * (volume S).toReal + 2 * α * L + J := fun α => by
        have h1 : IntegrableOn (fun _ : ℂ => α ^ 2) S := integrableOn_const (C := α ^ 2) (hs := hS_lt.ne)
        have h2 := hint.abs.const_mul (2 * α)
        have ha1 := MeasureTheory.integral_add h1 h2
        have ha2 := MeasureTheory.integral_add (h1.add h2) hmem2.integrable_sq
        have heq_a : ∫ _ in S, α ^ 2 = α ^ 2 * (volume S).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
        have heq_b : ∫ z in S, (2 * α * |comp0 f z|) = 2 * α * L := by rw [integral_const_mul]
        rw [show α ^ 2 * (volume S).toReal + 2 * α * L + J =
            ∫ z in S, ((α ^ 2 + 2 * α * |comp0 f z|) + comp0 f z ^ 2) by
          dsimp only [J]; rw [← heq_a, ← heq_b, ← ha1]; exact ha2.symm]
        refine setIntegral_nonneg hS_meas fun z _ => ?_
        have hsq : |comp0 f z| ^ 2 = comp0 f z ^ 2 := sq_abs _
        nlinarith [sq_nonneg (α + |comp0 f z|), hsq]
      have hd := hquad (-L / (volume S).toReal)
      have hsimp : (-L / (volume S).toReal) ^ 2 * (volume S).toReal + 2 * (-L / (volume S).toReal) * L + J =
          J - L ^ 2 / (volume S).toReal := by field_simp [hS_pos.ne']; ring
      rw [hsimp] at hd
      exact (div_le_iff₀' hS_pos).mp (by linarith)
  have hsq_le : (∫ z in S, |comp0 f z|) ^ 2 ≤ (2 * Real.pi / χ_lo * (volume S).toReal) * ‖f‖ ^ 2 := by
    calc (∫ z in S, |comp0 f z|) ^ 2 ≤ (volume S).toReal * ∫ z in S, comp0 f z ^ 2 := hcs
      _ ≤ (volume S).toReal * (2 * Real.pi / χ_lo * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hsq_int ENNReal.toReal_nonneg
      _ = (2 * Real.pi / χ_lo * (volume S).toReal) * ‖f‖ ^ 2 := by ring
  have h := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (setIntegral_nonneg hS_meas fun _ _ => abs_nonneg _),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h

/-- Boundedness of point evaluation `embedTest V ↦ V (D.zs i)` on `testSub hΩ D`. -/
lemma eval_test_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : ℂ → ℝ) (hV : IsTestFun D V),
      |V (D.zs i)| ≤ C * ‖embedTest hΩ D V hV‖ := by
  obtain ⟨χ_lo, hχ_lo, hχ_bd⟩ := exists_chi_min hΩ D
  obtain ⟨k_hi, hk_hi, hk_bd⟩ := exists_k_max hΩ D
  let S : Set ℂ := Metric.closedBall (D.zs i) D.r
  have hS_sub : S ⊆ Ω := D.hball_sub i
  have hS_pos : 0 < (volume S).toReal :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (D.zs i) D.hr_pos).ne' measure_closedBall_lt_top.ne
  have hk_hi_pos : 0 < k_hi * D.c_hi ^ 2 := by
    have : 0 < D.c_hi := lt_of_lt_of_le D.hc_lo_pos D.hc_le
    positivity
  let C1 : ℝ := 2 * Real.pi * D.r ^ 3 / ((volume S).toReal * Real.sqrt ((k_hi * D.c_hi ^ 2)⁻¹))
  let C2 : ℝ := (volume S).toReal⁻¹ * Real.sqrt (2 * Real.pi / χ_lo * (volume S).toReal)
  refine ⟨C1 + C2, add_nonneg (div_nonneg (by have := D.hr_pos; positivity) (mul_nonneg hS_pos.le (Real.sqrt_nonneg _)))
    (mul_nonneg (inv_nonneg.mpr hS_pos.le) (Real.sqrt_nonneg _)), fun V hV => ?_⟩
  have hpol := polar_trace_avg_bound_general hΩ D D.hr_pos (inv_pos.mpr hk_hi_pos)
    (wFun_lb_near D hk_hi hk_bd i) hV (hV.2.2.2 i) measurableSet_closedBall Set.Subset.rfl hS_pos
  have hcomp : ∀ᵐ z ∂(volume.restrict S), comp0 (embedTest hΩ D V hV) z = V z := by
    have hqmp : ∀ᵐ z ∂(μχ D), comp0 (embedTest hΩ D V hV) z = V z := by
      have hae : ∀ᵐ p ∂(μtot D), embedTest hΩ D V hV p = packGrad V p := (memLp_packGrad hΩ D hV).coeFn_toLp
      have hmap : ∀ᵐ p ∂((μχ D).map (Prod.mk 0)), embedTest hΩ D V hV p = packGrad V p :=
        ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) hae
      exact ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable hmap
    have hsub_ac : (volume.restrict S) ≪ μχ D := Measure.AbsolutelyContinuous.mk fun A hAm hA0 => by
      have hsub0 : μχ D (A ∩ S) = 0 := measure_mono_null Set.inter_subset_left hA0
      unfold μχ at hsub0
      rw [withDensity_apply _ (hAm.inter measurableSet_closedBall),
        Measure.restrict_restrict (hAm.inter measurableSet_closedBall),
        Set.inter_eq_self_of_subset_left (Set.inter_subset_right.trans hS_sub)] at hsub0
      have hle : ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * volume (A ∩ S) ≤
          ∫⁻ z in A ∩ S, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono' (hAm.inter measurableSet_closedBall) fun z hz =>
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hχ_bd z (subset_closure (hS_sub hz.2))) (by positivity))
      have hv0 := (mul_eq_zero.mp (le_antisymm (hle.trans_eq hsub0) bot_le)).resolve_left
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      rwa [Measure.restrict_apply hAm]
    exact hsub_ac hqmp
  have havg : |(volume S).toReal⁻¹ * ∫ z in S, V z| ≤ C2 * ‖embedTest hΩ D V hV‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
    have heq : ∫ z in S, V z = ∫ z in S, comp0 (embedTest hΩ D V hV) z :=
      integral_congr_ae (hcomp.mono fun z hz => hz.symm)
    rw [heq]
    have hL1 := (setIntegral_abs_comp0_le hΩ D hχ_lo hχ_bd measurableSet_closedBall hS_sub (embedTest hΩ D V hV)).2
    exact (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hL1) (inv_nonneg.mpr hS_pos.le)).trans_eq (by ring)
  calc |V (D.zs i)|
      = |(V (D.zs i) - (volume S).toReal⁻¹ * ∫ z in S, V z) + (volume S).toReal⁻¹ * ∫ z in S, V z| := by ring_nf
    _ ≤ |V (D.zs i) - (volume S).toReal⁻¹ * ∫ z in S, V z| + |(volume S).toReal⁻¹ * ∫ z in S, V z| := abs_add_le _ _
    _ ≤ C1 * ‖embedTest hΩ D V hV‖ + C2 * ‖embedTest hΩ D V hV‖ := add_le_add hpol havg
    _ = (C1 + C2) * ‖embedTest hΩ D V hV‖ := by ring

/-- Point-evaluation continuous linear functional `evalCLM i : XSub hΩ D →L[ℝ] ℝ`,
    uniquely extending `embedTest V ↦ V (D.zs i)` from `testSub hΩ D` to its closure `XSub hΩ D`. -/
noncomputable def evalCLM {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N) :
    XSub hΩ D →L[ℝ] ℝ :=
  let hbd := eval_test_bound hΩ D i
  let C := Classical.choose hbd
  let hC := Classical.choose_spec hbd
  -- Helper: any two test functions with the same embedding agree at `D.zs i`!
  have huniq : ∀ (V W : ℂ → ℝ) (hV : IsTestFun D V) (hW : IsTestFun D W),
      embedTest hΩ D V hV = embedTest hΩ D W hW → V (D.zs i) = W (D.zs i) := by
    intro V W hV hW heq
    have hdiff : IsTestFun D (fun z => V z - W z) :=
      ⟨hV.1.sub hW.1, hV.2.1.sub hW.2.1,
        (tsupport_sub _ _).trans (Set.union_subset hV.2.2.1 hW.2.2.1),
        fun j => by
          obtain ⟨r1, hr1, h1⟩ := hV.2.2.2 j
          obtain ⟨r2, hr2, h2⟩ := hW.2.2.2 j
          exact ⟨min r1 r2, lt_min hr1 hr2, fun z hz => by
            dsimp only
            rw [h1 z (Metric.ball_subset_ball (min_le_left _ _) hz),
                h2 z (Metric.ball_subset_ball (min_le_right _ _) hz)]⟩⟩
    have hsub_eq : embedTest hΩ D (fun z => V z - W z) hdiff = embedTest hΩ D V hV - embedTest hΩ D W hW := by
      apply Lp.ext
      filter_upwards [(memLp_packGrad hΩ D hdiff).coeFn_toLp,
        Lp.coeFn_sub (embedTest hΩ D V hV) (embedTest hΩ D W hW),
        (memLp_packGrad hΩ D hV).coeFn_toLp, (memLp_packGrad hΩ D hW).coeFn_toLp] with p hpd hps hpV hpW
      rw [show (embedTest hΩ D (fun z => V z - W z) hdiff) p = packGrad (fun z => V z - W z) p from hpd,
        hps, Pi.sub_apply,
        show (embedTest hΩ D V hV) p = packGrad V p from hpV,
        show (embedTest hΩ D W hW) p = packGrad W p from hpW]
      rcases p with ⟨k, z⟩; fin_cases k
      · rfl
      · simp only [packGrad]
        have hd1 := hV.1.differentiable smTop_ne_zero z
        have hd2 := hW.1.differentiable smTop_ne_zero z
        change dx (V - W) z = _
        rw [dx_eq_fderiv (hd1.sub hd2), (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv]
        simp [← dx_eq_fderiv hd1, ← dx_eq_fderiv hd2]
      · simp only [packGrad]
        have hd1 := hV.1.differentiable smTop_ne_zero z
        have hd2 := hW.1.differentiable smTop_ne_zero z
        change dy (V - W) z = _
        rw [dy_eq_fderiv (hd1.sub hd2), (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv]
        simp [← dy_eq_fderiv hd1, ← dy_eq_fderiv hd2]
    have h0 := hC.2 _ hdiff
    rw [hsub_eq, heq, sub_self, norm_zero, mul_zero] at h0
    linarith [abs_nonpos_iff.mp h0]
  have hadd_e : ∀ (V W : ℂ → ℝ) (hV : IsTestFun D V) (hW : IsTestFun D W) (hVW : IsTestFun D (fun z => V z + W z)),
      embedTest hΩ D (fun z => V z + W z) hVW = embedTest hΩ D V hV + embedTest hΩ D W hW := by
    intro V W hV hW hVW; apply Lp.ext
    filter_upwards [(memLp_packGrad hΩ D hVW).coeFn_toLp,
      Lp.coeFn_add (embedTest hΩ D V hV) (embedTest hΩ D W hW),
      (memLp_packGrad hΩ D hV).coeFn_toLp, (memLp_packGrad hΩ D hW).coeFn_toLp] with p hpvw hpa hpV hpW
    rw [show (embedTest hΩ D (fun z => V z + W z) hVW) p = packGrad (fun z => V z + W z) p from hpvw,
      hpa, Pi.add_apply,
      show (embedTest hΩ D V hV) p = packGrad V p from hpV,
      show (embedTest hΩ D W hW) p = packGrad W p from hpW]
    rcases p with ⟨k, z⟩; fin_cases k
    · rfl
    · simp only [packGrad]
      have hd1 := hV.1.differentiable smTop_ne_zero z
      have hd2 := hW.1.differentiable smTop_ne_zero z
      change dx (V + W) z = _
      rw [dx_eq_fderiv (hd1.add hd2), (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv]
      simp [← dx_eq_fderiv hd1, ← dx_eq_fderiv hd2]
    · simp only [packGrad]
      have hd1 := hV.1.differentiable smTop_ne_zero z
      have hd2 := hW.1.differentiable smTop_ne_zero z
      change dy (V + W) z = _
      rw [dy_eq_fderiv (hd1.add hd2), (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv]
      simp [← dy_eq_fderiv hd1, ← dy_eq_fderiv hd2]
  have hsmul_e : ∀ (c : ℝ) (V : ℂ → ℝ) (hV : IsTestFun D V) (hcV : IsTestFun D (fun z => c * V z)),
      embedTest hΩ D (fun z => c * V z) hcV = c • embedTest hΩ D V hV := by
    intro c V hV hcV; apply Lp.ext
    filter_upwards [(memLp_packGrad hΩ D hcV).coeFn_toLp,
      Lp.coeFn_smul c (embedTest hΩ D V hV),
      (memLp_packGrad hΩ D hV).coeFn_toLp] with p hpc hps hpV
    rw [show (embedTest hΩ D (fun z => c * V z) hcV) p = packGrad (fun z => c * V z) p from hpc,
      hps, Pi.smul_apply, smul_eq_mul,
      show (embedTest hΩ D V hV) p = packGrad V p from hpV]
    rcases p with ⟨k, z⟩; fin_cases k
    · rfl
    · simp only [packGrad]
      have hd1 := hV.1.differentiable smTop_ne_zero z
      rw [dx_eq_fderiv (hd1.const_mul c), (hd1.hasFDerivAt.const_mul c).fderiv]
      simp [← dx_eq_fderiv hd1, smul_eq_mul]
    · simp only [packGrad]
      have hd1 := hV.1.differentiable smTop_ne_zero z
      rw [dy_eq_fderiv (hd1.const_mul c), (hd1.hasFDerivAt.const_mul c).fderiv]
      simp [← dy_eq_fderiv hd1, smul_eq_mul]
  let f₀ : testSub hΩ D →ₗ[ℝ] ℝ :=
    { toFun := fun x => (Classical.choose x.2) (D.zs i)
      map_add' := fun x y => by
        let Vx := Classical.choose x.2; obtain ⟨hVx, hVxe⟩ := Classical.choose_spec x.2
        let Vy := Classical.choose y.2; obtain ⟨hVy, hVye⟩ := Classical.choose_spec y.2
        let Vxy := Classical.choose (x + y).2; obtain ⟨hVxy, hVxye⟩ := Classical.choose_spec (x + y).2
        have hsum_tf : IsTestFun D (fun z => Vx z + Vy z) :=
          ⟨hVx.1.add hVy.1, hVx.2.1.add hVy.2.1,
            (tsupport_add _ _).trans (Set.union_subset hVx.2.2.1 hVy.2.2.1),
            fun j => by
              obtain ⟨r1, hr1, h1⟩ := hVx.2.2.2 j
              obtain ⟨r2, hr2, h2⟩ := hVy.2.2.2 j
              exact ⟨min r1 r2, lt_min hr1 hr2, fun z hz => by
                change Classical.choose x.2 z + Classical.choose y.2 z =
                  Classical.choose x.2 (D.zs j) + Classical.choose y.2 (D.zs j)
                rw [h1 z (Metric.ball_subset_ball (min_le_left _ _) hz),
                    h2 z (Metric.ball_subset_ball (min_le_right _ _) hz)]⟩⟩
        have heq : embedTest hΩ D Vxy hVxy = embedTest hΩ D (fun z => Vx z + Vy z) hsum_tf := by
          rw [hadd_e Vx Vy hVx hVy hsum_tf, ← hVxe, ← hVye]; exact hVxye.symm
        exact huniq Vxy (fun z => Vx z + Vy z) hVxy hsum_tf heq
      map_smul' := fun c x => by
        let Vx := Classical.choose x.2; obtain ⟨hVx, hVxe⟩ := Classical.choose_spec x.2
        let Vcx := Classical.choose (c • x).2; obtain ⟨hVcx, hVcxe⟩ := Classical.choose_spec (c • x).2
        have hsc_tf : IsTestFun D (fun z => c * Vx z) :=
          ⟨contDiff_const.mul hVx.1, hVx.2.1.comp_left (mul_zero c),
            (closure_mono fun z hz => by
              change z ∈ Function.support Vx
              intro h0; exact hz (by simp [h0])).trans hVx.2.2.1,
            fun j => by
              obtain ⟨r1, hr1, h1⟩ := hVx.2.2.2 j
              exact ⟨r1, hr1, fun z hz => by
                change c * Classical.choose x.2 z = c * Classical.choose x.2 (D.zs j)
                rw [h1 z hz]⟩⟩
        have heq : embedTest hΩ D Vcx hVcx = embedTest hΩ D (fun z => c * Vx z) hsc_tf := by
          rw [hsmul_e c Vx hVx hsc_tf, ← hVxe]; exact hVcxe.symm
        simpa [smul_eq_mul] using huniq Vcx (fun z => c * Vx z) hVcx hsc_tf heq }
  let g₀ : testSub hΩ D →L[ℝ] ℝ := f₀.mkContinuous C fun x => by
    obtain ⟨hVx, hVxe⟩ := Classical.choose_spec x.2
    have h := hC.2 _ hVx
    rw [← hVxe] at h
    exact h
  let incl : testSub hΩ D →L[ℝ] XSub hΩ D :=
    (Submodule.inclusion (Submodule.le_topologicalClosure _)).mkContinuous 1 fun x => by
      change ‖x.1‖ ≤ 1 * ‖x.1‖; linarith
  have hdense : DenseRange incl := by
    intro ⟨y, hy⟩
    rw [Metric.mem_closure_range_iff]
    intro ε hε
    obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.mp hy ε hε
    exact ⟨⟨w, hw⟩, show dist y w < ε from hwd⟩
  have hiso : IsUniformInducing incl :=
    Isometry.isUniformInducing fun x y => by change edist x.1 y.1 = edist x.1 y.1; rfl
  g₀.extend incl

/-- Evaluation of `evalCLM` on an embedded test function recovers `V (D.zs i)`. -/
lemma evalCLM_embedTest {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N)
    {V : ℂ → ℝ} (hV : IsTestFun D V) :
    evalCLM hΩ D i ⟨embedTest hΩ D V hV, Submodule.le_topologicalClosure _ ⟨V, hV, rfl⟩⟩ = V (D.zs i) := by
  unfold evalCLM
  dsimp only
  let incl : testSub hΩ D →L[ℝ] XSub hΩ D :=
    (Submodule.inclusion (Submodule.le_topologicalClosure _)).mkContinuous 1 fun x => by
      change ‖x.1‖ ≤ 1 * ‖x.1‖; linarith
  have hdense : DenseRange incl := by
    intro ⟨y, hy⟩
    rw [Metric.mem_closure_range_iff]
    intro ε hε
    obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.mp hy ε hε
    exact ⟨⟨w, hw⟩, show dist y w < ε from hwd⟩
  have hiso : IsUniformInducing incl :=
    Isometry.isUniformInducing fun x y => by change edist x.1 y.1 = edist x.1 y.1; rfl
  let x₀ : testSub hΩ D := ⟨embedTest hΩ D V hV, ⟨V, hV, rfl⟩⟩
  have h2 : (Classical.choose x₀.2) (D.zs i) = V (D.zs i) := by
    obtain ⟨hW, hWe⟩ := Classical.choose_spec x₀.2
    let W := Classical.choose x₀.2
    have hdiff : IsTestFun D (fun z => W z - V z) :=
      ⟨hW.1.sub hV.1, hW.2.1.sub hV.2.1,
        (tsupport_sub _ _).trans (Set.union_subset hW.2.2.1 hV.2.2.1),
        fun j => by
          obtain ⟨r1, hr1, h1'⟩ := hW.2.2.2 j
          obtain ⟨r2, hr2, h2'⟩ := hV.2.2.2 j
          exact ⟨min r1 r2, lt_min hr1 hr2, fun z hz => by
            dsimp only [W]
            rw [h1' z (Metric.ball_subset_ball (min_le_left _ _) hz),
                h2' z (Metric.ball_subset_ball (min_le_right _ _) hz)]⟩⟩
    have hsub_eq : embedTest hΩ D (fun z => W z - V z) hdiff = embedTest hΩ D W hW - embedTest hΩ D V hV := by
      apply Lp.ext
      filter_upwards [(memLp_packGrad hΩ D hdiff).coeFn_toLp,
        Lp.coeFn_sub (embedTest hΩ D W hW) (embedTest hΩ D V hV),
        (memLp_packGrad hΩ D hW).coeFn_toLp, (memLp_packGrad hΩ D hV).coeFn_toLp] with p hpd hps hpW hpV
      rw [show (embedTest hΩ D (fun z => W z - V z) hdiff) p = packGrad (fun z => W z - V z) p from hpd,
        hps, Pi.sub_apply,
        show (embedTest hΩ D W hW) p = packGrad W p from hpW,
        show (embedTest hΩ D V hV) p = packGrad V p from hpV]
      rcases p with ⟨k, z⟩; fin_cases k
      · rfl
      · simp only [packGrad]
        have hd1 := hW.1.differentiable smTop_ne_zero z
        have hd2 := hV.1.differentiable smTop_ne_zero z
        change dx (W - V) z = dx W z - dx V z
        rw [dx_eq_fderiv (hd1.sub hd2), (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv]
        simp only [sub_apply]
        rw [← dx_eq_fderiv hd1, ← dx_eq_fderiv hd2]
      · simp only [packGrad]
        have hd1 := hW.1.differentiable smTop_ne_zero z
        have hd2 := hV.1.differentiable smTop_ne_zero z
        change dy (W - V) z = dy W z - dy V z
        rw [dy_eq_fderiv (hd1.sub hd2), (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv]
        simp only [sub_apply]
        rw [← dy_eq_fderiv hd1, ← dy_eq_fderiv hd2]
    obtain ⟨C, _, hC⟩ := eval_test_bound hΩ D i
    have h0 := hC _ hdiff
    rw [hsub_eq, hWe.symm, sub_self, norm_zero, mul_zero] at h0
    linarith [abs_nonpos_iff.mp h0]
  refine (ContinuousLinearMap.extend_eq (𝕜 := ℝ) (𝕜₂ := ℝ) (F := ℝ) (e := incl) _ hdense hiso x₀).trans h2

/-- Existence of a bump test function equal to `1` at `D.zs i` and `0` at all `D.zs j` (`j ≠ i`). -/
lemma exists_delta_testFun {Ω : Set ℂ} (D : WeightData Ω) (i : Fin D.N) :
    ∃ (φ : ℂ → ℝ) (_hφ : IsTestFun D φ),
      (∀ j : Fin D.N, φ (D.zs j) = if j = i then 1 else 0) ∧
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∀ z, z ∉ Metric.closedBall (D.zs i) (D.r / 2) → φ z = 0) := by
  let b : ContDiffBump (D.zs i) := ⟨D.r / 4, D.r / 2, by linarith [D.hr_pos], by linarith [D.hr_pos]⟩
  have hb_cd : ContDiff ℝ smTop b := b.contDiff (n := (⊤ : ℕ∞))
  have hts : tsupport (b : ℂ → ℝ) ⊆ Metric.closedBall (D.zs i) (D.r / 2) :=
    closure_minimal (fun z hz => by
      by_contra hnot
      exact hz (b.zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall, b] using hnot))))
      Metric.isClosed_closedBall
  have hloc : ∀ j : Fin D.N, ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Metric.ball (D.zs j) ρ, b z = b (D.zs j) := fun j => by
    by_cases hji : j = i
    · subst hji
      exact ⟨D.r / 4, by linarith [D.hr_pos], fun z hz => by
        rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz),
            b.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [b]; linarith [D.hr_pos]))]⟩
    · refine ⟨D.r / 2, by linarith [D.hr_pos], fun z hz => ?_⟩
      have hsep := D.hsep j i hji
      have hge_z : b.rOut ≤ dist z (D.zs i) := by
        have htri := dist_triangle (D.zs j) z (D.zs i)
        rw [dist_comm (D.zs j) z] at htri
        have hz_lt := Metric.mem_ball.mp hz
        change D.r / 2 ≤ dist z (D.zs i); linarith [hsep, hz_lt, D.hr_pos]
      have hge_j : b.rOut ≤ dist (D.zs j) (D.zs i) := by
        change D.r / 2 ≤ dist (D.zs j) (D.zs i); linarith [D.hsep j i hji, D.hr_pos]
      rw [b.zero_of_le_dist hge_z, b.zero_of_le_dist hge_j]
  have hφ_tf : IsTestFun D b :=
    ⟨hb_cd, b.hasCompactSupport,
      hts.trans ((Metric.closedBall_subset_closedBall (by linarith [D.hr_pos])).trans (D.hball_sub i)), hloc⟩
  refine ⟨b, hφ_tf, fun j => ?_, fun z => ⟨b.nonneg, b.le_one⟩, fun z hz =>
    b.zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall, b] using hz))⟩
  split_ifs with hji
  · subst hji; exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [b]; linarith [D.hr_pos]))
  · exact b.zero_of_le_dist (by change D.r / 2 ≤ dist (D.zs j) (D.zs i); linarith [D.hsep j i hji, D.hr_pos])

/-- Riesz representer `Gvec i ∈ XSub hΩ D` of `evalCLM hΩ D i`. -/
noncomputable def Gvec {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N) : XSub hΩ D :=
  (InnerProductSpace.toDual ℝ (XSub hΩ D)).symm (evalCLM hΩ D i)

lemma inner_Gvec {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N) (W : XSub hΩ D) :
    @inner ℝ (XSub hΩ D) _ (Gvec hΩ D i) W = evalCLM hΩ D i W := by
  unfold Gvec
  exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := W) (y := evalCLM hΩ D i)

/-- Gram matrix `Gmat i j = ⟪Gvec i, Gvec j⟫_X = evalCLM i (Gvec j)`. -/
noncomputable def Gmat {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) : Matrix (Fin D.N) (Fin D.N) ℝ :=
  fun i j => @inner ℝ (XSub hΩ D) _ (Gvec hΩ D i) (Gvec hΩ D j)

lemma Gmat_posDef {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) :
    (Gmat hΩ D).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; dsimp [Gmat]; exact real_inner_comm (Gvec hΩ D i) (Gvec hΩ D j), fun v hv => ?_⟩
  · have hquad : star v ⬝ᵥ (Gmat hΩ D).mulVec v = ‖∑ i : Fin D.N, v i • Gvec hΩ D i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, Gmat]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hc : @inner ℝ (XSub hΩ D) _ (v i • Gvec hΩ D i) (v j • Gvec hΩ D j) =
          v i * (v j * @inner ℝ (XSub hΩ D) _ (Gvec hΩ D i) (Gvec hΩ D j)) := by
        change @inner ℝ (HSpace D) _ (v i • (Gvec hΩ D i).1) (v j • (Gvec hΩ D j).1) =
          v i * (v j * @inner ℝ (HSpace D) _ (Gvec hΩ D i).1 (Gvec hΩ D j).1)
        rw [real_inner_smul_left, real_inner_smul_right]
      rw [hc]; ring
    rw [hquad]
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 => hv ?_)
    funext j
    obtain ⟨φ, hφ, hφ_d, _, _⟩ := exists_delta_testFun D j
    have heq := congrArg (fun x : XSub hΩ D => @inner ℝ (XSub hΩ D) _ x
      ⟨embedTest hΩ D φ hφ, Submodule.le_topologicalClosure _ ⟨φ, hφ, rfl⟩⟩) h0
    rw [sum_inner, inner_zero_left] at heq
    have hsum_e : ∑ i : Fin D.N, @inner ℝ (XSub hΩ D) _ (v i • Gvec hΩ D i)
        ⟨embedTest hΩ D φ hφ, Submodule.le_topologicalClosure _ ⟨φ, hφ, rfl⟩⟩ = v j := by
      calc ∑ i : Fin D.N, @inner ℝ (XSub hΩ D) _ (v i • Gvec hΩ D i)
              ⟨embedTest hΩ D φ hφ, Submodule.le_topologicalClosure _ ⟨φ, hφ, rfl⟩⟩
          = ∑ i : Fin D.N, v i * (if j = i then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hc : @inner ℝ (XSub hΩ D) _ (v i • Gvec hΩ D i)
                ⟨embedTest hΩ D φ hφ, Submodule.le_topologicalClosure _ ⟨φ, hφ, rfl⟩⟩ =
                v i * @inner ℝ (XSub hΩ D) _ (Gvec hΩ D i)
                  ⟨embedTest hΩ D φ hφ, Submodule.le_topologicalClosure _ ⟨φ, hφ, rfl⟩⟩ := by
              change @inner ℝ (HSpace D) _ (v i • (Gvec hΩ D i).1) (embedTest hΩ D φ hφ) =
                v i * @inner ℝ (HSpace D) _ (Gvec hΩ D i).1 (embedTest hΩ D φ hφ)
              exact real_inner_smul_left _ _ _
            rw [hc, inner_Gvec, evalCLM_embedTest, hφ_d]; simp [eq_comm]
        _ = v j := by simp
    exact hsum_e.symm.trans heq

/-- Capacitance / Dirichlet-to-Neumann matrix `Lmat = Gmat⁻¹`. -/
noncomputable def Lmat {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) : Matrix (Fin D.N) (Fin D.N) ℝ :=
  (Gmat hΩ D)⁻¹

lemma Lmat_mul_Gmat {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) :
    Lmat hΩ D * Gmat hΩ D = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (Gmat_posDef hΩ D).det_pos.ne')

lemma Gmat_mul_Lmat {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) :
    Gmat hΩ D * Lmat hΩ D = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Gmat_posDef hΩ D).det_pos.ne')

lemma Lmat_posDef {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) :
    (Lmat hΩ D).PosDef :=
  (Gmat_posDef hΩ D).inv

/-- Nodal basis functions `Vvec i = ∑ j, Lmat i j • Gvec j ∈ XSub hΩ D` satisfying `Vvec i (zs k) = δ_{ik}`. -/
noncomputable def Vvec {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N) : XSub hΩ D :=
  ∑ j : Fin D.N, Lmat hΩ D i j • Gvec hΩ D j

lemma inner_Vvec {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N) (W : XSub hΩ D) :
    @inner ℝ (XSub hΩ D) _ (Vvec hΩ D i) W = ∑ j : Fin D.N, Lmat hΩ D i j * evalCLM hΩ D j W := by
  unfold Vvec
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : @inner ℝ (XSub hΩ D) _ ((Lmat hΩ D i j : ℝ) • Gvec hΩ D j) W =
      Lmat hΩ D i j * @inner ℝ (XSub hΩ D) _ (Gvec hΩ D j) W := by
    change @inner ℝ (HSpace D) _ ((Lmat hΩ D i j : ℝ) • (Gvec hΩ D j).1) W.1 =
      Lmat hΩ D i j * @inner ℝ (HSpace D) _ (Gvec hΩ D j).1 W.1
    exact real_inner_smul_left _ _ _
  rw [hc, inner_Gvec]

lemma evalCLM_Vvec {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i k : Fin D.N) :
    evalCLM hΩ D k (Vvec hΩ D i) = if i = k then 1 else 0 := by
  rw [← inner_Gvec, real_inner_comm, inner_Vvec]
  have h := congrFun (congrFun (Lmat_mul_Gmat hΩ D) i) k
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact (inner_Gvec hΩ D j (Gvec hΩ D k)).symm

lemma inner_Vvec_Vvec {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i j : Fin D.N) :
    @inner ℝ (XSub hΩ D) _ (Vvec hΩ D i) (Vvec hΩ D j) = Lmat hΩ D i j := by
  rw [inner_Vvec]
  simp only [evalCLM_Vvec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Variational optimality of `Vvec i`: unique minimizer of `‖W‖²` among `W ∈ X` with `W(z_k) = δ_{ik}`. -/
lemma Vvec_norm_le {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N)
    {W : XSub hΩ D} (hW : ∀ k : Fin D.N, evalCLM hΩ D k W = if i = k then 1 else 0) :
    ‖Vvec hΩ D i‖ ≤ ‖W‖ ∧
      ‖W - Vvec hΩ D i‖ ^ 2 = ‖W‖ ^ 2 - ‖Vvec hΩ D i‖ ^ 2 := by
  have horth : @inner ℝ (XSub hΩ D) _ (Vvec hΩ D i) (W - Vvec hΩ D i) = 0 := by
    rw [inner_Vvec]
    simp [map_sub, hW, evalCLM_Vvec]
  have hpyth : ‖W‖ ^ 2 = ‖Vvec hΩ D i‖ ^ 2 + ‖W - Vvec hΩ D i‖ ^ 2 := by
    have h1 : W = Vvec hΩ D i + (W - Vvec hΩ D i) := by abel
    conv_lhs => rw [h1]
    rw [norm_add_sq_real, horth]; ring
  exact ⟨by nlinarith [norm_nonneg (Vvec hΩ D i), norm_nonneg W, sq_nonneg ‖W - Vvec hΩ D i‖],
    by linarith⟩

private noncomputable def avgCLM_aux {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {S : Set ℂ} (hS_meas : MeasurableSet S) (hS_Ω : S ⊆ Ω) (hS_pos : 0 < (volume S).toReal)
    {χ_lo : ℝ} (hχ_lo : 0 < χ_lo) (hχ_bd : ∀ z ∈ closure Ω, χ_lo ≤ D.χ z)
    (hq_ac : (volume.restrict S) ≪ μχ D) : XSub hΩ D →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => (volume S).toReal⁻¹ * ∫ z in S, comp0 g.1 z
      map_add' := fun g h => by
        have hae : ∀ᵐ z ∂(volume.restrict S), comp0 (g + h).1 z = comp0 g.1 z + comp0 h.1 z :=
          hq_ac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
            (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (Lp.coeFn_add g.1 h.1)))
        rw [integral_congr_ae hae,
          MeasureTheory.integral_add (setIntegral_abs_comp0_le hΩ D hχ_lo hχ_bd hS_meas hS_Ω g.1).1
            (setIntegral_abs_comp0_le hΩ D hχ_lo hχ_bd hS_meas hS_Ω h.1).1, mul_add]
      map_smul' := fun c g => by
        have hae : ∀ᵐ z ∂(volume.restrict S), comp0 (c • g).1 z = c * comp0 g.1 z :=
          hq_ac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
            (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (Lp.coeFn_smul c g.1)))
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [integral_congr_ae hae, integral_const_mul]; ring }
    ((volume S).toReal⁻¹ * Real.sqrt (2 * Real.pi / χ_lo * (volume S).toReal))
    fun g => by
      change |(volume S).toReal⁻¹ * ∫ z in S, comp0 g.1 z| ≤ _
      rw [abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
      exact (mul_le_mul_of_nonneg_left
        (abs_integral_le_integral_abs.trans (setIntegral_abs_comp0_le hΩ D hχ_lo hχ_bd hS_meas hS_Ω g.1).2)
        (inv_nonneg.mpr hS_pos.le)).trans_eq (by change _ = _ * ‖g.1‖; ring)

private lemma volume_restrict_ac_much {Ω : Set ℂ} (D : WeightData Ω)
    {S : Set ℂ} (hS_meas : MeasurableSet S) (hS_Ω : S ⊆ Ω)
    {χ_lo : ℝ} (hχ_lo : 0 < χ_lo) (hχ_bd : ∀ z ∈ closure Ω, χ_lo ≤ D.χ z) :
    (volume.restrict S) ≪ μχ D :=
  Measure.AbsolutelyContinuous.mk fun A hAm hA0 => by
    have hsub0 : μχ D (A ∩ S) = 0 := measure_mono_null Set.inter_subset_left hA0
    unfold μχ at hsub0
    rw [withDensity_apply _ (hAm.inter hS_meas), Measure.restrict_restrict (hAm.inter hS_meas),
      Set.inter_eq_self_of_subset_left (Set.inter_subset_right.trans hS_Ω)] at hsub0
    have hle : ENNReal.ofReal ((2 * Real.pi)⁻¹ * χ_lo) * volume (A ∩ S) ≤
        ∫⁻ z in A ∩ S, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' (hAm.inter hS_meas) fun z hz =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hχ_bd z (subset_closure (hS_Ω hz.2))) (by positivity))
    have hv0 := (mul_eq_zero.mp (le_antisymm (hle.trans_eq hsub0) bot_le)).resolve_left
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rwa [Measure.restrict_apply hAm]

private lemma comp0_embedTest_ae {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {S : Set ℂ} (hq_ac : (volume.restrict S) ≪ μχ D)
    {V : ℂ → ℝ} (hV : IsTestFun D V) :
    comp0 (embedTest hΩ D V hV) =ᵐ[volume.restrict S] V :=
  hq_ac (ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable
    (ae_mono (Measure.le_add_right (Measure.le_add_right le_rfl)) (memLp_packGrad hΩ D hV).coeFn_toLp))

private lemma trace_avg_bound_X_core {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N)
    {R : ℝ} (hR : 0 < R) (hR_le : R ≤ D.r)
    {S : Set ℂ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Metric.closedBall (D.zs i) R)
    (hS_pos : 0 < (volume S).toReal)
    {k_hi : ℝ} (hk_hi : 0 < k_hi) (hk_bd : ∀ z ∈ closure Ω, D.k z ≤ k_hi)
    (ev : XSub hΩ D →L[ℝ] ℝ)
    (hev_test : ∀ {V : ℂ → ℝ} (hV : IsTestFun D V),
      ev ⟨embedTest hΩ D V hV, Submodule.le_topologicalClosure _ ⟨V, hV, rfl⟩⟩ = V (D.zs i))
    (f : XSub hΩ D) :
    |ev f - (volume S).toReal⁻¹ * ∫ z in S, comp0 f.1 z| ≤
      (2 * Real.pi * R ^ 3 / ((volume S).toReal * Real.sqrt ((k_hi * D.c_hi ^ 2)⁻¹))) * ‖f‖ := by
  obtain ⟨χ_lo, hχ_lo, hχ_bd⟩ := exists_chi_min hΩ D
  have hS_Ω : S ⊆ Ω := hS_sub.trans ((Metric.closedBall_subset_closedBall hR_le).trans (D.hball_sub i))
  have hq_ac := volume_restrict_ac_much D hS_meas hS_Ω hχ_lo hχ_bd
  let avgCLM : XSub hΩ D →L[ℝ] ℝ := avgCLM_aux hΩ D hS_meas hS_Ω hS_pos hχ_lo hχ_bd hq_ac
  let diffCLM : XSub hΩ D →L[ℝ] ℝ := ev - avgCLM
  let C_pol : ℝ := 2 * Real.pi * R ^ 3 / ((volume S).toReal * Real.sqrt ((k_hi * D.c_hi ^ 2)⁻¹))
  have hclosed : IsClosed {g : XSub hΩ D | |diffCLM g| ≤ C_pol * ‖g‖} :=
    isClosed_le diffCLM.continuous.abs (continuous_const.mul continuous_norm)
  have hdense : f ∈ closure {g : XSub hΩ D | g.1 ∈ testSub hΩ D} := by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.mp f.2 ε hε
    exact ⟨⟨w, Submodule.le_topologicalClosure _ hw⟩, hw, hwd⟩
  have hsub : {g : XSub hΩ D | g.1 ∈ testSub hΩ D} ⊆ {g : XSub hΩ D | |diffCLM g| ≤ C_pol * ‖g‖} := by
    rintro g ⟨V, hV, hVg⟩
    change |diffCLM g| ≤ C_pol * ‖g‖
    have hg_eq : g = ⟨embedTest hΩ D V hV, Submodule.le_topologicalClosure _ ⟨V, hV, rfl⟩⟩ := Subtype.ext hVg
    rw [hg_eq, sub_apply, hev_test hV]
    change |V (D.zs i) - (volume S).toReal⁻¹ * ∫ z in S, comp0 (embedTest hΩ D V hV) z| ≤
      C_pol * ‖embedTest hΩ D V hV‖
    rw [integral_congr_ae (comp0_embedTest_ae hΩ D hq_ac hV)]
    have hk_hi_pos : 0 < k_hi * D.c_hi ^ 2 :=
      mul_pos hk_hi (sq_pos_of_pos (lt_of_lt_of_le D.hc_lo_pos D.hc_le))
    exact polar_trace_avg_bound_general hΩ D hR (inv_pos.mpr hk_hi_pos)
      (fun z hz hle hne => wFun_lb_near D hk_hi hk_bd i z hz (hle.trans hR_le) hne)
      hV (hV.2.2.2 i) hS_meas hS_sub hS_pos
  have hres : |diffCLM f| ≤ C_pol * ‖f‖ :=
    closure_minimal (s := {g : XSub hΩ D | g.1 ∈ testSub hΩ D}) hsub hclosed hdense
  rwa [sub_apply] at hres

/-- Trace-average estimate extended to all `f ∈ XSub hΩ D` around any center `D.zs i`. -/
lemma trace_avg_bound_X {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) (i : Fin D.N)
    {R : ℝ} (hR : 0 < R) (hR_le : R ≤ D.r)
    {S : Set ℂ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Metric.closedBall (D.zs i) R)
    (hS_pos : 0 < (volume S).toReal)
    {k_hi : ℝ} (hk_hi : 0 < k_hi) (hk_bd : ∀ z ∈ closure Ω, D.k z ≤ k_hi)
    (f : XSub hΩ D) :
    |evalCLM hΩ D i f - (volume S).toReal⁻¹ * ∫ z in S, comp0 f.1 z| ≤
      (2 * Real.pi * R ^ 3 / ((volume S).toReal * Real.sqrt ((k_hi * D.c_hi ^ 2)⁻¹))) * ‖f‖ :=
  trace_avg_bound_X_core hΩ D i hR hR_le hS_meas hS_sub hS_pos hk_hi hk_bd
    (evalCLM hΩ D i) (fun hV => evalCLM_embedTest hΩ D i hV) f

end WeightedX
end GeoFreeBdy
