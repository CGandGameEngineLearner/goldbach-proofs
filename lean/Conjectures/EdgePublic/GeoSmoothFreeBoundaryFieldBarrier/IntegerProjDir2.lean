import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRow
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridCohomology
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridPotentialBuild
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorRegLinear
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorRegGL
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjSub
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjCollar
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace IntProj

open WeightedX GridCohom IntReg

/-! ### Helper: local `L²` restriction and weak-gradient pairing for elements of `XSub` -/

private lemma qmp_comp {Ω : Set ℂ} {D : WeightData Ω} (i : Fin 3) {μ : Measure ℂ}
    (hle : μ.map (Prod.mk i) ≤ μtot D) :
    QuasiMeasurePreserving (Prod.mk i) μ (μtot D) :=
  ⟨measurable_prodMk_left.aemeasurable, hle.absolutelyContinuous⟩

private lemma comp_le_μtot {Ω : Set ℂ} {D : WeightData Ω} (i : Fin 3) :
    (match i with | 0 => μχ D | 1 => μw D | 2 => μw D).map (Prod.mk i) ≤ μtot D := by
  fin_cases i
  · exact (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)
  · exact (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
  · exact Measure.le_add_left le_rfl

private lemma density_measure_ge_smul_ball {Ω : Set ℂ} {z₀ : ℂ} {r₀ c_lo : ℝ}
    {ρ : ℂ → ℝ} (hball_Ω : Metric.ball z₀ r₀ ⊆ Ω)
    (hρlb : ∀ z ∈ Metric.ball z₀ r₀, c_lo ≤ ρ z) :
    ENNReal.ofReal ((2 * Real.pi)⁻¹ * c_lo) • volume.restrict (Metric.ball z₀ r₀) ≤
      (volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z)) :=
  Measure.le_intro fun s hs _ => by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs,
        withDensity_apply _ hs, ← setLIntegral_const]
    calc ∫⁻ _z in s ∩ Metric.ball z₀ r₀, ENNReal.ofReal ((2 * Real.pi)⁻¹ * c_lo)
        ≤ ∫⁻ z in s ∩ Metric.ball z₀ r₀, ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z) :=
          setLIntegral_mono' (hs.inter Metric.isOpen_ball.measurableSet) fun z hz =>
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hρlb z hz.2) (by positivity))
      _ ≤ ∫⁻ z in s, ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z) ∂(volume.restrict Ω) := by
          rw [Measure.restrict_restrict hs]
          exact lintegral_mono_set fun z hz => ⟨hz.1, hball_Ω hz.2⟩

private lemma memLp_comp_of_le {Ω : Set ℂ} {D : WeightData Ω} (i : Fin 3) {μ : Measure ℂ}
    (hle : μ.map (Prod.mk i) ≤ μtot D) (f : HSpace D) :
    MemLp (fun z => f (i, z)) 2 μ := by
  have hm : Measurable (Prod.mk i : ℂ → Fin 3 × ℂ) := measurable_prodMk_left
  have h1 : Integrable (fun p : Fin 3 × ℂ => ‖f p‖ ^ 2) (μtot D) :=
    (memLp_two_iff_integrable_sq (Lp.memLp f).aestronglyMeasurable.norm).mp (Lp.memLp f).norm
  have h2 : Integrable (fun z => ‖f (i, z)‖ ^ 2) μ := (h1.mono_measure hle).comp_measurable hm
  have hasm : AEStronglyMeasurable (fun z => f (i, z)) μ :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving ⟨hm.aemeasurable, hle.absolutelyContinuous⟩
  exact (memLp_norm_iff hasm).mp ((memLp_two_iff_integrable_sq hasm.norm).mpr h2)

private lemma memLp_ball_of_HSpace {Ω : Set ℂ} {D : WeightData Ω} {z₀ : ℂ} {r₀ c_lo : ℝ}
    (hc_lo : 0 < c_lo) (hball_Ω : Metric.ball z₀ r₀ ⊆ Ω)
    {ρ : ℂ → ℝ} (_hρm : Measurable ρ) (hρlb : ∀ z ∈ Metric.ball z₀ r₀, c_lo ≤ ρ z)
    (i : Fin 3)
    (hle : ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z))).map (Prod.mk i) ≤ μtot D)
    (f : HSpace D) :
    MemLp (fun z => f (i, z)) 2 (volume.restrict (Metric.ball z₀ r₀)) := by
  have hmem_μ : MemLp (fun z => f (i, z)) 2 ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z))) :=
    memLp_comp_of_le i hle f
  have hsm := hmem_μ.mono_measure (density_measure_ge_smul_ball hball_Ω hρlb)
  unfold MemLp at hsm ⊢
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) hc_lo)).ne'] at hsm
  have hfac_ne : (ENNReal.ofReal ((2 * Real.pi)⁻¹ * c_lo)) ^ (1 / (2 : ENNReal)).toReal ≠ 0 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) hc_lo)) ENNReal.ofReal_ne_top).ne'
  exact (ENNReal.mul_lt_top_iff.mp hsm).elim (fun h => h.2)
    (fun h => h.elim (fun h0 => absurd h0 hfac_ne)
      (fun h0 => by rw [h0]; exact ENNReal.zero_lt_top))

private lemma l2_ball_le_HSpace {Ω : Set ℂ} {D : WeightData Ω} {z₀ : ℂ} {r₀ c_lo : ℝ}
    (hc_lo : 0 < c_lo) (hball_Ω : Metric.ball z₀ r₀ ⊆ Ω)
    {ρ : ℂ → ℝ} (hρm : Measurable ρ) (hρlb : ∀ z ∈ Metric.ball z₀ r₀, c_lo ≤ ρ z)
    (i : Fin 3)
    (hμ_eq : (volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z)) =
      match i with | 0 => μχ D | 1 => μw D | 2 => μw D)
    (f : HSpace D) :
    (∫ z in Metric.ball z₀ r₀, f (i, z) ^ 2) ≤ (2 * Real.pi / c_lo) * ‖f‖ ^ 2 := by
  let μ := (volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z))
  have hle : μ.map (Prod.mk i) ≤ μtot D := by
    change Measure.map (Prod.mk i) ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z))) ≤ μtot D
    rw [hμ_eq]; exact comp_le_μtot i
  have hf_int : Integrable (fun z => f (i, z) ^ 2) μ := (memLp_comp_of_le i hle f).integrable_sq
  have hf_int_Ω := (integrable_withDensity_iff_integrable_smul₀'
    (ENNReal.measurable_ofReal.comp (measurable_const.mul hρm)).aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf_int
  have h1 : (2 * Real.pi)⁻¹ * c_lo * ∫ z in Metric.ball z₀ r₀, f (i, z) ^ 2 ≤ ∫ z, f (i, z) ^ 2 ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul (hρm.const_mul _ |>.ennreal_ofReal)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    have hball_int := hf_int_Ω.mono_measure (Measure.restrict_mono hball_Ω le_rfl)
    have hball_lo_int : Integrable (fun z => (2 * Real.pi)⁻¹ * c_lo * f (i, z) ^ 2) (volume.restrict (Metric.ball z₀ r₀)) :=
      (memLp_ball_of_HSpace hc_lo hball_Ω hρm hρlb i hle f).integrable_sq.const_mul ((2 * Real.pi)⁻¹ * c_lo)
    have hsub : ∫ z in Metric.ball z₀ r₀, (2 * Real.pi)⁻¹ * c_lo * f (i, z) ^ 2 ≤
        ∫ z in Metric.ball z₀ r₀, (ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z)).toReal • f (i, z) ^ 2 :=
      setIntegral_mono_on hball_lo_int hball_int Metric.isOpen_ball.measurableSet fun z hz => by
        rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hc_lo.le.trans (hρlb z hz)))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hρlb z hz) (by positivity)) (sq_nonneg _)
    exact hsub.trans (setIntegral_mono_set hf_int_Ω
      (Filter.Eventually.of_forall fun z => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (Filter.Eventually.of_forall hball_Ω))
  have h2 : ∫ z, f (i, z) ^ 2 ∂μ ≤ ‖f‖ ^ 2 := by
    change ∫ z, f (i, z) ^ 2 ∂((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z))) ≤ ‖f‖ ^ 2
    rw [hμ_eq, ← real_inner_self_eq_norm_sq, inner_HSpace_eq_sum]
    have h0 := integral_nonneg (μ := μχ D) fun z => mul_self_nonneg (comp0 f z)
    have h1' := integral_nonneg (μ := μw D) fun z => mul_self_nonneg (comp1 f z)
    have h2' := integral_nonneg (μ := μw D) fun z => mul_self_nonneg (comp2 f z)
    fin_cases i
    · have : ∫ z, f (0, z) ^ 2 ∂μχ D = ∫ z, comp0 f z * comp0 f z ∂μχ D :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp [comp0]; ring)
      change ∫ z, f (0, z) ^ 2 ∂μχ D ≤ _; linarith only [this, h1', h2']
    · have : ∫ z, f (1, z) ^ 2 ∂μw D = ∫ z, comp1 f z * comp1 f z ∂μw D :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp [comp1]; ring)
      change ∫ z, f (1, z) ^ 2 ∂μw D ≤ _; linarith only [this, h0, h2']
    · have : ∫ z, f (2, z) ^ 2 ∂μw D = ∫ z, comp2 f z * comp2 f z ∂μw D :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp [comp2]; ring)
      change ∫ z, f (2, z) ^ 2 ∂μw D ≤ _; linarith only [this, h0, h1']
  have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hc_lo).le
  have hfac : 2 * Real.pi / c_lo * ((2 * Real.pi)⁻¹ * c_lo) = 1 := by field_simp [Real.pi_ne_zero, hc_lo.ne']
  calc ∫ z in Metric.ball z₀ r₀, f (i, z) ^ 2
      = (2 * Real.pi / c_lo * ((2 * Real.pi)⁻¹ * c_lo)) * ∫ z in Metric.ball z₀ r₀, f (i, z) ^ 2 := by rw [hfac, one_mul]
    _ ≤ 2 * Real.pi / c_lo * ‖f‖ ^ 2 := by linarith

private lemma cont_integral_ball_HSpace {Ω : Set ℂ} {D : WeightData Ω} {z₀ : ℂ} {r₀ c_lo : ℝ}
    (hc_lo : 0 < c_lo) (hball_Ω : Metric.ball z₀ r₀ ⊆ Ω)
    {ρ : ℂ → ℝ} (hρm : Measurable ρ) (hρlb : ∀ z ∈ Metric.ball z₀ r₀, c_lo ≤ ρ z)
    (i : Fin 3)
    (hμ_eq : (volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z)) =
      match i with | 0 => μχ D | 1 => μw D | 2 => μw D)
    {ψ : ℂ → ℝ} (hψ : Continuous ψ) :
    Continuous (fun f : HSpace D => ∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z) := by
  let μ := (volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z))
  have hle : μ.map (Prod.mk i) ≤ μtot D := by
    change Measure.map (Prod.mk i) ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z))) ≤ μtot D
    rw [hμ_eq]; exact comp_le_μtot i
  have hvol_lt : volume (Metric.ball z₀ r₀) < ⊤ := measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
  obtain ⟨Mψ, hMψ⟩ := (isCompact_closedBall z₀ r₀).exists_bound_of_continuousOn hψ.continuousOn
  have hψ_l2 : MemLp ψ 2 (volume.restrict (Metric.ball z₀ r₀)) :=
    MemLp.of_bound hψ.aestronglyMeasurable (max Mψ 0)
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz =>
        (hMψ z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
  have hq_vol : QuasiMeasurePreserving (Prod.mk i) (volume.restrict (Metric.ball z₀ r₀)) (μtot D) :=
    ⟨measurable_prodMk_left.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => by
      rw [Measure.map_apply measurable_prodMk_left hs]
      have hpre_m : MeasurableSet (Prod.mk i ⁻¹' s) := measurable_prodMk_left hs
      have h1 := density_measure_ge_smul_ball hball_Ω hρlb (Prod.mk i ⁻¹' s)
      have h2 := hle s
      rw [Measure.map_apply measurable_prodMk_left hs] at h2
      have h3 : ENNReal.ofReal ((2 * Real.pi)⁻¹ * c_lo) * (volume.restrict (Metric.ball z₀ r₀)) (Prod.mk i ⁻¹' s) = 0 :=
        le_antisymm (by simpa [smul_apply, smul_eq_mul] using h1.trans (h2.trans_eq h0)) bot_le
      exact (mul_eq_zero.mp h3).resolve_left (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) hc_lo)).ne'⟩
  let Cψ : ℝ := max Mψ 0 * Real.sqrt ((volume (Metric.ball z₀ r₀)).toReal) * Real.sqrt (2 * Real.pi / c_lo)
  have hbd : ∀ f : HSpace D, |∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z| ≤ Cψ * ‖f‖ := fun f => by
    have hf_l2 := memLp_ball_of_HSpace hc_lo hball_Ω hρm hρlb i hle f
    have hcs : |∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z| ≤
        Real.sqrt (∫ z in Metric.ball z₀ r₀, f (i, z) ^ 2) *
        Real.sqrt (∫ z in Metric.ball z₀ r₀, ψ z ^ 2) := by
      have hi_f : Integrable (fun z => f (i, z) ^ 2) (volume.restrict (Metric.ball z₀ r₀)) := hf_l2.integrable_sq
      have hi_ψ : Integrable (fun z => ψ z ^ 2) (volume.restrict (Metric.ball z₀ r₀)) := hψ_l2.integrable_sq
      have hi_mul : Integrable (fun z => f (i, z) * ψ z) (volume.restrict (Metric.ball z₀ r₀)) := hf_l2.integrable_mul hψ_l2
      set A := ∫ z in Metric.ball z₀ r₀, f (i, z) ^ 2
      set B := ∫ z in Metric.ball z₀ r₀, ψ z ^ 2
      have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
      have hB_nn : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
      have hq : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * (∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z) * t + B := fun t => by
        have : ∫ z in Metric.ball z₀ r₀, (t * f (i, z) + ψ z) ^ 2 =
            A * t ^ 2 + 2 * (∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z) * t + B := by
          have heq : (fun z => (t * f (i, z) + ψ z) ^ 2) =
              fun z => (t ^ 2 * f (i, z) ^ 2 + 2 * t * (f (i, z) * ψ z)) + ψ z ^ 2 := funext fun _ => by ring
          have h1 : Integrable (fun z => t ^ 2 * f (i, z) ^ 2) (volume.restrict (Metric.ball z₀ r₀)) := hi_f.const_mul (t ^ 2)
          have h2 : Integrable (fun z => 2 * t * (f (i, z) * ψ z)) (volume.restrict (Metric.ball z₀ r₀)) := hi_mul.const_mul (2 * t)
          have h12 : Integrable (fun z => t ^ 2 * f (i, z) ^ 2 + 2 * t * (f (i, z) * ψ z)) (volume.restrict (Metric.ball z₀ r₀)) := h1.add h2
          rw [heq, integral_add h12 hi_ψ, integral_add h1 h2, integral_const_mul, integral_const_mul]; ring
        rw [← this]; exact integral_nonneg fun _ => sq_nonneg _
      have hdisc : (∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z) ^ 2 ≤ A * B := by
        by_cases hA0 : A = 0
        · have hf0 : ∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z = 0 := by
            by_contra hne
            have hq0 := hq (-(B + 1) / (2 * ∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z))
            rw [hA0] at hq0
            have hcalc : 0 * (-(B + 1) / (2 * ∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z)) ^ 2 +
                2 * (∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z) *
                  (-(B + 1) / (2 * ∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z)) + B = -1 := by
              field_simp [hne]; ring
            linarith only [hq0, hcalc]
          simp [hf0, hA0]
        · have hAp : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          have := hq (-(∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z) / A)
          have hcalc : A * (-(∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z) / A) ^ 2 +
              2 * (∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z) * (-(∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z) / A) + B =
              B - (∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z) ^ 2 / A := by field_simp [hAp.ne']; ring
          rw [hcalc] at this
          have := (div_le_iff₀ hAp).mp (by linarith only [this] : (∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z) ^ 2 / A ≤ B)
          linarith only [this]
      rw [← Real.sqrt_mul hA_nn, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hdisc
    have hψ_sq : ∫ z in Metric.ball z₀ r₀, ψ z ^ 2 ≤ (max Mψ 0) ^ 2 * (volume (Metric.ball z₀ r₀)).toReal := by
      have h1 := setIntegral_mono_on hψ_l2.integrable_sq (integrableOn_const (C := (max Mψ 0) ^ 2) (hs := hvol_lt.ne))
        Metric.isOpen_ball.measurableSet fun z hz => by
          have hb : ‖ψ z‖ ≤ max Mψ 0 := (hMψ z (Metric.ball_subset_closedBall hz)).trans (le_max_left Mψ 0)
          rw [Real.norm_eq_abs] at hb
          nlinarith only [sq_abs (ψ z), hb, abs_nonneg (ψ z), le_max_right Mψ 0]
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      simpa [Measure.real] using h1
    calc |∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z|
        ≤ Real.sqrt (∫ z in Metric.ball z₀ r₀, f (i, z) ^ 2) *
          Real.sqrt (∫ z in Metric.ball z₀ r₀, ψ z ^ 2) := hcs
      _ ≤ Real.sqrt (2 * Real.pi / c_lo * ‖f‖ ^ 2) *
          Real.sqrt ((max Mψ 0) ^ 2 * (volume (Metric.ball z₀ r₀)).toReal) :=
            mul_le_mul (Real.sqrt_le_sqrt (l2_ball_le_HSpace hc_lo hball_Ω hρm hρlb i hμ_eq f))
              (Real.sqrt_le_sqrt hψ_sq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Cψ * ‖f‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq (norm_nonneg f), Real.sqrt_sq (le_max_right Mψ 0)]
          dsimp [Cψ]; ring
  let L : HSpace D →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z
      map_add' := fun f g => by
        have hfi : Integrable (fun z => f (i, z) * ψ z) (volume.restrict (Metric.ball z₀ r₀)) :=
          (memLp_ball_of_HSpace hc_lo hball_Ω hρm hρlb i hle f).integrable_mul hψ_l2
        have hgi : Integrable (fun z => g (i, z) * ψ z) (volume.restrict (Metric.ball z₀ r₀)) :=
          (memLp_ball_of_HSpace hc_lo hball_Ω hρm hρlb i hle g).integrable_mul hψ_l2
        have heq : (fun z => (f + g) (i, z) * ψ z) =ᵐ[volume.restrict (Metric.ball z₀ r₀)]
            fun z => f (i, z) * ψ z + g (i, z) * ψ z :=
          (hq_vol.ae (Lp.coeFn_add f g)).mono fun z hz => by
            dsimp only [Pi.add_apply] at hz ⊢; rw [hz, add_mul]
        rw [integral_congr_ae heq, integral_add hfi hgi]
      map_smul' := fun r f => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have heq : (fun z => (r • f) (i, z) * ψ z) =ᵐ[volume.restrict (Metric.ball z₀ r₀)]
            fun z => r * (f (i, z) * ψ z) :=
          (hq_vol.ae (Lp.coeFn_smul r f)).mono fun z hz => by
            dsimp only [Pi.smul_apply, smul_eq_mul] at hz ⊢; rw [hz, mul_assoc]
        rw [integral_congr_ae heq, integral_const_mul] }
  exact (L.mkContinuous Cψ fun f => by
    change |∫ z in Metric.ball z₀ r₀, f (i, z) * ψ z| ≤ Cψ * ‖f‖; exact hbd f).continuous

/-! ### Step 1: Interior `C^∞` representative `Y_sm` of the discrete minimizer `Y` on `Ω \ range D.zs` -/

lemma dir2_smooth_Y_rep {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {Hε : ℂ → ℝ} (hHε : ContDiff ℝ smTop Hε)
    {hε : ℝ} (hhε : 0 ≤ hε)
    (d : Fin D.N → ℤ) (uH : XSub hΩ D)
    (huH : ∀ V : XSub hΩ D, @inner ℝ (XSub hΩ D) _ uH V = ∫ z, Hε z * comp0 V.1 z ∂μχ D)
    (hY_bd : ∀ᵐ z ∂μχ D, |comp0 (((∑ i, (d i : ℝ) • Gvec hΩ D i) - uH).1) z| ≤ hε) :
    let Y : XSub hΩ D := (∑ i, (d i : ℝ) • Gvec hΩ D i) - uH
    let O_punc : Set ℂ := Ω \ Set.range D.zs
    ∃ Y_sm : ℂ → ℝ,
      ContDiffOn ℝ smTop Y_sm O_punc ∧
      Y_sm =ᵐ[volume.restrict O_punc] comp0 Y.1 ∧
      dx Y_sm =ᵐ[volume.restrict O_punc] comp1 Y.1 ∧
      dy Y_sm =ᵐ[volume.restrict O_punc] comp2 Y.1 ∧
      (∀ z ∈ O_punc, |Y_sm z| ≤ hε) ∧
      (∀ z ∈ O_punc,
        dx (fun u => wFun D u * dx Y_sm u) z + dy (fun u => wFun D u * dy Y_sm u) z =
          D.χ z * (Y_sm z + Hε z)) := by
  intro Y O_punc
  have hO_open : IsOpen O_punc := hΩ.1.sdiff (Set.finite_range D.zs).isClosed
  have hzero_range : volume (Set.range D.zs) = 0 := (Set.finite_range D.zs).measure_zero volume
  have hP_ne : ∀ z ∈ O_punc, D.P z ≠ 0 := fun z ⟨hzΩ, hznz⟩ => by
    by_cases hfar : ∀ i, D.r ≤ dist z (D.zs i)
    · exact norm_pos_iff.mp (lt_of_lt_of_le D.hc_f_pos (D.hP_far z (subset_closure hzΩ) hfar))
    · push Not at hfar; obtain ⟨i, hi⟩ := hfar
      have hlo := (D.hP_near i z (Metric.mem_closedBall.mpr hi.le)).1
      exact norm_pos_iff.mp (lt_of_lt_of_le
        (mul_pos D.hc_lo_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hznz ⟨i, h.symm⟩))) hlo)
  have hw_pos_O : ∀ z ∈ O_punc, 0 < wFun D z := fun z hz => by
    unfold wFun
    exact inv_pos.mpr (mul_pos (D.hk_pos z (subset_closure hz.1)) (pow_pos (norm_pos_iff.mpr (hP_ne z hz)) 2))
  have hw_cd_O : ContDiffOn ℝ smTop (wFun D) O_punc := fun z hz => by
    have hd_eq : (fun u : ℂ => D.k u * ‖D.P u‖ ^ 2) = fun u => D.k u * ((D.P u).re ^ 2 + (D.P u).im ^ 2) :=
      funext fun u => by congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hd_cd : ContDiff ℝ smTop (fun u : ℂ => D.k u * ‖D.P u‖ ^ 2) := by
      rw [hd_eq]; exact D.hk_cd.mul (((contDiff_re D.hP_cd).pow 2).add ((contDiff_im D.hP_cd).pow 2))
    have hd_ne : D.k z * ‖D.P z‖ ^ 2 ≠ 0 :=
      (mul_pos (D.hk_pos z (subset_closure hz.1)) (pow_pos (norm_pos_iff.mpr (hP_ne z hz)) 2)).ne'
    exact (hd_cd.contDiffAt.inv hd_ne).contDiffWithinAt
  have hχ_pos_O : ∀ z ∈ O_punc, 0 < D.χ z := fun z hz => D.hχ_pos z (subset_closure hz.1)
  have hP_ae_Ω : ∀ᵐ z ∂(volume.restrict Ω), z ∈ O_punc :=
    (ae_restrict_mem hΩ.1.measurableSet).and (ae_iff.mpr (le_antisymm
      ((Measure.restrict_apply_le _ _).trans (by
        rw [show {a | ¬a ∉ Set.range D.zs} = Set.range D.zs from by ext; simp, hzero_range])) bot_le))
  have hres_eq : volume.restrict O_punc = volume.restrict Ω :=
    Measure.restrict_congr_set (ae_eq_set.mpr ⟨by simp [O_punc], measure_mono_null (fun z hz => by
      by_contra hn; exact hz.2 ⟨hz.1, hn⟩) hzero_range⟩)
  have hY_pde : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ O_punc →
      ∫ z in O_punc, (wFun D z * (comp1 Y.1 z * dx φ z + comp2 Y.1 z * dy φ z) +
        (D.χ z * comp0 Y.1 z + D.χ z * Hε z) * φ z) = 0 := by
    intro φ hφ hφc hφs
    have hV : IsTestFun D φ := ⟨hφ, hφc, hφs.trans Set.sdiff_subset, fun i => by
      have hev : φ =ᶠ[nhds (D.zs i)] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm => (hφs hm).2 ⟨i, rfl⟩
      obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.mp hev
      exact ⟨ρ, hρ, fun z hz => by
        have h1 : φ z = 0 := hρs hz
        have h2 : φ (D.zs i) = 0 := hρs (Metric.mem_ball_self hρ)
        rw [h1, h2]⟩⟩
    let Vsub : XSub hΩ D := ⟨embedTest hΩ D φ hV, Submodule.le_topologicalClosure _ ⟨φ, hV, rfl⟩⟩
    have h0_in : @inner ℝ (XSub hΩ D) _ Y Vsub = -∫ z, Hε z * comp0 Vsub.1 z ∂μχ D := by
      change @inner ℝ (XSub hΩ D) _ ((∑ i, (d i : ℝ) • Gvec hΩ D i) - uH) Vsub = _
      rw [inner_sub_left, huH Vsub]
      have hG0 : @inner ℝ (XSub hΩ D) _ (∑ i, (d i : ℝ) • Gvec hΩ D i) Vsub = 0 := by
        change @inner ℝ (HSpace D) _ ((∑ i, (d i : ℝ) • Gvec hΩ D i).1) Vsub.1 = 0
        rw [show (∑ i, (d i : ℝ) • Gvec hΩ D i).1 = ∑ i, (d i : ℝ) • (Gvec hΩ D i).1 from
          by change (XSub hΩ D).subtype _ = _; rw [map_sum]; rfl, sum_inner]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [real_inner_smul_left]
        have hi : @inner ℝ (XSub hΩ D) _ (Gvec hΩ D i) Vsub = φ (D.zs i) := by
          rw [inner_Gvec]; exact evalCLM_embedTest hΩ D i hV
        have hφi : φ (D.zs i) = 0 := image_eq_zero_of_notMem_tsupport fun hm => (hφs hm).2 ⟨i, rfl⟩
        rw [show @inner ℝ (HSpace D) _ (Gvec hΩ D i).1 Vsub.1 = @inner ℝ (XSub hΩ D) _ (Gvec hΩ D i) Vsub from rfl,
            hi, hφi, mul_zero]
      rw [hG0, zero_sub]
    have hE0 : comp0 Vsub.1 =ᵐ[μχ D] φ :=
      ((qmp_comp 0 (comp_le_μtot 0)).ae (memLp_packGrad hΩ D hV).coeFn_toLp).mono fun _ h => h
    have hE1 : comp1 Vsub.1 =ᵐ[μw D] dx φ :=
      ((qmp_comp 1 (comp_le_μtot 1)).ae (memLp_packGrad hΩ D hV).coeFn_toLp).mono fun _ h => h
    have hE2 : comp2 Vsub.1 =ᵐ[μw D] dy φ :=
      ((qmp_comp 2 (comp_le_μtot 2)).ae (memLp_packGrad hΩ D hV).coeFn_toLp).mono fun _ h => h
    have hto_Ω : ∀ (μ : Measure ℂ) (ρ : ℂ → ℝ) (f : ℂ → ℝ),
        μ = (volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z)) →
        Measurable ρ → (∀ z ∈ O_punc, 0 ≤ ρ z) →
        ∫ z, f z ∂μ = (2 * Real.pi)⁻¹ * ∫ z in Ω, ρ z * f z := fun μ ρ f hμ hρm hρnn => by
      subst hμ
      rw [integral_withDensity_eq_integral_toReal_smul (hρm.const_mul _ |>.ennreal_ofReal)
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine integral_congr_ae (hP_ae_Ω.mono fun z hz => ?_)
      simp only [smul_eq_mul]
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hρnn z hz)), mul_assoc]
    have hto_int : ∀ (ρ : ℂ → ℝ) (f : ℂ → ℝ), Measurable ρ → (∀ z ∈ O_punc, 0 < ρ z) →
        Integrable f ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z))) →
        IntegrableOn (fun z => ρ z * f z) Ω volume := fun ρ f hρm hρp hfi => by
      rw [show (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z)) =
            ENNReal.ofReal ∘ ((fun _ => (2 * Real.pi)⁻¹) * ρ) from rfl,
          integrable_withDensity_iff_integrable_smul₀'
            (ENNReal.measurable_ofReal.comp (measurable_const.mul hρm)).aemeasurable
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hfi
      exact (hfi.const_mul (2 * Real.pi)).congr (hP_ae_Ω.mono fun z hz => by
        simp only [Function.comp_apply, Pi.mul_apply, smul_eq_mul]
        rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hρp z hz).le)]
        field_simp [Real.pi_ne_zero])
    have hi0' : IntegrableOn (fun z => D.χ z * (comp0 Y.1 z * φ z)) Ω volume :=
      hto_int D.χ _ D.hχ_cd.continuous.measurable hχ_pos_O
        (((memLp_comp0 Y.1).integrable_mul (memLp_comp0 Vsub.1)).congr (hE0.mono fun z hz => by
          change comp0 Y.1 z * comp0 Vsub.1 z = comp0 Y.1 z * φ z; rw [hz]))
    have hi1' : IntegrableOn (fun z => wFun D z * (comp1 Y.1 z * dx φ z)) Ω volume :=
      hto_int (wFun D) _ (measurable_wFun D) hw_pos_O
        (((memLp_comp_of_le 1 (comp_le_μtot 1) Y.1).integrable_mul
          (memLp_comp_of_le 1 (comp_le_μtot 1) Vsub.1)).congr (hE1.mono fun z hz => by
            change comp1 Y.1 z * comp1 Vsub.1 z = comp1 Y.1 z * dx φ z; rw [hz]))
    have hi2' : IntegrableOn (fun z => wFun D z * (comp2 Y.1 z * dy φ z)) Ω volume :=
      hto_int (wFun D) _ (measurable_wFun D) hw_pos_O
        (((memLp_comp_of_le 2 (comp_le_μtot 2) Y.1).integrable_mul
          (memLp_comp_of_le 2 (comp_le_μtot 2) Vsub.1)).congr (hE2.mono fun z hz => by
            change comp2 Y.1 z * comp2 Vsub.1 z = comp2 Y.1 z * dy φ z; rw [hz]))
    have hsum_in : @inner ℝ (XSub hΩ D) _ Y Vsub =
        (2 * Real.pi)⁻¹ * ∫ z in Ω, (D.χ z * (comp0 Y.1 z * φ z) +
          wFun D z * (comp1 Y.1 z * dx φ z + comp2 Y.1 z * dy φ z)) := by
      change @inner ℝ (HSpace D) _ Y.1 Vsub.1 = _
      rw [inner_HSpace_eq_sum]
      have ht0 : ∫ z, comp0 Y.1 z * comp0 Vsub.1 z ∂μχ D = (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * (comp0 Y.1 z * φ z) := by
        rw [integral_congr_ae (hE0.mono fun z hz => by change comp0 Y.1 z * comp0 Vsub.1 z = comp0 Y.1 z * φ z; rw [hz])]
        exact hto_Ω _ D.χ _ rfl D.hχ_cd.continuous.measurable fun z hz => (hχ_pos_O z hz).le
      have ht1 : ∫ z, comp1 Y.1 z * comp1 Vsub.1 z ∂μw D = (2 * Real.pi)⁻¹ * ∫ z in Ω, wFun D z * (comp1 Y.1 z * dx φ z) := by
        rw [integral_congr_ae (hE1.mono fun z hz => by change comp1 Y.1 z * comp1 Vsub.1 z = comp1 Y.1 z * dx φ z; rw [hz])]
        exact hto_Ω _ (wFun D) _ rfl (measurable_wFun D) fun z hz => (hw_pos_O z hz).le
      have ht2 : ∫ z, comp2 Y.1 z * comp2 Vsub.1 z ∂μw D = (2 * Real.pi)⁻¹ * ∫ z in Ω, wFun D z * (comp2 Y.1 z * dy φ z) := by
        rw [integral_congr_ae (hE2.mono fun z hz => by change comp2 Y.1 z * comp2 Vsub.1 z = comp2 Y.1 z * dy φ z; rw [hz])]
        exact hto_Ω _ (wFun D) _ rfl (measurable_wFun D) fun z hz => (hw_pos_O z hz).le
      rw [ht0, ht1, ht2, ← mul_add, ← mul_add]
      congr 1
      have h12 : (∫ z in Ω, wFun D z * (comp1 Y.1 z * dx φ z)) + (∫ z in Ω, wFun D z * (comp2 Y.1 z * dy φ z)) =
          ∫ z in Ω, wFun D z * (comp1 Y.1 z * dx φ z + comp2 Y.1 z * dy φ z) := by
        rw [← integral_add hi1' hi2']; exact setIntegral_congr_fun hΩ.1.measurableSet fun _ _ => by ring
      have hi12 : IntegrableOn (fun z => wFun D z * (comp1 Y.1 z * dx φ z + comp2 Y.1 z * dy φ z)) Ω volume :=
        (hi1'.add hi2').congr_fun (fun _ _ => by dsimp only [Pi.add_apply]; ring) hΩ.1.measurableSet
      rw [add_assoc, h12, ← integral_add hi0' hi12]
    have hH_rhs : ∫ z, Hε z * comp0 Vsub.1 z ∂μχ D = (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * (Hε z * φ z) := by
      rw [integral_congr_ae (hE0.mono fun z hz => by change Hε z * comp0 Vsub.1 z = Hε z * φ z; rw [hz])]
      exact hto_Ω _ D.χ _ rfl D.hχ_cd.continuous.measurable fun z hz => (hχ_pos_O z hz).le
    rw [hsum_in, hH_rhs] at h0_in
    have hsum0 : (∫ z in Ω, (D.χ z * (comp0 Y.1 z * φ z) +
        wFun D z * (comp1 Y.1 z * dx φ z + comp2 Y.1 z * dy φ z))) +
        ∫ z in Ω, D.χ z * (Hε z * φ z) = 0 := by
      have hmul := congrArg (2 * Real.pi * ·) h0_in
      have hc : 2 * Real.pi * (2 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      rw [← mul_assoc, hc, one_mul, mul_neg, ← mul_assoc, hc, one_mul] at hmul
      exact eq_neg_iff_add_eq_zero.mp hmul
    have hiH : IntegrableOn (fun z => D.χ z * (Hε z * φ z)) Ω volume :=
      (D.hχ_cd.continuous.mul (hHε.continuous.mul hφ.continuous)).continuousOn.integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
    have hi12 : IntegrableOn (fun z => wFun D z * (comp1 Y.1 z * dx φ z + comp2 Y.1 z * dy φ z)) Ω volume :=
      (hi1'.add hi2').congr_fun (fun _ _ => by dsimp only [Pi.add_apply]; ring) hΩ.1.measurableSet
    have hi_lhs : IntegrableOn (fun z => D.χ z * (comp0 Y.1 z * φ z) +
        wFun D z * (comp1 Y.1 z * dx φ z + comp2 Y.1 z * dy φ z)) Ω volume := hi0'.add hi12
    rw [hres_eq, show (fun z => wFun D z * (comp1 Y.1 z * dx φ z + comp2 Y.1 z * dy φ z) +
        (D.χ z * comp0 Y.1 z + D.χ z * Hε z) * φ z) =
        fun z => (D.χ z * (comp0 Y.1 z * φ z) + wFun D z * (comp1 Y.1 z * dx φ z + comp2 Y.1 z * dy φ z)) +
          D.χ z * (Hε z * φ z) from funext fun _ => by ring]
    exact (integral_add hi_lhs hiH).trans hsum0
  -- Local `linear_elliptic_smooth` around every `z₀ ∈ O_punc`!
  have hloc : ∀ z₀ ∈ O_punc, ∃ r > 0, Metric.ball z₀ r ⊆ O_punc ∧
      ∃ ys : ℂ → ℝ, ContDiff ℝ smTop ys ∧
        ys =ᵐ[volume.restrict (Metric.ball z₀ r)] comp0 Y.1 ∧
        dx ys =ᵐ[volume.restrict (Metric.ball z₀ r)] comp1 Y.1 ∧
        dy ys =ᵐ[volume.restrict (Metric.ball z₀ r)] comp2 Y.1 ∧
        (∀ z ∈ Metric.ball z₀ r,
          dx (fun u => wFun D u * dx ys u) z + dy (fun u => wFun D u * dy ys u) z =
            D.χ z * (ys z + Hε z)) := by
    intro z₀ hz₀
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hO_open z₀ hz₀
    let r₀ := r₁ / 2
    have hr₀ : 0 < r₀ := half_pos hr₁
    have hcl_sub : Metric.closedBall z₀ r₀ ⊆ O_punc := (Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hr₁_sub
    have hball_sub : Metric.ball z₀ r₀ ⊆ O_punc := Metric.ball_subset_closedBall.trans hcl_sub
    have hball_Ω : Metric.ball z₀ r₀ ⊆ Ω := hball_sub.trans Set.sdiff_subset
    have hcpct : IsCompact (Metric.closedBall z₀ r₀) := isCompact_closedBall z₀ r₀
    obtain ⟨zχ, hzχ, hminχ⟩ := hcpct.exists_isMinOn ⟨z₀, Metric.mem_closedBall_self hr₀.le⟩ D.hχ_cd.continuous.continuousOn
    obtain ⟨zw, hzw, hminw⟩ := hcpct.exists_isMinOn ⟨z₀, Metric.mem_closedBall_self hr₀.le⟩ (hw_cd_O.mono hcl_sub).continuousOn
    have hχ_lo : 0 < D.χ zχ := hχ_pos_O zχ (hcl_sub hzχ)
    have hw_lo : 0 < wFun D zw := hw_pos_O zw (hcl_sub hzw)
    have hχ_lb : ∀ z ∈ Metric.ball z₀ r₀, D.χ zχ ≤ D.χ z := fun z hz => hminχ (Metric.ball_subset_closedBall hz)
    have hw_lb : ∀ z ∈ Metric.ball z₀ r₀, wFun D zw ≤ wFun D z := fun z hz => hminw (Metric.ball_subset_closedBall hz)
    have hY0_l2 := memLp_ball_of_HSpace hχ_lo hball_Ω D.hχ_cd.continuous.measurable hχ_lb 0 (comp_le_μtot 0) Y.1
    have hY1_l2 := memLp_ball_of_HSpace hw_lo hball_Ω (measurable_wFun D) hw_lb 1 (comp_le_μtot 1) Y.1
    have hY2_l2 := memLp_ball_of_HSpace hw_lo hball_Ω (measurable_wFun D) hw_lb 2 (comp_le_μtot 2) Y.1
    have hwg_ball : HasWeakGrad (Metric.ball z₀ r₀)
        (fun z => (comp0 Y.1 z : ℂ)) (fun z => (comp1 Y.1 z : ℂ)) (fun z => (comp2 Y.1 z : ℂ)) := by
      have hac : ∀ (ρ : ℂ → ℝ), Measurable ρ → (∀ z ∈ Metric.ball z₀ r₀, 0 < ρ z) →
          volume.restrict (Metric.ball z₀ r₀) ≪
            (volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z)) :=
        fun ρ hρm hρp => Measure.AbsolutelyContinuous.mk fun s hs h0 => by
          rw [withDensity_apply _ hs, lintegral_eq_zero_iff (hρm.const_mul _ |>.ennreal_ofReal)] at h0
          have hsub0 : volume (s ∩ Metric.ball z₀ r₀) = 0 := by
            have ha := ae_iff.mp h0
            rw [Measure.restrict_restrict hs, Measure.restrict_apply' (hs.inter hΩ.1.measurableSet)] at ha
            refine measure_mono_null (t := {a | ¬ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ a) = 0} ∩ (s ∩ Ω)) (fun z hz => ?_) ha
            refine ⟨?_, ⟨hz.1, hball_Ω hz.2⟩⟩
            simp only [Set.mem_ofPred_eq, ENNReal.ofReal_eq_zero, not_le]
            exact mul_pos (by positivity) (hρp z hz.2)
          simpa [Measure.restrict_apply hs] using hsub0
      have hvol_lt : volume (Metric.ball z₀ r₀) < ⊤ := measure_ball_lt_top
      have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r₀)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
      have hpair : ∀ (i : Fin 3) (ρ : ℂ → ℝ) (c_lo : ℝ) (hc_lo : 0 < c_lo) (hρm : Measurable ρ)
          (hρlb : ∀ z ∈ Metric.ball z₀ r₀, c_lo ≤ ρ z)
          (hμ_eq : (volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z)) =
            match i with | 0 => μχ D | 1 => μw D | 2 => μw D)
          (hi_ne0 : i ≠ 0)
          (ψ₁ ψ₂ : ℂ → ℝ) (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂)
          (htest : ∀ (V : ℂ → ℝ) (hV : IsTestFun D V),
            ∫ z in Metric.ball z₀ r₀, (V z * ψ₁ z + (if i = 1 then dx V z else dy V z) * ψ₂ z) = 0),
          ∫ z in Metric.ball z₀ r₀, ((Y.1 (0, z) * ψ₁ z + Y.1 (i, z) * ψ₂ z : ℝ) : ℂ) = 0 := by
        intro i ρ c_lo hc_lo hρm hρlb hμ_eq hi_ne0 ψ₁ ψ₂ hψ₁ hψ₂ htest
        have hc0 := cont_integral_ball_HSpace hχ_lo hball_Ω D.hχ_cd.continuous.measurable hχ_lb 0 rfl hψ₁
        have hci := cont_integral_ball_HSpace hc_lo hball_Ω hρm hρlb i hμ_eq hψ₂
        have hcl : IsClosed {f : HSpace D | (∫ z in Metric.ball z₀ r₀, f (0, z) * ψ₁ z) +
            (∫ z in Metric.ball z₀ r₀, f (i, z) * ψ₂ z) = 0} :=
          isClosed_eq (hc0.add hci) continuous_const
        have hψ1_l2 : MemLp ψ₁ 2 (volume.restrict (Metric.ball z₀ r₀)) := by
          obtain ⟨M, hM⟩ := hcpct.exists_bound_of_continuousOn hψ₁.continuousOn
          exact MemLp.of_bound hψ₁.aestronglyMeasurable (max M 0)
            ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz =>
              (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
        have hψ2_l2 : MemLp ψ₂ 2 (volume.restrict (Metric.ball z₀ r₀)) := by
          obtain ⟨M, hM⟩ := hcpct.exists_bound_of_continuousOn hψ₂.continuousOn
          exact MemLp.of_bound hψ₂.aestronglyMeasurable (max M 0)
            ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz =>
              (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
        have hsub : (testSub hΩ D : Set (HSpace D)) ⊆ {f : HSpace D | (∫ z in Metric.ball z₀ r₀, f (0, z) * ψ₁ z) +
            (∫ z in Metric.ball z₀ r₀, f (i, z) * ψ₂ z) = 0} := by
          rintro _ ⟨V, hV, rfl⟩
          have hae0 := (hac D.χ D.hχ_cd.continuous.measurable fun z hz => hχ_pos_O z (hball_sub hz)).ae_le
            ((qmp_comp 0 (comp_le_μtot 0)).ae (memLp_packGrad hΩ D hV).coeFn_toLp)
          have haei := (hac ρ hρm fun z hz => hc_lo.trans_le (hρlb z hz)).ae_le
            ((qmp_comp i (by
              change Measure.map (Prod.mk i) ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z))) ≤ μtot D
              rw [hμ_eq]; exact comp_le_μtot i)).ae (memLp_packGrad hΩ D hV).coeFn_toLp)
          change (∫ z in Metric.ball z₀ r₀, embedTest hΩ D V hV (0, z) * ψ₁ z) +
            (∫ z in Metric.ball z₀ r₀, embedTest hΩ D V hV (i, z) * ψ₂ z) = 0
          have heq0 : (fun z => embedTest hΩ D V hV (0, z) * ψ₁ z) =ᵐ[volume.restrict (Metric.ball z₀ r₀)]
              fun z => V z * ψ₁ z := Filter.Eventually.mono hae0 fun z hz => by
            dsimp only
            have hval : embedTest hΩ D V hV (0, z) = packGrad V (0, z) := hz
            rw [hval]; rfl
          have heqi : (fun z => embedTest hΩ D V hV (i, z) * ψ₂ z) =ᵐ[volume.restrict (Metric.ball z₀ r₀)]
              fun z => (if i = 1 then dx V z else dy V z) * ψ₂ z := Filter.Eventually.mono haei fun z hz => by
            dsimp only
            have hval : embedTest hΩ D V hV (i, z) = packGrad V (i, z) := hz
            rw [hval]
            by_cases h1 : i = 1
            · subst h1; rfl
            · have h2 : i = 2 := by fin_cases i <;> simp_all
              subst h2; rfl
          rw [integral_congr_ae heq0, integral_congr_ae heqi]
          have hi1 : Integrable (fun z => V z * ψ₁ z) (volume.restrict (Metric.ball z₀ r₀)) :=
            (hV.1.continuous.mul hψ₁).continuousOn.integrableOn_compact hcpct |>.mono_set Metric.ball_subset_closedBall
          have hi2 : Integrable (fun z => (if i = 1 then dx V z else dy V z) * ψ₂ z) (volume.restrict (Metric.ball z₀ r₀)) := by
            by_cases h1 : i = 1
            · simp only [h1, ite_true]
              exact ((contDiff_dx hV.1).continuous.mul hψ₂).continuousOn.integrableOn_compact hcpct |>.mono_set Metric.ball_subset_closedBall
            · simp only [h1, ite_false]
              exact ((contDiff_dy hV.1).continuous.mul hψ₂).continuousOn.integrableOn_compact hcpct |>.mono_set Metric.ball_subset_closedBall
          rw [← integral_add hi1 hi2]
          by_cases h1 : i = 1
          · simpa [h1] using htest V hV
          · have h2 : i = 2 := by fin_cases i <;> simp_all
            simpa [h2] using htest V hV
        have hsum0 := closure_minimal hsub hcl Y.2
        have hi0 : Integrable (fun z => Y.1 (0, z) * ψ₁ z) (volume.restrict (Metric.ball z₀ r₀)) :=
          (memLp_ball_of_HSpace hχ_lo hball_Ω D.hχ_cd.continuous.measurable hχ_lb 0 (comp_le_μtot 0) Y.1).integrable_mul hψ1_l2
        have hii : Integrable (fun z => Y.1 (i, z) * ψ₂ z) (volume.restrict (Metric.ball z₀ r₀)) :=
          (memLp_ball_of_HSpace hc_lo hball_Ω hρm hρlb i (by
            change Measure.map (Prod.mk i) ((volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * ρ z))) ≤ μtot D
            rw [hμ_eq]; exact comp_le_μtot i) Y.1).integrable_mul hψ2_l2
        have hc_eq : ∫ z in Metric.ball z₀ r₀, ((Y.1 (0, z) * ψ₁ z + Y.1 (i, z) * ψ₂ z : ℝ) : ℂ) =
            ((∫ z in Metric.ball z₀ r₀, (Y.1 (0, z) * ψ₁ z + Y.1 (i, z) * ψ₂ z) : ℝ) : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm (hi0.add hii)
        rw [hc_eq, integral_add hi0 hii, hsum0, Complex.ofReal_zero]
      constructor
      · intro φ hφ hφc hφs
        have h := hpair 1 (wFun D) (wFun D zw) hw_lo (measurable_wFun D) hw_lb rfl (by decide) (dx φ) φ
          (contDiff_dx hφ).continuous hφ.continuous fun V hV => by
            have hfr : ∀ z ∈ frontier (Metric.ball z₀ r₀), V z * φ z = 0 := fun z hz => by
              rw [image_eq_zero_of_notMem_tsupport (f := φ) fun hm => hz.2 (by rw [Metric.isOpen_ball.interior_eq]; exact hφs hm), mul_zero]
            have hi1 : IntegrableOn (fun z => V z * dx φ z) (Metric.ball z₀ r₀) volume :=
              (hV.1.continuous.mul (contDiff_dx hφ).continuous).continuousOn.integrableOn_compact hcpct |>.mono_set Metric.ball_subset_closedBall
            have hi2 : IntegrableOn (fun z => dx V z * φ z) (Metric.ball z₀ r₀) volume :=
              ((contDiff_dx hV.1).continuous.mul hφ.continuous).continuousOn.integrableOn_compact hcpct |>.mono_set Metric.ball_subset_closedBall
            simp only [ite_true]; rw [integral_add hi1 hi2, EL.integral_mul_dx_eq_neg (smoothDom_ball z₀ hr₀) hV.1 hφ hfr, neg_add_cancel]
        have hi0c : Integrable (fun z => (comp0 Y.1 z : ℂ) * (dx φ z : ℂ)) (volume.restrict (Metric.ball z₀ r₀)) := by
          obtain ⟨M, hM⟩ := hcpct.exists_bound_of_continuousOn (contDiff_dx hφ).continuous.continuousOn
          have hφ_l2 : MemLp (dx φ) 2 (volume.restrict (Metric.ball z₀ r₀)) :=
            MemLp.of_bound (contDiff_dx hφ).continuous.aestronglyMeasurable (max M 0)
              ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz =>
                (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
          exact (Complex.ofRealCLM.integrable_comp (hY0_l2.integrable_mul hφ_l2)).congr
            (Filter.Eventually.of_forall fun _ => by change ((Y.1 (0, _) * dx φ _ : ℝ) : ℂ) = _; push_cast; rfl)
        have hi1c : Integrable (fun z => (comp1 Y.1 z : ℂ) * (φ z : ℂ)) (volume.restrict (Metric.ball z₀ r₀)) := by
          obtain ⟨M, hM⟩ := hcpct.exists_bound_of_continuousOn hφ.continuous.continuousOn
          have hφ_l2 : MemLp φ 2 (volume.restrict (Metric.ball z₀ r₀)) :=
            MemLp.of_bound hφ.continuous.aestronglyMeasurable (max M 0)
              ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz =>
                (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
          exact (Complex.ofRealCLM.integrable_comp (hY1_l2.integrable_mul hφ_l2)).congr
            (Filter.Eventually.of_forall fun _ => by change ((Y.1 (1, _) * φ _ : ℝ) : ℂ) = _; push_cast; rfl)
        have h' : ∫ z in Metric.ball z₀ r₀, ((comp0 Y.1 z : ℂ) * (dx φ z : ℂ) + (comp1 Y.1 z : ℂ) * (φ z : ℂ)) = 0 := by
          unfold comp0 comp1; simpa only [Complex.ofReal_add, Complex.ofReal_mul] using h
        exact eq_neg_of_add_eq_zero_left ((integral_add hi0c hi1c).symm.trans h')
      · intro φ hφ hφc hφs
        have h := hpair 2 (wFun D) (wFun D zw) hw_lo (measurable_wFun D) hw_lb rfl (by decide) (dy φ) φ
          (contDiff_dy hφ).continuous hφ.continuous fun V hV => by
            have hfr : ∀ z ∈ frontier (Metric.ball z₀ r₀), V z * φ z = 0 := fun z hz => by
              rw [image_eq_zero_of_notMem_tsupport (f := φ) fun hm => hz.2 (by rw [Metric.isOpen_ball.interior_eq]; exact hφs hm), mul_zero]
            have hi1 : IntegrableOn (fun z => V z * dy φ z) (Metric.ball z₀ r₀) volume :=
              (hV.1.continuous.mul (contDiff_dy hφ).continuous).continuousOn.integrableOn_compact hcpct |>.mono_set Metric.ball_subset_closedBall
            have hi2 : IntegrableOn (fun z => dy V z * φ z) (Metric.ball z₀ r₀) volume :=
              ((contDiff_dy hV.1).continuous.mul hφ.continuous).continuousOn.integrableOn_compact hcpct |>.mono_set Metric.ball_subset_closedBall
            simp only [show (2 : Fin 3) ≠ 1 by decide, ite_false]
            rw [integral_add hi1 hi2, EL.integral_mul_dy_eq_neg (smoothDom_ball z₀ hr₀) hV.1 hφ hfr, neg_add_cancel]
        have hi0c : Integrable (fun z => (comp0 Y.1 z : ℂ) * (dy φ z : ℂ)) (volume.restrict (Metric.ball z₀ r₀)) := by
          obtain ⟨M, hM⟩ := hcpct.exists_bound_of_continuousOn (contDiff_dy hφ).continuous.continuousOn
          have hφ_l2 : MemLp (dy φ) 2 (volume.restrict (Metric.ball z₀ r₀)) :=
            MemLp.of_bound (contDiff_dy hφ).continuous.aestronglyMeasurable (max M 0)
              ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz =>
                (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
          exact (Complex.ofRealCLM.integrable_comp (hY0_l2.integrable_mul hφ_l2)).congr
            (Filter.Eventually.of_forall fun _ => by change ((Y.1 (0, _) * dy φ _ : ℝ) : ℂ) = _; push_cast; rfl)
        have hi2c : Integrable (fun z => (comp2 Y.1 z : ℂ) * (φ z : ℂ)) (volume.restrict (Metric.ball z₀ r₀)) := by
          obtain ⟨M, hM⟩ := hcpct.exists_bound_of_continuousOn hφ.continuous.continuousOn
          have hφ_l2 : MemLp φ 2 (volume.restrict (Metric.ball z₀ r₀)) :=
            MemLp.of_bound hφ.continuous.aestronglyMeasurable (max M 0)
              ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz =>
                (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
          exact (Complex.ofRealCLM.integrable_comp (hY2_l2.integrable_mul hφ_l2)).congr
            (Filter.Eventually.of_forall fun _ => by change ((Y.1 (2, _) * φ _ : ℝ) : ℂ) = _; push_cast; rfl)
        have h' : ∫ z in Metric.ball z₀ r₀, ((comp0 Y.1 z : ℂ) * (dy φ z : ℂ) + (comp2 Y.1 z : ℂ) * (φ z : ℂ)) = 0 := by
          unfold comp0 comp2; simpa only [Complex.ofReal_add, Complex.ofReal_mul] using h
        exact eq_neg_of_add_eq_zero_left ((integral_add hi0c hi2c).symm.trans h')
    have hpde_ball : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r₀ →
        ∫ z in Metric.ball z₀ r₀, (wFun D z * (comp1 Y.1 z * dx φ z + comp2 Y.1 z * dy φ z) +
          (D.χ z * comp0 Y.1 z + D.χ z * Hε z) * φ z) = 0 := fun φ hφ hφc hφs => by
      have h0 := hY_pde φ hφ hφc (hφs.trans hball_sub)
      have heq : ∫ z in Metric.ball z₀ r₀, (wFun D z * (comp1 Y.1 z * dx φ z + comp2 Y.1 z * dy φ z) +
          (D.χ z * comp0 Y.1 z + D.χ z * Hε z) * φ z) =
          ∫ z in O_punc, (wFun D z * (comp1 Y.1 z * dx φ z + comp2 Y.1 z * dy φ z) +
            (D.χ z * comp0 Y.1 z + D.χ z * Hε z) * φ z) := by
        rw [← integral_indicator Metric.isOpen_ball.measurableSet, ← integral_indicator hO_open.measurableSet]
        congr 1; funext z
        by_cases hzb : z ∈ Metric.ball z₀ r₀
        · simp [hzb, hball_sub hzb]
        · by_cases hzO : z ∈ O_punc
          · have hev : φ =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm => hzb (hφs hm)
            have hx0 : dx φ z = 0 := by rw [dx_eq_fderiv (hφ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
            have hy0 : dy φ z = 0 := by rw [dy_eq_fderiv (hφ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
            have hz0 : φ z = 0 := hev.self_of_nhds
            simp [hzb, hzO, hx0, hy0, hz0]
          · simp [hzb, hzO]
      exact heq.trans h0
    obtain ⟨ys, hys_cd, hys_ae, hys_x, hys_y, hys_pde⟩ := linear_elliptic_smooth hr₀
      (hw_cd_O.mono hball_sub) D.hχ_cd.contDiffOn (D.hχ_cd.mul hHε).contDiffOn
      (fun z hz => hw_pos_O z (hball_sub hz)) hY0_l2 hY1_l2 hY2_l2 hwg_ball hpde_ball
    exact ⟨r₀ / 2, half_pos hr₀, (Metric.ball_subset_ball (by linarith)).trans hball_sub,
      ys, hys_cd, hys_ae, hys_x, hys_y, fun z hz => by rw [mul_add]; exact hys_pde z hz⟩
  choose rz hrz_pos hrz_sub ys hys_cd hys_ae hys_x hys_y hys_pde using hloc
  obtain ⟨Y_sm, hY_sm_cd, hY_ae⟩ := glue_smooth_of_local hO_open fun z hz =>
    ⟨rz z hz, hrz_pos z hz, hrz_sub z hz, ys z hz, (hys_cd z hz).contDiffOn, hys_ae z hz⟩
  have hY_eq_loc : ∀ z : O_punc, Set.EqOn Y_sm (ys z.1 z.2) (Metric.ball z.1 (rz z.1 z.2)) := fun z =>
    Measure.eqOn_open_of_ae_eq
      (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset (hrz_sub z.1 z.2) hY_ae) (hys_ae z.1 z.2).symm)
      Metric.isOpen_ball (hY_sm_cd.mono (hrz_sub z.1 z.2)).continuousOn (hys_cd z.1 z.2).continuous.continuousOn
  have hY_ev_loc : ∀ z : O_punc, ∀ w ∈ Metric.ball z.1 (rz z.1 z.2), Y_sm =ᶠ[nhds w] ys z.1 z.2 := fun z w hw =>
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) (hY_eq_loc z)
  -- Countable cover of `O_punc` to lift a.e. gradient equalities globally!
  obtain ⟨T, hT_cnt, hT_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun z : O_punc => Metric.ball z.1 (rz z.1 z.2)) (fun _ => Metric.isOpen_ball)
  have hO_eq_T : O_punc = ⋃ z ∈ T, Metric.ball z.1 (rz z.1 z.2) := by
    ext w; constructor
    · intro hw; exact hT_cov.symm ▸ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hrz_pos w hw)⟩
    · intro hw; obtain ⟨z, _, hzw⟩ := Set.mem_iUnion₂.mp hw; exact hrz_sub z.1 z.2 hzw
  have hae_grad : dx Y_sm =ᵐ[volume.restrict O_punc] comp1 Y.1 ∧ dy Y_sm =ᵐ[volume.restrict O_punc] comp2 Y.1 := by
    have hlift : ∀ (f g : ℂ → ℝ), (∀ z : O_punc, f =ᵐ[volume.restrict (Metric.ball z.1 (rz z.1 z.2))] g) →
        f =ᵐ[volume.restrict O_punc] g := fun f g hloc_ae => by
      change ∀ᵐ a ∂volume.restrict O_punc, f a = g a
      rw [ae_iff, Measure.restrict_apply']
      · rw [hO_eq_T]
        have hsub : {a | ¬f a = g a} ∩ ⋃ z ∈ T, Metric.ball z.1 (rz z.1 z.2) =
            ⋃ z ∈ T, ({a | ¬f a = g a} ∩ Metric.ball z.1 (rz z.1 z.2)) := Set.inter_iUnion₂ _ _
        rw [hsub]
        refine measure_biUnion_null_iff hT_cnt |>.mpr fun z _ => ?_
        have h := ae_iff.mp (hloc_ae z)
        rwa [Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at h
      · exact hO_open.measurableSet
    constructor
    · refine hlift _ _ fun z => ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hys_x z.1 z.2] with w hw hwx
      have hdx_eq : dx Y_sm w = dx (ys z.1 z.2) w := by
        have h1 : DifferentiableAt ℝ Y_sm w :=
          (hY_sm_cd.contDiffAt (hO_open.mem_nhds (hrz_sub z.1 z.2 hw))).differentiableAt smTop_ne_zero
        have h2 : DifferentiableAt ℝ (ys z.1 z.2) w := (hys_cd z.1 z.2).differentiable smTop_ne_zero w
        rw [dx_eq_fderiv h1, (hY_ev_loc z w hw).fderiv_eq, ← dx_eq_fderiv h2]
      rw [hdx_eq, hwx]
    · refine hlift _ _ fun z => ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hys_y z.1 z.2] with w hw hwy
      have hdy_eq : dy Y_sm w = dy (ys z.1 z.2) w := by
        have h1 : DifferentiableAt ℝ Y_sm w :=
          (hY_sm_cd.contDiffAt (hO_open.mem_nhds (hrz_sub z.1 z.2 hw))).differentiableAt smTop_ne_zero
        have h2 : DifferentiableAt ℝ (ys z.1 z.2) w := (hys_cd z.1 z.2).differentiable smTop_ne_zero w
        rw [dy_eq_fderiv h1, (hY_ev_loc z w hw).fderiv_eq, ← dy_eq_fderiv h2]
      rw [hdy_eq, hwy]
  refine ⟨Y_sm, hY_sm_cd, hY_ae, hae_grad.1, hae_grad.2, ?_, ?_⟩
  · -- `|Y_sm z| ≤ hε` on `O_punc`!
    have hY_ae_vol : ∀ᵐ z ∂(volume.restrict O_punc), |Y_sm z| ≤ hε := by
      have hac : volume.restrict O_punc ≪ μχ D := Measure.AbsolutelyContinuous.mk fun s hs h0 => by
        unfold μχ at h0; rw [withDensity_apply _ hs, lintegral_eq_zero_iff (D.hχ_cd.continuous.measurable.const_mul _ |>.ennreal_ofReal)] at h0
        have ha := ae_iff.mp h0
        rw [Measure.restrict_restrict hs, Measure.restrict_apply' (hs.inter hΩ.1.measurableSet)] at ha
        rw [Measure.restrict_apply hs]
        refine measure_mono_null (t := {a | ¬ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ a) = 0} ∩ (s ∩ Ω)) (fun z hz => ?_) ha
        refine ⟨?_, ⟨hz.1, hz.2.1⟩⟩
        simp only [Set.mem_ofPred_eq, ENNReal.ofReal_eq_zero, not_le]
        exact mul_pos (by positivity) (hχ_pos_O z hz.2)
      filter_upwards [hY_ae, hac.ae_le hY_bd] with z hz hbd
      rw [hz]; exact hbd
    intro z₀ hz₀
    by_contra hgt; push Not at hgt
    let U := {z ∈ O_punc | hε < |Y_sm z|}
    have hUo : IsOpen U := isOpen_iff_mem_nhds.mpr fun z hz =>
      Filter.inter_mem (hO_open.mem_nhds hz.1)
        ((hY_sm_cd.continuousOn.abs.continuousAt (hO_open.mem_nhds hz.1)).eventually (lt_mem_nhds hz.2))
    have hpos : 0 < volume U := hUo.measure_pos volume ⟨z₀, hz₀, hgt⟩
    have h0 : volume U = 0 := by
      have ha := ae_iff.mp hY_ae_vol
      rw [Measure.restrict_apply' hO_open.measurableSet] at ha
      exact le_antisymm ((measure_mono (s := U) (t := {a | ¬|Y_sm a| ≤ hε} ∩ O_punc)
        fun z hz => ⟨not_le.mpr hz.2, hz.1⟩).trans ha.le) bot_le
    exact hpos.ne' h0
  · -- Pointwise PDE on `O_punc`!
    intro z₀ hz₀
    let z : O_punc := ⟨z₀, hz₀⟩
    have hz_mem : z₀ ∈ Metric.ball z.1 (rz z.1 z.2) := Metric.mem_ball_self (hrz_pos z.1 z.2)
    have hdx_ev : (fun u => wFun D u * dx Y_sm u) =ᶠ[nhds z₀] fun u => wFun D u * dx (ys z.1 z.2) u :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz_mem) fun u hu => by
        have h1 := (hY_sm_cd.contDiffAt (hO_open.mem_nhds (hrz_sub z.1 z.2 hu))).differentiableAt smTop_ne_zero
        have h2 := (hys_cd z.1 z.2).differentiable smTop_ne_zero u
        dsimp only; rw [dx_eq_fderiv h1, (hY_ev_loc z u hu).fderiv_eq, ← dx_eq_fderiv h2]
    have hdy_ev : (fun u => wFun D u * dy Y_sm u) =ᶠ[nhds z₀] fun u => wFun D u * dy (ys z.1 z.2) u :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz_mem) fun u hu => by
        have h1 := (hY_sm_cd.contDiffAt (hO_open.mem_nhds (hrz_sub z.1 z.2 hu))).differentiableAt smTop_ne_zero
        have h2 := (hys_cd z.1 z.2).differentiable smTop_ne_zero u
        dsimp only; rw [dy_eq_fderiv h1, (hY_ev_loc z u hu).fderiv_eq, ← dy_eq_fderiv h2]
    have hdw_x : DifferentiableAt ℝ (fun u => wFun D u * dx (ys z.1 z.2) u) z₀ :=
      ((hw_cd_O.contDiffAt (hO_open.mem_nhds hz₀)).differentiableAt smTop_ne_zero).mul
        ((contDiff_dx (hys_cd z.1 z.2)).differentiable smTop_ne_zero z₀)
    have hdw_y : DifferentiableAt ℝ (fun u => wFun D u * dy (ys z.1 z.2) u) z₀ :=
      ((hw_cd_O.contDiffAt (hO_open.mem_nhds hz₀)).differentiableAt smTop_ne_zero).mul
        ((contDiff_dy (hys_cd z.1 z.2)).differentiable smTop_ne_zero z₀)
    rw [dx_eq_fderiv (hdw_x.congr_of_eventuallyEq hdx_ev), hdx_ev.fderiv_eq, ← dx_eq_fderiv hdw_x,
        dy_eq_fderiv (hdw_y.congr_of_eventuallyEq hdy_ev), hdy_ev.fderiv_eq, ← dy_eq_fderiv hdw_y,
        hys_pde z.1 z.2 z₀ hz_mem, hY_eq_loc z hz_mem]

end IntProj
end GeoFreeBdy
