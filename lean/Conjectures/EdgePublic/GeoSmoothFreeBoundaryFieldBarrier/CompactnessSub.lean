import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusSobolev
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusFourier
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorReg
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorRegGL
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessBootAux

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace Compact

open EL TorusH IntReg

/-! ### Part 1: Ball wrappers for weak `L²` compactness, Rellich, and pointwise norm limits -/

lemma isFiniteMeasure_ball (z₀ : ℂ) (r : ℝ) : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private lemma memLp_sqIoc_of_cont {f : ℂ → ℂ} (hf : Continuous f) (z₀ : ℂ) {R : ℝ} (hR : 0 < R) :
    MemLp f 2 (volume.restrict (sqIoc z₀ R)) := by
  have hcl : IsCompact (Metric.closedBall z₀ (2 * R)) := isCompact_closedBall z₀ (2 * R)
  have hsub : sqIoc z₀ R ⊆ Metric.closedBall z₀ (2 * R) := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hre : |z.re - z₀.re| ≤ R := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
    have him : |z.im - z₀.im| ≤ R := abs_le.mpr ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
    have hsq : ‖z - z₀‖ ^ 2 = (z.re - z₀.re) ^ 2 + (z.im - z₀.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pow_two]
    nlinarith [norm_nonneg (z - z₀), hR, sq_abs (z.re - z₀.re), sq_abs (z.im - z₀.im),
      pow_le_pow_left₀ (abs_nonneg _) hre 2, pow_le_pow_left₀ (abs_nonneg _) him 2]
  have : IsFiniteMeasure (volume.restrict (sqIoc z₀ R)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (measure_mono hsub).trans_lt hcl.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hcl.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_mem (sqIoc_measurableSet z₀ R)).mono fun z hz => hM z (hsub hz))

private lemma memLp_indicator_sqIoc {S : Set ℂ} (hSo : IsOpen S) {z_c : ℂ} {R : ℝ}
    (_hS_sub : S ⊆ sqIoc z_c R) {u : ℂ → ℂ} (hu : MemLp u 2 (volume.restrict S)) :
    MemLp (S.indicator u) 2 (volume.restrict (sqIoc z_c R)) := by
  have hm : AEStronglyMeasurable (S.indicator u) (volume.restrict (sqIoc z_c R)) :=
    ((aestronglyMeasurable_indicator_iff hSo.measurableSet).mpr hu.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  refine (memLp_norm_iff hm).mp ((memLp_two_iff_integrable_sq hm.norm).mpr ?_)
  have hi : Integrable (fun z => ‖u z‖ ^ 2) (volume.restrict S) := hu.norm.integrable_sq
  have hi_ind : Integrable (S.indicator fun z => ‖u z‖ ^ 2) volume :=
    (integrable_indicator_iff hSo.measurableSet).mpr hi
  refine hi_ind.integrableOn.congr_fun (fun z _ => ?_) (sqIoc_measurableSet z_c R)
  by_cases hz : z ∈ S <;> simp [hz]

/-- Weak `L²` sequential compactness on any open set `S ⊆ ball z_c R` (`R > 0`). -/
lemma weak_l2_subseq_on {S : Set ℂ} (hSo : IsOpen S) {z_c : ℂ} {R : ℝ} (hR : 0 < R)
    (hS_sub : S ⊆ Metric.ball z_c R)
    {u : ℕ → ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n, MemLp (u n) 2 (volume.restrict S))
    (hbd : ∀ n, ∫ z in S, ‖u n z‖ ^ 2 ≤ C) :
    ∃ (φ : ℕ → ℕ) (u₀ : ℂ → ℂ),
      StrictMono φ ∧
      MemLp u₀ 2 (volume.restrict S) ∧
      (∫ z in S, ‖u₀ z‖ ^ 2 ≤ C) ∧
      (∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict S) →
        Tendsto (fun n => ∫ z in S, u (φ n) z * starRingEnd ℂ (g z)) atTop
          (𝓝 (∫ z in S, u₀ z * starRingEnd ℂ (g z)))) := by
  have hS_sq : S ⊆ sqIoc z_c R := hS_sub.trans (ball_subset_sqIoc z_c R)
  let extU : ℕ → ℝ × ℝ → ℂ := fun n p => S.indicator (u n) (toC_sq z_c R p)
  have hsc_pos : 0 < (Real.pi / R) ^ 2 := by positivity
  have hext_lp : ∀ n, MemLp (extU n) 2 μT2 := fun n =>
    memLp_toC_sq hR (memLp_indicator_sqIoc hSo hS_sq (hu n))
  have hext_bd : ∀ n, ∫ p, ‖extU n p‖ ^ 2 ∂μT2 ≤ (Real.pi / R) ^ 2 * C := fun n => by
    have hm := (memLp_indicator_sqIoc hSo hS_sq (hu n)).aestronglyMeasurable.norm.pow 2
    rw [show ∫ p, ‖extU n p‖ ^ 2 ∂μT2 = (Real.pi / R) ^ 2 * ∫ z in sqIoc z_c R, ‖S.indicator (u n) z‖ ^ 2 by
          simpa [smul_eq_mul] using integral_toC_sq_eq (z₀ := z_c) hR (fun z => ‖S.indicator (u n) z‖ ^ 2) hm,
        setIntegral_subset_of_zero (sqIoc_measurableSet z_c R) hSo.measurableSet hS_sq
          (fun z _ hz => by simp [Set.indicator_of_notMem hz]),
        show ∫ z in S, ‖S.indicator (u n) z‖ ^ 2 = ∫ z in S, ‖u n z‖ ^ 2 from
          setIntegral_congr_fun hSo.measurableSet (fun z hz => by rw [Set.indicator_of_mem hz])]
    exact mul_le_mul_of_nonneg_left (hbd n) hsc_pos.le
  obtain ⟨φ, f, hφ, hf_bd, _, hf_weak⟩ := torus_weak_l2_subseq (mul_nonneg hsc_pos.le hC) hext_lp hext_bd
  let f_mk : ℝ × ℝ → ℂ := (Lp.memLp f).aestronglyMeasurable.mk f
  have hf_sm : StronglyMeasurable f_mk := (Lp.memLp f).aestronglyMeasurable.stronglyMeasurable_mk
  have hf_ae : (f : ℝ × ℝ → ℂ) =ᵐ[μT2] f_mk := (Lp.memLp f).aestronglyMeasurable.ae_eq_mk
  let u₀ : ℂ → ℂ := fun z => f_mk (ofC_sq z_c R z)
  have hu₀_sm : StronglyMeasurable u₀ := hf_sm.comp_measurable (contDiff_ofC_sq z_c R).continuous.measurable
  have hu₀_sq_int : IntegrableOn (fun z => ‖u₀ z‖ ^ 2) (sqIoc z_c R) := by
    have hf_sq : Integrable (fun p => ‖u₀ (toC_sq z_c R p)‖ ^ 2) μT2 :=
      ((Lp.memLp f).ae_eq hf_ae).norm.integrable_sq.congr
        (Filter.Eventually.of_forall fun p => by simp only [u₀, ofC_toC_sq hR p])
    have hme_c : Measurable (toC_sq z_c R) := (continuous_toC_sq z_c R).measurable
    have hsm : Integrable (fun z => ‖u₀ z‖ ^ 2) (Measure.map (toC_sq z_c R) μT2) :=
      (integrable_map_measure (hu₀_sm.norm.aestronglyMeasurable.pow 2 |>.mono_ac
        (by rw [map_toC_sq hR])) hme_c.aemeasurable).mpr hf_sq
    rw [map_toC_sq hR] at hsm
    exact (integrable_smul_measure (by positivity : ENNReal.ofReal ((Real.pi / R) ^ 2) ≠ 0) ENNReal.ofReal_ne_top).mp hsm
  have hu₀_lp : MemLp u₀ 2 (volume.restrict S) :=
    (memLp_norm_iff hu₀_sm.aestronglyMeasurable).mp
      ((memLp_two_iff_integrable_sq hu₀_sm.norm.aestronglyMeasurable).mpr (hu₀_sq_int.mono_set hS_sq))
  have hu₀_bd : ∫ z in S, ‖u₀ z‖ ^ 2 ≤ C := by
    have h1 := integral_toC_sq_eq (z₀ := z_c) hR (fun z => ‖u₀ z‖ ^ 2) (hu₀_sm.norm.aestronglyMeasurable.pow 2)
    have h1' : ∫ p, ‖f p‖ ^ 2 ∂μT2 = (Real.pi / R) ^ 2 * ∫ z in sqIoc z_c R, ‖u₀ z‖ ^ 2 := by
      have hae_eq : ∫ p, ‖f p‖ ^ 2 ∂μT2 = ∫ p, ‖f_mk p‖ ^ 2 ∂μT2 :=
        integral_congr_ae (hf_ae.mono fun p hp => by simp only [hp])
      have hfun : (fun p => ‖u₀ (toC_sq z_c R p)‖ ^ 2) = fun p => ‖f_mk p‖ ^ 2 := funext fun p => by dsimp [u₀]; rw [ofC_toC_sq hR p]
      rw [hfun, smul_eq_mul] at h1
      exact hae_eq.trans h1
    have hsq_le : ∫ z in sqIoc z_c R, ‖u₀ z‖ ^ 2 ≤ C :=
      le_of_mul_le_mul_left (h1'.symm.le.trans hf_bd) hsc_pos
    exact (setIntegral_mono_set hu₀_sq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hS_sq)).trans hsq_le
  refine ⟨φ, u₀, hφ, hu₀_lp, hu₀_bd, fun g hg => ?_⟩
  let extG : ℝ × ℝ → ℂ := fun p => S.indicator g (toC_sq z_c R p)
  have hextG_lp : MemLp extG 2 μT2 := memLp_toC_sq hR (memLp_indicator_sqIoc hSo hS_sq hg)
  have htr := (hf_weak extG hextG_lp).const_mul (((Real.pi / R) ^ 2 : ℝ) : ℂ)⁻¹
  have hsc_ne : (((Real.pi / R) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsc_pos.ne'
  have hpair_eq : ∀ {w : ℂ → ℂ}, MemLp w 2 (volume.restrict S) →
      (((Real.pi / R) ^ 2 : ℝ) : ℂ)⁻¹ * ∫ p, S.indicator w (toC_sq z_c R p) * starRingEnd ℂ (extG p) ∂μT2 =
      ∫ z in S, w z * starRingEnd ℂ (g z) := fun {w} hw => by
    have hm_w := (memLp_indicator_sqIoc hSo hS_sq hw).aestronglyMeasurable
    have hm_g := (memLp_indicator_sqIoc hSo hS_sq hg).aestronglyMeasurable
    have h := integral_toC_sq_eq (z₀ := z_c) hR (fun z => S.indicator w z * starRingEnd ℂ (S.indicator g z))
      (hm_w.mul (Complex.continuous_conj.comp_aestronglyMeasurable hm_g))
    rw [show (∫ p, S.indicator w (toC_sq z_c R p) * starRingEnd ℂ (extG p) ∂μT2) =
        (((Real.pi / R) ^ 2 : ℝ) : ℂ) * ∫ z in sqIoc z_c R, S.indicator w z * starRingEnd ℂ (S.indicator g z) by
          simpa [extG, Complex.real_smul] using h,
        ← mul_assoc, inv_mul_cancel₀ hsc_ne, one_mul,
        setIntegral_subset_of_zero (sqIoc_measurableSet z_c R) hSo.measurableSet hS_sq
          (fun z _ hz => by simp [Set.indicator_of_notMem hz]),
        show ∫ z in S, S.indicator w z * starRingEnd ℂ (S.indicator g z) = ∫ z in S, w z * starRingEnd ℂ (g z) from
          setIntegral_congr_fun hSo.measurableSet (fun z hz => by rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz])]
  have hlim_eq : (((Real.pi / R) ^ 2 : ℝ) : ℂ)⁻¹ * ∫ p, f p * starRingEnd ℂ (extG p) ∂μT2 =
      ∫ z in S, u₀ z * starRingEnd ℂ (g z) := by
    have hae_eq : ∫ p, f p * starRingEnd ℂ (extG p) ∂μT2 = ∫ p, f_mk p * starRingEnd ℂ (extG p) ∂μT2 :=
      integral_congr_ae (hf_ae.mono fun p hp => by simp only [hp])
    have h1 := integral_toC_sq_eq (z₀ := z_c) hR (fun z => u₀ z * starRingEnd ℂ (S.indicator g z))
      (hu₀_sm.aestronglyMeasurable.mul (Complex.continuous_conj.comp_aestronglyMeasurable (memLp_indicator_sqIoc hSo hS_sq hg).aestronglyMeasurable))
    have h1' : ∫ p, f_mk p * starRingEnd ℂ (extG p) ∂μT2 =
        (((Real.pi / R) ^ 2 : ℝ) : ℂ) * ∫ z in sqIoc z_c R, u₀ z * starRingEnd ℂ (S.indicator g z) := by
      have : (fun p => u₀ (toC_sq z_c R p) * starRingEnd ℂ (S.indicator g (toC_sq z_c R p))) =
          fun p => f_mk p * starRingEnd ℂ (extG p) := funext fun p => by dsimp [u₀, extG]; rw [ofC_toC_sq hR p]
      rwa [this, Complex.real_smul] at h1
    rw [hae_eq, h1', ← mul_assoc, inv_mul_cancel₀ hsc_ne, one_mul,
        setIntegral_subset_of_zero (sqIoc_measurableSet z_c R) hSo.measurableSet hS_sq
          (fun z _ hz => by simp [Set.indicator_of_notMem hz]),
        show ∫ z in S, u₀ z * starRingEnd ℂ (S.indicator g z) = ∫ z in S, u₀ z * starRingEnd ℂ (g z) from
          setIntegral_congr_fun hSo.measurableSet (fun z hz => by rw [Set.indicator_of_mem hz])]
  rw [hlim_eq] at htr
  exact htr.congr fun n => hpair_eq (hu (φ n))

/-- Real-valued weak `L²` sequential compactness on a bounded open set `S ⊆ ball z_c R`. -/
lemma weak_l2_subseq_on_real {S : Set ℂ} (hSo : IsOpen S) {z_c : ℂ} {R : ℝ} (hR : 0 < R)
    (hS_sub : S ⊆ Metric.ball z_c R)
    {u : ℕ → ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n, MemLp (u n) 2 (volume.restrict S))
    (hbd : ∀ n, ∫ z in S, u n z ^ 2 ≤ C) :
    ∃ (φ : ℕ → ℕ) (u₀ : ℂ → ℝ),
      StrictMono φ ∧
      MemLp u₀ 2 (volume.restrict S) ∧
      (∫ z in S, u₀ z ^ 2 ≤ C) ∧
      (∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict S) →
        Tendsto (fun n => ∫ z in S, u (φ n) z * g z) atTop (𝓝 (∫ z in S, u₀ z * g z))) := by
  obtain ⟨φ, w₀, hφ, hw₀_lp, hw₀_bd, hweak⟩ := weak_l2_subseq_on hSo hR hS_sub hC
    (u := fun n z => (u n z : ℂ))
    (fun n => Complex.ofRealCLM.comp_memLp' (hu n))
    (fun n => by simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hbd n)
  let u₀ : ℂ → ℝ := fun z => (w₀ z).re
  have hu₀_lp : MemLp u₀ 2 (volume.restrict S) := Complex.reCLM.comp_memLp' hw₀_lp
  have hu₀_bd : ∫ z in S, u₀ z ^ 2 ≤ C := by
    refine le_trans (integral_mono hu₀_lp.integrable_sq hw₀_lp.norm.integrable_sq fun z => ?_) hw₀_bd
    dsimp [u₀]; have h := Complex.abs_re_le_norm (w₀ z)
    have := pow_le_pow_left₀ (abs_nonneg _) h 2; rwa [sq_abs] at this
  refine ⟨φ, u₀, hφ, hu₀_lp, hu₀_bd, fun g hg => ?_⟩
  have hw := hweak (fun z => (g z : ℂ)) (Complex.ofRealCLM.comp_memLp' hg)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hw
  have hlim_eq : (∫ z in S, w₀ z * starRingEnd ℂ (g z : ℂ)).re = ∫ z in S, u₀ z * g z := by
    have hi : IntegrableOn (fun z => w₀ z * starRingEnd ℂ (g z : ℂ)) S :=
      hw₀_lp.integrable_mul (by
        have hgl := Complex.ofRealCLM.comp_memLp' hg
        exact hgl.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hgl.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun _ => by simp))
    have hc : ∫ z in S, (w₀ z * starRingEnd ℂ (g z : ℂ)).re = (∫ z in S, w₀ z * starRingEnd ℂ (g z : ℂ)).re :=
      Complex.reCLM.integral_comp_comm hi
    rw [← hc]
    exact setIntegral_congr_fun hSo.measurableSet fun z _ => by simp [u₀]
  have hre' : Tendsto (fun n => (∫ z in S, (u (φ n) z : ℂ) * starRingEnd ℂ (g z : ℂ)).re) atTop
      (𝓝 (∫ z in S, u₀ z * g z)) := by rwa [← hlim_eq]
  refine hre'.congr fun n => ?_
  have h : (∫ z in S, (u (φ n) z : ℂ) * starRingEnd ℂ (g z : ℂ)) = ((∫ z in S, u (φ n) z * g z : ℝ) : ℂ) := by
    rw [show (fun z => (u (φ n) z : ℂ) * starRingEnd ℂ (g z : ℂ)) =
        fun z => ((u (φ n) z * g z : ℝ) : ℂ) from funext fun _ => by simp]
    exact integral_ofReal
  rw [h, Complex.ofReal_re]

/-- Rellich-Kondrachov compactness on `ball z₀ r` (`0 < r < R`) for smooth functions `u n`
    with uniformly bounded `H¹(ball z₀ R)` norm. -/
private lemma rellich_ball_comb {z₀ : ℂ} {R sc Mζ : ℝ} {u ux uy : ℂ → ℂ} {ζ : ℂ → ℝ}
    (hpt0 : ∀ z ∈ Metric.ball z₀ R, ‖(ζ z : ℂ) * u z‖ ^ 2 ≤ Mζ ^ 2 * ‖u z‖ ^ 2)
    (hptx : ∀ z ∈ Metric.ball z₀ R, ‖(ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z‖ ^ 2 ≤ 2 * Mζ ^ 2 * (‖ux z‖ ^ 2 + ‖u z‖ ^ 2))
    (hpty : ∀ z ∈ Metric.ball z₀ R, ‖(ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z‖ ^ 2 ≤ 2 * Mζ ^ 2 * (‖uy z‖ ^ 2 + ‖u z‖ ^ 2))
    (hi0 : IntegrableOn (fun z => ‖(ζ z : ℂ) * u z‖ ^ 2) (Metric.ball z₀ R))
    (hix : IntegrableOn (fun z => ‖(ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z‖ ^ 2) (Metric.ball z₀ R))
    (hiy : IntegrableOn (fun z => ‖(ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z‖ ^ 2) (Metric.ball z₀ R))
    (hi_tot : IntegrableOn (fun z => ‖u z‖ ^ 2 + ‖ux z‖ ^ 2 + ‖uy z‖ ^ 2) (Metric.ball z₀ R)) :
    (∫ z in Metric.ball z₀ R, ‖(ζ z : ℂ) * u z‖ ^ 2) +
      sc ^ 2 * ((∫ z in Metric.ball z₀ R, ‖(ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z‖ ^ 2) +
                (∫ z in Metric.ball z₀ R, ‖(ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z‖ ^ 2)) ≤
      4 * (1 + sc ^ 2) * Mζ ^ 2 * ∫ z in Metric.ball z₀ R, (‖u z‖ ^ 2 + ‖ux z‖ ^ 2 + ‖uy z‖ ^ 2) := by
  have hi_xy : IntegrableOn (fun z => sc ^ 2 * (‖(ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z‖ ^ 2 +
      ‖(ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z‖ ^ 2)) (Metric.ball z₀ R) :=
    (hix.add hiy).const_mul (sc ^ 2)
  have h1 : (∫ z in Metric.ball z₀ R, ‖(ζ z : ℂ) * u z‖ ^ 2) +
      sc ^ 2 * ((∫ z in Metric.ball z₀ R, ‖(ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z‖ ^ 2) +
                (∫ z in Metric.ball z₀ R, ‖(ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z‖ ^ 2)) =
      ∫ z in Metric.ball z₀ R, (‖(ζ z : ℂ) * u z‖ ^ 2 +
        sc ^ 2 * (‖(ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z‖ ^ 2 +
                  ‖(ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z‖ ^ 2)) := by
    rw [integral_add hi0 hi_xy, integral_const_mul, integral_add hix hiy]
  rw [h1, ← integral_const_mul]
  refine setIntegral_mono_on (hi0.add hi_xy) (hi_tot.const_mul (4 * (1 + sc ^ 2) * Mζ ^ 2))
    Metric.isOpen_ball.measurableSet fun z hz => ?_
  have h0 := hpt0 z hz; have hx := hptx z hz; have hy := hpty z hz
  have hsum : ‖(ζ z : ℂ) * ux z + (dx ζ z : ℂ) * u z‖ ^ 2 + ‖(ζ z : ℂ) * uy z + (dy ζ z : ℂ) * u z‖ ^ 2 ≤
      4 * Mζ ^ 2 * (‖u z‖ ^ 2 + ‖ux z‖ ^ 2 + ‖uy z‖ ^ 2) := by
    nlinarith [hx, hy, sq_nonneg Mζ, sq_nonneg ‖u z‖, sq_nonneg ‖ux z‖, sq_nonneg ‖uy z‖]
  have h2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg sc)
  nlinarith [h0, h2, sq_nonneg Mζ, sq_nonneg ‖u z‖, sq_nonneg ‖ux z‖, sq_nonneg ‖uy z‖]

private lemma rellich_ball_wt_eq {z₀ : ℂ} {R : ℝ} (hR_pos : 0 < R)
    {u ux uy : ℂ → ℂ} {ζ : ℂ → ℝ}
    (hu_cd : ContDiff ℝ smTop u) (hux_eq : ∀ z, ux z = deriv (fun t : ℝ => u (z + (t : ℂ))) 0)
    (huy_eq : ∀ z, uy z = deriv (fun t : ℝ => u (z + Complex.I * (t : ℂ))) 0)
    (hu_lp : MemLp u 2 (volume.restrict (Metric.ball z₀ R)))
    (hux_lp : MemLp ux 2 (volume.restrict (Metric.ball z₀ R)))
    (huy_lp : MemLp uy 2 (volume.restrict (Metric.ball z₀ R)))
    (hζ_cd : ContDiff ℝ smTop ζ) (hζ_cs : HasCompactSupport ζ) (hζ_ts : tsupport ζ ⊆ Metric.ball z₀ R)
    (k : ℤ × ℤ) :
    let sc : ℝ := R / Real.pi
    wt k * ‖fcoeff2 (fun p => (ζ (toC_sq z₀ R p) : ℂ) * u (toC_sq z₀ R p)) k‖ ^ 2 =
      ‖fcoeff2 (fun p => (ζ (toC_sq z₀ R p) : ℂ) * u (toC_sq z₀ R p)) k‖ ^ 2 +
      sc ^ 2 * (‖fcoeff2 (fun p => (ζ (toC_sq z₀ R p) : ℂ) * ux (toC_sq z₀ R p) + (dx ζ (toC_sq z₀ R p) : ℂ) * u (toC_sq z₀ R p)) k‖ ^ 2 +
                ‖fcoeff2 (fun p => (ζ (toC_sq z₀ R p) : ℂ) * uy (toC_sq z₀ R p) + (dy ζ (toC_sq z₀ R p) : ℂ) * u (toC_sq z₀ R p)) k‖ ^ 2) := by
  intro sc
  have hsc_pos : 0 < sc := div_pos hR_pos Real.pi_pos
  have hwg : HasWeakGrad (Metric.ball z₀ R) u ux uy := by
    have h0_φ : ∀ (φ : ℂ → ℝ), tsupport φ ⊆ Metric.ball z₀ R → ∀ z, z ∉ Metric.ball z₀ R → φ z = 0 :=
      fun φ hts z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hts hm)
    constructor
    · intro φ hφ hcs hts
      have hibp := integral_mul_dx_univ_c hu_cd hφ hcs
      simp_rw [← hux_eq] at hibp
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z₀ R) (f := fun z => u z * (dx φ z : ℂ))
            fun z hz => by rw [dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hz (hts hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw), Complex.ofReal_zero, mul_zero],
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z₀ R) (f := fun z => ux z * (φ z : ℂ))
            fun z hz => by rw [h0_φ φ hts z hz, Complex.ofReal_zero, mul_zero]] at hibp
      exact hibp
    · intro φ hφ hcs hts
      have hibp := integral_mul_dy_univ_c hu_cd hφ hcs
      simp_rw [← huy_eq] at hibp
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z₀ R) (f := fun z => u z * (dy φ z : ℂ))
            fun z hz => by rw [dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hz (hts hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw), Complex.ofReal_zero, mul_zero],
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z₀ R) (f := fun z => uy z * (φ z : ℂ))
            fun z hz => by rw [h0_φ φ hts z hz, Complex.ofReal_zero, mul_zero]] at hibp
      exact hibp
  obtain ⟨hx, hy⟩ := fcoeff2_weak_deriv_mul hR_pos hwg hu_lp hux_lp huy_lp hζ_cd hζ_cs hζ_ts k
  rw [hx, hy, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, one_mul, one_mul, Complex.norm_intCast, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsc_pos.le)]
  unfold wt
  have h1 : |((k.1 : ℤ) : ℝ)| ^ 2 = (k.1 : ℝ) ^ 2 := sq_abs _
  have h2 : |((k.2 : ℤ) : ℝ)| ^ 2 = (k.2 : ℝ) ^ 2 := sq_abs _
  rw [mul_pow, mul_pow, mul_pow, mul_pow, h1, h2]
  field_simp [hsc_pos.ne']; ring

lemma rellich_ball_subseq {z₀ : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {u : ℕ → ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n, ContDiff ℝ smTop (u n))
    (hbd : ∀ n, ∫ z in Metric.ball z₀ R,
      (‖u n z‖ ^ 2 + ‖deriv (fun t : ℝ => u n (z + (t : ℂ))) 0‖ ^ 2 +
        ‖deriv (fun t : ℝ => u n (z + Complex.I * (t : ℂ))) 0‖ ^ 2) ≤ C) :
    ∃ (φ : ℕ → ℕ) (u₀ : ℂ → ℂ),
      StrictMono φ ∧
      MemLp u₀ 2 (volume.restrict (Metric.ball z₀ r)) ∧
      Tendsto (fun n => ∫ z in Metric.ball z₀ r, ‖u (φ n) z - u₀ z‖ ^ 2) atTop (𝓝 0) := by
  have hR_pos : 0 < R := hr.trans hR
  let sc : ℝ := R / Real.pi
  have hsc_pos : 0 < sc := div_pos hR_pos Real.pi_pos
  obtain ⟨ζ, hζ_cd, hζ_cs, hζ_one, _, hζ_ts⟩ := exists_radial_cutoff z₀ hr hR
  obtain ⟨Mζ0, hMζ0⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hζ_cd.continuous.continuousOn
  obtain ⟨Mdx0, hMdx0⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn (contDiff_dx hζ_cd).continuous.continuousOn
  obtain ⟨Mdy0, hMdy0⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn (contDiff_dy hζ_cd).continuous.continuousOn
  let Mζ : ℝ := max (max Mζ0 0) (max (max Mdx0 0) (max Mdy0 0))
  have hMζ_nn : 0 ≤ Mζ := (le_max_right _ _).trans (le_max_left _ _)
  have hζ_bd : ∀ z ∈ Metric.ball z₀ R, |ζ z| ≤ Mζ ∧ |dx ζ z| ≤ Mζ ∧ |dy ζ z| ≤ Mζ := fun z hz =>
    ⟨(by simpa [Real.norm_eq_abs] using hMζ0 z (Metric.ball_subset_closedBall hz) : |ζ z| ≤ Mζ0).trans ((le_max_left _ _).trans (le_max_left _ _)),
     (by simpa [Real.norm_eq_abs] using hMdx0 z (Metric.ball_subset_closedBall hz) : |dx ζ z| ≤ Mdx0).trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
     (by simpa [Real.norm_eq_abs] using hMdy0 z (Metric.ball_subset_closedBall hz) : |dy ζ z| ≤ Mdy0).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
  let ux : ℕ → ℂ → ℂ := fun n z => deriv (fun t : ℝ => u n (z + (t : ℂ))) 0
  let uy : ℕ → ℂ → ℂ := fun n z => deriv (fun t : ℝ => u n (z + Complex.I * (t : ℂ))) 0
  let G : ℕ → ℝ × ℝ → ℂ := fun n p => (ζ (toC_sq z₀ R p) : ℂ) * u n (toC_sq z₀ R p)
  let Gx : ℕ → ℝ × ℝ → ℂ := fun n p =>
    (ζ (toC_sq z₀ R p) : ℂ) * ux n (toC_sq z₀ R p) + (dx ζ (toC_sq z₀ R p) : ℂ) * u n (toC_sq z₀ R p)
  let Gy : ℕ → ℝ × ℝ → ℂ := fun n p =>
    (ζ (toC_sq z₀ R p) : ℂ) * uy n (toC_sq z₀ R p) + (dy ζ (toC_sq z₀ R p) : ℂ) * u n (toC_sq z₀ R p)
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball z₀ R)) := isFiniteMeasure_ball z₀ R
  have hlp_b : ∀ {f : ℂ → ℂ}, Continuous f → MemLp f 2 (volume.restrict (Metric.ball z₀ R)) := fun {f} hf => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable M
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => hM z (Metric.ball_subset_closedBall hz))
  have hux_c : ∀ n, Continuous (ux n) := fun n => by
    have : ux n = fun z => fderiv ℝ (u n) z 1 := funext fun z => deriv_x_eq_fderiv ((hu n).differentiable smTop_ne_zero z)
    rw [this]; exact ((hu n).continuous_fderiv smTop_ne_zero).clm_apply continuous_const
  have huy_c : ∀ n, Continuous (uy n) := fun n => by
    have : uy n = fun z => fderiv ℝ (u n) z Complex.I := funext fun z => deriv_y_eq_fderiv ((hu n).differentiable smTop_ne_zero z)
    rw [this]; exact ((hu n).continuous_fderiv smTop_ne_zero).clm_apply continuous_const
  have hG_lp : ∀ n, MemLp (G n) 2 μT2 := fun n =>
    memLp_toC_sq hR_pos (memLp_sqIoc_of_cont
      ((Complex.continuous_ofReal.comp hζ_cd.continuous).mul (hu n).continuous) z₀ hR_pos)
  have hGx_lp : ∀ n, MemLp (Gx n) 2 μT2 := fun n =>
    memLp_toC_sq hR_pos (memLp_sqIoc_of_cont
      (((Complex.continuous_ofReal.comp hζ_cd.continuous).mul (hux_c n)).add
       ((Complex.continuous_ofReal.comp (contDiff_dx hζ_cd).continuous).mul (hu n).continuous)) z₀ hR_pos)
  have hGy_lp : ∀ n, MemLp (Gy n) 2 μT2 := fun n =>
    memLp_toC_sq hR_pos (memLp_sqIoc_of_cont
      (((Complex.continuous_ofReal.comp hζ_cd.continuous).mul (huy_c n)).add
       ((Complex.continuous_ofReal.comp (contDiff_dy hζ_cd).continuous).mul (hu n).continuous)) z₀ hR_pos)
  have hwt_eq : ∀ n k, wt k * ‖fcoeff2 (G n) k‖ ^ 2 =
      ‖fcoeff2 (G n) k‖ ^ 2 + sc ^ 2 * (‖fcoeff2 (Gx n) k‖ ^ 2 + ‖fcoeff2 (Gy n) k‖ ^ 2) := fun n k =>
    rellich_ball_wt_eq hR_pos (hu n) (fun _ => rfl) (fun _ => rfl)
      (hlp_b (hu n).continuous) (hlp_b (hux_c n)) (hlp_b (huy_c n)) hζ_cd hζ_cs hζ_ts k
  have hH1_sum : ∀ n, InHs 1 (fcoeff2 (G n)) := fun n => by
    have hs := ((hasSum_sq_fcoeff2 (hG_lp n)).summable.add
      (((hasSum_sq_fcoeff2 (hGx_lp n)).summable.add (hasSum_sq_fcoeff2 (hGy_lp n)).summable).mul_left (sc ^ 2)))
    exact hs.congr fun k => by rw [pow_one, hwt_eq n k]
  let C_H1 : ℝ := (twoPi ^ 2)⁻¹ * (Real.pi / R) ^ 2 * (4 * (1 + sc ^ 2) * Mζ ^ 2) * C
  have hCH1_nn : 0 ≤ C_H1 := by positivity
  have hH1_bd : ∀ n, ∑' k, wt k * ‖fcoeff2 (G n) k‖ ^ 2 ≤ C_H1 := fun n => by
    have hsum_eq : ∑' k, wt k * ‖fcoeff2 (G n) k‖ ^ 2 =
        (twoPi ^ 2)⁻¹ * (Real.pi / R) ^ 2 *
          ((∫ z in Metric.ball z₀ R, ‖(ζ z : ℂ) * u n z‖ ^ 2) +
           sc ^ 2 * ((∫ z in Metric.ball z₀ R, ‖(ζ z : ℂ) * ux n z + (dx ζ z : ℂ) * u n z‖ ^ 2) +
                     (∫ z in Metric.ball z₀ R, ‖(ζ z : ℂ) * uy n z + (dy ζ z : ℂ) * u n z‖ ^ 2))) := by
      have h0 := (hasSum_sq_fcoeff2 (hG_lp n)).tsum_eq
      have h1 := (hasSum_sq_fcoeff2 (hGx_lp n)).tsum_eq
      have h2 := (hasSum_sq_fcoeff2 (hGy_lp n)).tsum_eq
      have hts := ((hasSum_sq_fcoeff2 (hG_lp n)).summable.tsum_add
        (((hasSum_sq_fcoeff2 (hGx_lp n)).summable.add (hasSum_sq_fcoeff2 (hGy_lp n)).summable).mul_left (sc ^ 2)))
      rw [show (fun k => wt k * ‖fcoeff2 (G n) k‖ ^ 2) = fun k =>
            ‖fcoeff2 (G n) k‖ ^ 2 + sc ^ 2 * (‖fcoeff2 (Gx n) k‖ ^ 2 + ‖fcoeff2 (Gy n) k‖ ^ 2) from funext (hwt_eq n),
          hts, tsum_mul_left, (hasSum_sq_fcoeff2 (hGx_lp n)).summable.tsum_add (hasSum_sq_fcoeff2 (hGy_lp n)).summable,
          h0, h1, h2]
      have hpull : ∀ {F : ℂ → ℂ}, Continuous F → (∀ z, z ∉ Metric.ball z₀ R → F z = 0) →
          ∫ p, ‖F (toC_sq z₀ R p)‖ ^ 2 ∂μT2 = (Real.pi / R) ^ 2 * ∫ z in Metric.ball z₀ R, ‖F z‖ ^ 2 := fun {F} hFc hF0 => by
        have h := integral_toC_sq_eq (z₀ := z₀) hR_pos (fun z => ‖F z‖ ^ 2) (hFc.norm.pow 2).aestronglyMeasurable
        rw [smul_eq_mul, setIntegral_subset_of_zero (sqIoc_measurableSet z₀ R) Metric.isOpen_ball.measurableSet
          (ball_subset_sqIoc z₀ R) fun z _ hz => by rw [hF0 z hz, norm_zero]; simp] at h
        exact h
      have hG_eq := hpull (F := fun z => (ζ z : ℂ) * u n z) ((Complex.continuous_ofReal.comp hζ_cd.continuous).mul (hu n).continuous)
        (fun z hz => by rw [image_eq_zero_of_notMem_tsupport fun hm => hz (hζ_ts hm)]; simp)
      have hGx_eq := hpull (F := fun z => (ζ z : ℂ) * ux n z + (dx ζ z : ℂ) * u n z)
        (((Complex.continuous_ofReal.comp hζ_cd.continuous).mul (hux_c n)).add
          ((Complex.continuous_ofReal.comp (contDiff_dx hζ_cd).continuous).mul (hu n).continuous))
        (fun z hz => by rw [image_eq_zero_of_notMem_tsupport fun hm => hz (hζ_ts hm),
          image_eq_zero_of_notMem_tsupport fun hm => hz (hζ_ts (tsupport_dx_subset ζ hm))]; simp)
      have hGy_eq := hpull (F := fun z => (ζ z : ℂ) * uy n z + (dy ζ z : ℂ) * u n z)
        (((Complex.continuous_ofReal.comp hζ_cd.continuous).mul (huy_c n)).add
          ((Complex.continuous_ofReal.comp (contDiff_dy hζ_cd).continuous).mul (hu n).continuous))
        (fun z hz => by rw [image_eq_zero_of_notMem_tsupport fun hm => hz (hζ_ts hm),
          image_eq_zero_of_notMem_tsupport fun hm => hz (hζ_ts (tsupport_dy_subset ζ hm))]; simp)
      change (twoPi ^ 2)⁻¹ * ∫ p, ‖((ζ (toC_sq z₀ R p) : ℂ) * u n (toC_sq z₀ R p))‖ ^ 2 ∂μT2 +
        sc ^ 2 * ((twoPi ^ 2)⁻¹ * ∫ p, ‖(ζ (toC_sq z₀ R p) : ℂ) * ux n (toC_sq z₀ R p) + (dx ζ (toC_sq z₀ R p) : ℂ) * u n (toC_sq z₀ R p)‖ ^ 2 ∂μT2 +
                  (twoPi ^ 2)⁻¹ * ∫ p, ‖(ζ (toC_sq z₀ R p) : ℂ) * uy n (toC_sq z₀ R p) + (dy ζ (toC_sq z₀ R p) : ℂ) * u n (toC_sq z₀ R p)‖ ^ 2 ∂μT2) = _
      rw [hG_eq, hGx_eq, hGy_eq]; ring
    rw [hsum_eq]
    have hpt0 : ∀ z ∈ Metric.ball z₀ R, ‖(ζ z : ℂ) * u n z‖ ^ 2 ≤ Mζ ^ 2 * ‖u n z‖ ^ 2 := fun z hz => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hζ_bd z hz).1 2) (sq_nonneg _)
    have hptx : ∀ z ∈ Metric.ball z₀ R, ‖(ζ z : ℂ) * ux n z + (dx ζ z : ℂ) * u n z‖ ^ 2 ≤
        2 * Mζ ^ 2 * (‖ux n z‖ ^ 2 + ‖u n z‖ ^ 2) := fun z hz => by
      have ht := norm_add_le ((ζ z : ℂ) * ux n z) ((dx ζ z : ℂ) * u n z)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at ht
      have h1 : |ζ z| ≤ Mζ := (hζ_bd z hz).1; have h2 : |dx ζ z| ≤ Mζ := (hζ_bd z hz).2.1
      have ht' : ‖(ζ z : ℂ) * ux n z + (dx ζ z : ℂ) * u n z‖ ≤ Mζ * (‖ux n z‖ + ‖u n z‖) := by
        nlinarith [norm_nonneg (ux n z), norm_nonneg (u n z)]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) ht' 2
      nlinarith [hsq, sq_nonneg (‖ux n z‖ - ‖u n z‖), sq_nonneg Mζ]
    have hpty : ∀ z ∈ Metric.ball z₀ R, ‖(ζ z : ℂ) * uy n z + (dy ζ z : ℂ) * u n z‖ ^ 2 ≤
        2 * Mζ ^ 2 * (‖uy n z‖ ^ 2 + ‖u n z‖ ^ 2) := fun z hz => by
      have ht := norm_add_le ((ζ z : ℂ) * uy n z) ((dy ζ z : ℂ) * u n z)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at ht
      have h1 : |ζ z| ≤ Mζ := (hζ_bd z hz).1; have h2 : |dy ζ z| ≤ Mζ := (hζ_bd z hz).2.2
      have ht' : ‖(ζ z : ℂ) * uy n z + (dy ζ z : ℂ) * u n z‖ ≤ Mζ * (‖uy n z‖ + ‖u n z‖) := by
        nlinarith [norm_nonneg (uy n z), norm_nonneg (u n z)]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) ht' 2
      nlinarith [hsq, sq_nonneg (‖uy n z‖ - ‖u n z‖), sq_nonneg Mζ]
    have hi_tot : IntegrableOn (fun z => ‖u n z‖ ^ 2 + ‖ux n z‖ ^ 2 + ‖uy n z‖ ^ 2) (Metric.ball z₀ R) :=
      (((hlp_b (hu n).continuous).norm.integrable_sq).add ((hlp_b (hux_c n)).norm.integrable_sq)).add
        ((hlp_b (huy_c n)).norm.integrable_sq)
    have hcomb : (∫ z in Metric.ball z₀ R, ‖(ζ z : ℂ) * u n z‖ ^ 2) +
        sc ^ 2 * ((∫ z in Metric.ball z₀ R, ‖(ζ z : ℂ) * ux n z + (dx ζ z : ℂ) * u n z‖ ^ 2) +
                  (∫ z in Metric.ball z₀ R, ‖(ζ z : ℂ) * uy n z + (dy ζ z : ℂ) * u n z‖ ^ 2)) ≤
        4 * (1 + sc ^ 2) * Mζ ^ 2 * ∫ z in Metric.ball z₀ R, (‖u n z‖ ^ 2 + ‖ux n z‖ ^ 2 + ‖uy n z‖ ^ 2) := by
      have hi0 : IntegrableOn (fun z => ‖(ζ z : ℂ) * u n z‖ ^ 2) (Metric.ball z₀ R) :=
        (hlp_b ((Complex.continuous_ofReal.comp hζ_cd.continuous).mul (hu n).continuous)).norm.integrable_sq
      have hix : IntegrableOn (fun z => ‖(ζ z : ℂ) * ux n z + (dx ζ z : ℂ) * u n z‖ ^ 2) (Metric.ball z₀ R) :=
        (hlp_b (((Complex.continuous_ofReal.comp hζ_cd.continuous).mul (hux_c n)).add
          ((Complex.continuous_ofReal.comp (contDiff_dx hζ_cd).continuous).mul (hu n).continuous))).norm.integrable_sq
      have hiy : IntegrableOn (fun z => ‖(ζ z : ℂ) * uy n z + (dy ζ z : ℂ) * u n z‖ ^ 2) (Metric.ball z₀ R) :=
        (hlp_b (((Complex.continuous_ofReal.comp hζ_cd.continuous).mul (huy_c n)).add
          ((Complex.continuous_ofReal.comp (contDiff_dy hζ_cd).continuous).mul (hu n).continuous))).norm.integrable_sq
      exact rellich_ball_comb hpt0 hptx hpty hi0 hix hiy hi_tot
    have hc1 : 0 ≤ (twoPi ^ 2)⁻¹ * (Real.pi / R) ^ 2 := by positivity
    calc (twoPi ^ 2)⁻¹ * (Real.pi / R) ^ 2 * _
        ≤ (twoPi ^ 2)⁻¹ * (Real.pi / R) ^ 2 * (4 * (1 + sc ^ 2) * Mζ ^ 2 * ∫ z in Metric.ball z₀ R, (‖u n z‖ ^ 2 + ‖ux n z‖ ^ 2 + ‖uy n z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcomb hc1
      _ = (twoPi ^ 2)⁻¹ * (Real.pi / R) ^ 2 * (4 * (1 + sc ^ 2) * Mζ ^ 2) *
            ∫ z in Metric.ball z₀ R, (‖u n z‖ ^ 2 + ‖ux n z‖ ^ 2 + ‖uy n z‖ ^ 2) := by ring
      _ ≤ C_H1 := mul_le_mul_of_nonneg_left (hbd n) (by positivity)
  obtain ⟨φ, f, hφ, hf_t⟩ := torus_l2_rellich hCH1_nn hG_lp hH1_bd hH1_sum
  let f_mk : ℝ × ℝ → ℂ := (Lp.memLp f).aestronglyMeasurable.mk f
  have hf_sm : StronglyMeasurable f_mk := (Lp.memLp f).aestronglyMeasurable.stronglyMeasurable_mk
  have hf_ae : (f : ℝ × ℝ → ℂ) =ᵐ[μT2] f_mk := (Lp.memLp f).aestronglyMeasurable.ae_eq_mk
  let u₀ : ℂ → ℂ := fun z => f_mk (ofC_sq z₀ R z)
  have hu₀_sm : StronglyMeasurable u₀ := hf_sm.comp_measurable (contDiff_ofC_sq z₀ R).continuous.measurable
  have hu₀_lp : MemLp u₀ 2 (volume.restrict (Metric.ball z₀ r)) := by
    have hsq : IntegrableOn (fun z => ‖u₀ z‖ ^ 2) (sqIoc z₀ R) := by
      have hf_sq : Integrable (fun p => ‖u₀ (toC_sq z₀ R p)‖ ^ 2) μT2 :=
        ((Lp.memLp f).ae_eq hf_ae).norm.integrable_sq.congr
          (Filter.Eventually.of_forall fun p => by simp only [u₀, ofC_toC_sq hR_pos p])
      have hsm : Integrable (fun z => ‖u₀ z‖ ^ 2) (Measure.map (toC_sq z₀ R) μT2) :=
        (integrable_map_measure (hu₀_sm.norm.aestronglyMeasurable.pow 2 |>.mono_ac
          (by rw [map_toC_sq hR_pos]))
          (continuous_toC_sq z₀ R).aemeasurable).mpr hf_sq
      rw [map_toC_sq hR_pos] at hsm
      exact (integrable_smul_measure (by positivity : ENNReal.ofReal ((Real.pi / R) ^ 2) ≠ 0) ENNReal.ofReal_ne_top).mp hsm
    exact (memLp_norm_iff hu₀_sm.aestronglyMeasurable).mp
      ((memLp_two_iff_integrable_sq hu₀_sm.norm.aestronglyMeasurable).mpr
        (hsq.mono_set ((Metric.ball_subset_ball hR.le).trans (ball_subset_sqIoc z₀ R))))
  refine ⟨φ, u₀, hφ, hu₀_lp, ?_⟩
  have hsc_pos : 0 < (Real.pi / R) ^ 2 := by positivity
  have hbound : ∀ n, ∫ z in Metric.ball z₀ r, ‖u (φ n) z - u₀ z‖ ^ 2 ≤
      ((Real.pi / R) ^ 2)⁻¹ * ∫ p, ‖G (φ n) p - f p‖ ^ 2 ∂μT2 := fun n => by
    have heq_f : ∫ p, ‖G (φ n) p - f p‖ ^ 2 ∂μT2 =
        (Real.pi / R) ^ 2 * ∫ z in sqIoc z₀ R, ‖(ζ z : ℂ) * u (φ n) z - u₀ z‖ ^ 2 := by
      have hae_eq : ∫ p, ‖G (φ n) p - f p‖ ^ 2 ∂μT2 = ∫ p, ‖G (φ n) p - f_mk p‖ ^ 2 ∂μT2 :=
        integral_congr_ae (hf_ae.mono fun p hp => by simp only [hp])
      have h1 := integral_toC_sq_eq (z₀ := z₀) hR_pos (fun z => ‖(ζ z : ℂ) * u (φ n) z - u₀ z‖ ^ 2)
        ((((Complex.continuous_ofReal.comp hζ_cd.continuous).mul (hu (φ n)).continuous).aestronglyMeasurable.sub
          hu₀_sm.aestronglyMeasurable).norm.pow 2)
      have hfun : (fun p => ‖(ζ (toC_sq z₀ R p) : ℂ) * u (φ n) (toC_sq z₀ R p) - u₀ (toC_sq z₀ R p)‖ ^ 2) =
          fun p => ‖G (φ n) p - f_mk p‖ ^ 2 := funext fun p => by simp only [G, u₀, ofC_toC_sq hR_pos p]
      rw [hfun, smul_eq_mul] at h1
      exact hae_eq.trans h1
    rw [heq_f, ← mul_assoc, inv_mul_cancel₀ hsc_pos.ne', one_mul]
    have hi_sq : IntegrableOn (fun z => ‖(ζ z : ℂ) * u (φ n) z - u₀ z‖ ^ 2) (sqIoc z₀ R) := by
      have h1 := ((hG_lp (φ n)).sub ((Lp.memLp f).ae_eq hf_ae)).norm.integrable_sq
      have h2 : Integrable (fun p => ‖(ζ (toC_sq z₀ R p) : ℂ) * u (φ n) (toC_sq z₀ R p) - u₀ (toC_sq z₀ R p)‖ ^ 2) μT2 :=
        h1.congr (Filter.Eventually.of_forall fun p => by simp only [G, u₀, ofC_toC_sq hR_pos p, Pi.sub_apply])
      have hm_d : AEStronglyMeasurable (fun z => ‖(ζ z : ℂ) * u (φ n) z - u₀ z‖ ^ 2) (volume.restrict (sqIoc z₀ R)) :=
        (((Complex.continuous_ofReal.comp hζ_cd.continuous).mul (hu (φ n)).continuous).aestronglyMeasurable.sub
          hu₀_sm.aestronglyMeasurable).norm.pow 2
      have hsm : Integrable (fun z => ‖(ζ z : ℂ) * u (φ n) z - u₀ z‖ ^ 2) (Measure.map (toC_sq z₀ R) μT2) :=
        (integrable_map_measure (hm_d.mono_ac (by rw [map_toC_sq hR_pos]; exact Measure.smul_absolutelyContinuous))
          (continuous_toC_sq z₀ R).aemeasurable).mpr h2
      rw [map_toC_sq hR_pos] at hsm
      exact (integrable_smul_measure (by positivity : ENNReal.ofReal ((Real.pi / R) ^ 2) ≠ 0) ENNReal.ofReal_ne_top).mp hsm
    have hsub := setIntegral_mono_set hi_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall ((Metric.ball_subset_ball hR.le).trans (ball_subset_sqIoc z₀ R)))
    refine (le_of_eq ?_).trans hsub
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
    rw [hζ_one z (by have h := Metric.mem_ball.mp hz; rw [dist_eq_norm] at h; exact h.le), Complex.ofReal_one, one_mul]
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hbound
    (by simpa using hf_t.const_mul ((Real.pi / R) ^ 2)⁻¹)

/-- If `u n → u₀` in `L²(S)` and `‖u n‖ ≤ M` a.e. on `S`, then `‖u₀‖ ≤ M` a.e. on `S`. -/
lemma ae_norm_le_of_l2_tendsto {S : Set ℂ} (hS : MeasurableSet S) {M : ℝ} (hM : 0 ≤ M)
    {u : ℕ → ℂ → ℂ} {u₀ : ℂ → ℂ}
    (hu_l2 : ∀ n, MemLp (u n) 2 (volume.restrict S)) (hu0_l2 : MemLp u₀ 2 (volume.restrict S))
    (hbd : ∀ n, ∀ᵐ z ∂(volume.restrict S), ‖u n z‖ ≤ M)
    (ht : Tendsto (fun n => ∫ z in S, ‖u n z - u₀ z‖ ^ 2) atTop (𝓝 0)) :
    ∀ᵐ z ∂(volume.restrict S), ‖u₀ z‖ ≤ M := by
  let g : ℂ → ℝ := fun z => max (‖u₀ z‖ - M) 0
  have hg_nn : ∀ z, 0 ≤ g z := fun _ => le_max_right _ _
  have hg_l2 : MemLp g 2 (volume.restrict S) :=
    hu0_l2.norm.mono' ((hu0_l2.norm.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun z => by
        dsimp [g]; rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [norm_nonneg (u₀ z)]) (norm_nonneg _))
  have hsq_le : ∀ n, ∫ z in S, g z ^ 2 ≤ Real.sqrt (∫ z in S, ‖u n z - u₀ z‖ ^ 2) * Real.sqrt (∫ z in S, g z ^ 2) := fun n => by
    have hpt : ∀ᵐ z ∂(volume.restrict S), g z ^ 2 ≤ ‖u n z - u₀ z‖ * g z :=
      (hbd n).mono fun z hz => by
        dsimp [g]; by_cases h : ‖u₀ z‖ ≤ M
        · rw [max_eq_right (by linarith)]; simp
        · push Not at h; rw [max_eq_left (by linarith)]
          have htri : ‖u₀ z‖ - M ≤ ‖u n z - u₀ z‖ := by
            have := norm_sub_norm_le (u₀ z) (u n z); rw [norm_sub_rev] at this; linarith
          nlinarith [htri, h]
    have hi_lhs : IntegrableOn (fun z => g z ^ 2) S := hg_l2.integrable_sq
    have hi_rhs : IntegrableOn (fun z => ‖u n z - u₀ z‖ * g z) S :=
      ((hu_l2 n).sub hu0_l2).norm.integrable_mul hg_l2
    have hhold := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) (μ := volume.restrict S)
      (by constructor <;> norm_num) ((hu_l2 n).sub hu0_l2).norm hg_l2
    have hr1 : (∫ z in S, ‖‖u n z - u₀ z‖‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z in S, ‖u n z - u₀ z‖ ^ 2) := by
      rw [show (fun z => ‖‖u n z - u₀ z‖‖ ^ (2 : ℝ)) = fun z => ‖u n z - u₀ z‖ ^ 2 from
        funext fun _ => by simp, Real.sqrt_eq_rpow]
    have hr2 : (∫ z in S, ‖g z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z in S, g z ^ 2) := by
      rw [show (fun z => ‖g z‖ ^ (2 : ℝ)) = fun z => g z ^ 2 from
        funext fun _ => by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs], Real.sqrt_eq_rpow]
    have hr2 : (∫ z in S, ‖g z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z in S, g z ^ 2) := by
      rw [show (fun z => ‖g z‖ ^ (2 : ℝ)) = fun z => g z ^ 2 from
        funext fun _ => by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs], Real.sqrt_eq_rpow]
    have hhold' : ∫ z in S, ‖‖(u n - u₀) z‖‖ * ‖g z‖ ≤
        Real.sqrt (∫ z in S, ‖u n z - u₀ z‖ ^ 2) * Real.sqrt (∫ z in S, g z ^ 2) := by
      have hh := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) (μ := volume.restrict S)
        (by constructor <;> norm_num) ((hu_l2 n).sub hu0_l2).norm hg_l2
      simpa only [Real.rpow_two, norm_norm, Pi.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow] using hh
    have heq_r : ∫ z in S, ‖u n z - u₀ z‖ * g z = ∫ z in S, ‖‖(u n - u₀) z‖‖ * ‖g z‖ :=
      setIntegral_congr_fun hS fun z _ => by simp [Real.norm_eq_abs, abs_of_nonneg (hg_nn z)]
    exact (integral_mono_ae hi_lhs hi_rhs hpt).trans (heq_r.le.trans hhold')
  have h0 : ∫ z in S, g z ^ 2 ≤ 0 := by
    have ht0 : Tendsto (fun n => Real.sqrt (∫ z in S, ‖u n z - u₀ z‖ ^ 2) * Real.sqrt (∫ z in S, g z ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp ht).mul_const (Real.sqrt (∫ z in S, g z ^ 2))
    exact ge_of_tendsto ht0 (Filter.Eventually.of_forall hsq_le)
  have heq0 : ∫ z in S, g z ^ 2 = 0 := le_antisymm h0 (integral_nonneg fun _ => sq_nonneg _)
  exact ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hg_l2.integrable_sq).mp heq0).mono fun z hz => by
    dsimp only [Pi.pow_apply, Pi.zero_apply] at hz
    have hgz : g z = 0 := by nlinarith only [hz, hg_nn z]
    linarith [(le_max_left (‖u₀ z‖ - M) 0).trans_eq hgz]

/-! ### Part 2: Local Biot–Savart Coulomb gauge on any compactly contained ball `closedBall z₀ R ⊆ Ω` -/

private lemma continuous_sum_e2 (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) :
    Continuous (fun p => ∑ k ∈ s, c k * e2 k p) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a t ha ih =>
    exact (((continuous_const (y := c a)).mul (contDiff_e2 a).continuous).add ih).congr fun p => by
      simp only [Finset.sum_insert ha, Pi.add_apply, Pi.mul_apply]

private lemma contDiff_sum_e2 (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) :
    ContDiff ℝ smTop (fun p => ∑ k ∈ s, c k * e2 k p) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact contDiff_const
  | @insert a t ha ih =>
    simpa only [Finset.sum_insert ha] using (contDiff_const.mul (contDiff_e2 a)).add ih

private lemma integrable_sum_e2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → α → ℂ) (hf : ∀ j ∈ s, Integrable (f j) μ) :
    Integrable (fun p => ∑ j ∈ s, f j p) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun p => by simp only [Finset.sum_insert ha, Pi.add_apply])

private lemma integral_sum_e2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → α → ℂ) (hf : ∀ j ∈ s, Integrable (f j) μ) :
    ∫ p, ∑ j ∈ s, f j p ∂μ = ∑ j ∈ s, ∫ p, f j p ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ht_i : Integrable (fun p => ∑ j ∈ t, f j p) μ :=
      integrable_sum_e2 t f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t)) ht_i,
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma deriv_e2_ofC_x {z_Ω : ℂ} {r_big : ℝ} (hrb_pos : 0 < r_big) (k : ℤ × ℤ) (z : ℂ) :
    deriv (fun t : ℝ => e2 k (ofC_sq z_Ω r_big (z + (t : ℂ)))) 0 =
      ((r_big / Real.pi : ℝ) : ℂ)⁻¹ * (Complex.I * (k.1 : ℂ) * e2 k (ofC_sq z_Ω r_big z)) := by
  let sc : ℝ := r_big / Real.pi
  have hfst : HasDerivAt (fun t : ℝ => (ofC_sq z_Ω r_big (z + (t : ℂ))).1) sc⁻¹ 0 := by
    have : (fun t : ℝ => (ofC_sq z_Ω r_big (z + (t : ℂ))).1) = fun t : ℝ => (Real.pi + (Real.pi / r_big) * (z - z_Ω).re) + (Real.pi / r_big) * t :=
      funext fun t => by simp [ofC_sq]; ring
    rw [this]
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (Real.pi / r_big)).const_add (Real.pi + (Real.pi / r_big) * (z - z_Ω).re)
    exact h.congr_deriv (by dsimp [sc]; field_simp [hrb_pos.ne', Real.pi_pos.ne'])
  have hsnd : ∀ t : ℝ, (ofC_sq z_Ω r_big (z + (t : ℂ))).2 = (ofC_sq z_Ω r_big z).2 := fun t => by simp [ofC_sq]
  have hx0 : (ofC_sq z_Ω r_big (z + ((0 : ℝ) : ℂ))).1 = (ofC_sq z_Ω r_big z).1 := by simp [ofC_sq]
  have hd1 := hasDerivAt_e1 k.1 (ofC_sq z_Ω r_big (z + ((0 : ℝ) : ℂ))).1
  have hd := (hd1.scomp (0 : ℝ) hfst).mul_const (e1 k.2 (ofC_sq z_Ω r_big z).2)
  have heq : (fun t : ℝ => e2 k (ofC_sq z_Ω r_big (z + (t : ℂ)))) =
      (fun t : ℝ => (e1 k.1 ∘ fun s : ℝ => (ofC_sq z_Ω r_big (z + (s : ℂ))).1) t * e1 k.2 (ofC_sq z_Ω r_big z).2) :=
    funext fun t => by unfold e2; rw [hsnd t]; rfl
  rw [heq]; exact hd.deriv.trans (by rw [hx0]; unfold e2; simp [Complex.real_smul, sc]; ring)

private lemma deriv_e2_ofC_y {z_Ω : ℂ} {r_big : ℝ} (hrb_pos : 0 < r_big) (k : ℤ × ℤ) (z : ℂ) :
    deriv (fun t : ℝ => e2 k (ofC_sq z_Ω r_big (z + Complex.I * (t : ℂ)))) 0 =
      ((r_big / Real.pi : ℝ) : ℂ)⁻¹ * (Complex.I * (k.2 : ℂ) * e2 k (ofC_sq z_Ω r_big z)) := by
  let sc : ℝ := r_big / Real.pi
  have hsnd : HasDerivAt (fun t : ℝ => (ofC_sq z_Ω r_big (z + Complex.I * (t : ℂ))).2) sc⁻¹ 0 := by
    have : (fun t : ℝ => (ofC_sq z_Ω r_big (z + Complex.I * (t : ℂ))).2) = fun t : ℝ => (Real.pi + (Real.pi / r_big) * (z - z_Ω).im) + (Real.pi / r_big) * t :=
      funext fun t => by simp [ofC_sq]; ring
    rw [this]
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (Real.pi / r_big)).const_add (Real.pi + (Real.pi / r_big) * (z - z_Ω).im)
    exact h.congr_deriv (by dsimp [sc]; field_simp [hrb_pos.ne', Real.pi_pos.ne'])
  have hfst : ∀ t : ℝ, (ofC_sq z_Ω r_big (z + Complex.I * (t : ℂ))).1 = (ofC_sq z_Ω r_big z).1 := fun t => by simp [ofC_sq]
  have hy0 : (ofC_sq z_Ω r_big (z + Complex.I * ((0 : ℝ) : ℂ))).2 = (ofC_sq z_Ω r_big z).2 := by simp [ofC_sq]
  have hd2 := hasDerivAt_e1 k.2 (ofC_sq z_Ω r_big (z + Complex.I * ((0 : ℝ) : ℂ))).2
  have hd := (hd2.scomp (0 : ℝ) hsnd).const_mul (e1 k.1 (ofC_sq z_Ω r_big z).1)
  have heq : (fun t : ℝ => e2 k (ofC_sq z_Ω r_big (z + Complex.I * (t : ℂ)))) =
      (fun t : ℝ => e1 k.1 (ofC_sq z_Ω r_big z).1 * (e1 k.2 ∘ fun s : ℝ => (ofC_sq z_Ω r_big (z + Complex.I * (s : ℂ))).2) t) :=
    funext fun t => by unfold e2; rw [hfst t]; rfl
  rw [heq]; exact hd.deriv.trans (by rw [hy0]; unfold e2; simp [Complex.real_smul, sc]; ring)

private lemma memLp_box_sum_ball {z₀ z_Ω : ℂ} {R r_big : ℝ} (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) :
    MemLp (fun z => ∑ k ∈ s, c k * e2 k (ofC_sq z_Ω r_big z)) 2 (volume.restrict (Metric.ball z₀ R)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ R)) := isFiniteMeasure_ball z₀ R
  have hc : Continuous (fun z => ∑ k ∈ s, c k * e2 k (ofC_sq z_Ω r_big z)) :=
    (continuous_sum_e2 s c).comp (contDiff_ofC_sq z_Ω r_big).continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable M
    ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => hM z (Metric.ball_subset_closedBall hz))

private lemma deriv_ofReal_x {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (z : ℂ) :
    deriv (fun t : ℝ => (f (z + (t : ℂ)) : ℂ)) 0 = (dx f z : ℂ) := by
  have hd : HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (dx f z) 0 :=
    ((hf.differentiable smTop_ne_zero (z + ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt 0
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z)).congr_deriv
      (by rw [Complex.ofReal_zero, add_zero, ← dx_eq_fderiv (hf.differentiable smTop_ne_zero z)])
  have hcomp : HasDerivAt (fun t : ℝ => (f (z + (t : ℂ)) : ℂ)) (dx f z : ℂ) 0 :=
    (Complex.ofRealCLM.hasFDerivAt (x := f (z + ((0 : ℝ) : ℂ)))).comp_hasDerivAt 0 hd
  exact hcomp.deriv

private lemma deriv_ofReal_y {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (z : ℂ) :
    deriv (fun t : ℝ => (f (z + Complex.I * (t : ℂ)) : ℂ)) 0 = (dy f z : ℂ) := by
  have hd : HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (dy f z) 0 :=
    ((hf.differentiable smTop_ne_zero (z + Complex.I * ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt 0
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I |>.const_add z)).congr_deriv
      (by rw [Complex.ofReal_zero, mul_zero, add_zero, ← dy_eq_fderiv (hf.differentiable smTop_ne_zero z)])
  have hcomp : HasDerivAt (fun t : ℝ => (f (z + Complex.I * (t : ℂ)) : ℂ)) (dy f z : ℂ) 0 :=
    (Complex.ofRealCLM.hasFDerivAt (x := f (z + Complex.I * ((0 : ℝ) : ℂ)))).comp_hasDerivAt 0 hd
  exact hcomp.deriv

private lemma torus_H1_ball_bound {Ω : Set ℂ} {z_Ω z₀ : ℂ} {R_Ω r_big R : ℝ}
    (hrb_pos : 0 < r_big) (hR : 0 < R)
    (hΩ_sub : Ω ⊆ Metric.ball z_Ω R_Ω) (hrb_ge : R_Ω < r_big)
    (hcl_Ω : Metric.closedBall z₀ R ⊆ Ω)
    {Aj : Lp ℂ 2 μT2} {Aj_sm Uj : ℂ → ℝ}
    (hAj_H1 : InHs 1 (fcoeff2 Aj))
    (hAj_ae : Aj_sm =ᵐ[volume.restrict Ω] (fun z => (r_big / Real.pi) * (Aj (ofC_sq z_Ω r_big z)).re))
    (hUj_eq : ∀ z ∈ Metric.ball z₀ R, Uj z = Aj_sm z)
    (hUj_cd : ContDiff ℝ smTop Uj) :
    let sc : ℝ := r_big / Real.pi
    ∫ z in Metric.ball z₀ R, (Uj z ^ 2 + dx Uj z ^ 2 + dy Uj z ^ 2) ≤
      twoPi ^ 2 * (sc ^ 4 + sc ^ 2) * ∑' k, wt k * ‖fcoeff2 Aj k‖ ^ 2 := by
  intro sc
  have hsc_pos : 0 < sc := div_pos hrb_pos Real.pi_pos
  have hAj_sum : Summable (fun k => wt k * ‖fcoeff2 Aj k‖ ^ 2) := hAj_H1.congr fun k => by rw [pow_one]
  have h0_sum : Summable (fun k => ‖fcoeff2 Aj k‖ ^ 2) := (hasSum_sq_fcoeff2 (Lp.memLp Aj)).summable
  have h1_sum : Summable (fun k : ℤ × ℤ => ‖Complex.I * (k.1 : ℂ) * fcoeff2 Aj k‖ ^ 2) :=
    hAj_sum.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (by unfold wt; linarith [sq_nonneg (k.2 : ℝ)]) (sq_nonneg _)
  have h2_sum : Summable (fun k : ℤ × ℤ => ‖Complex.I * (k.2 : ℂ) * fcoeff2 Aj k‖ ^ 2) :=
    hAj_sum.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (by unfold wt; linarith [sq_nonneg (k.1 : ℝ)]) (sq_nonneg _)
  obtain ⟨D1, hD1_fc, _⟩ := torus_l2_of_ell2 h1_sum
  obtain ⟨D2, hD2_fc, _⟩ := torus_l2_of_ell2 h2_sum
  let d1_mk := (Lp.memLp D1).aestronglyMeasurable.mk D1
  let d2_mk := (Lp.memLp D2).aestronglyMeasurable.mk D2
  let A_mk := (Lp.memLp Aj).aestronglyMeasurable.mk Aj
  have hd1_sm : StronglyMeasurable d1_mk := (Lp.memLp D1).aestronglyMeasurable.stronglyMeasurable_mk
  have hd2_sm : StronglyMeasurable d2_mk := (Lp.memLp D2).aestronglyMeasurable.stronglyMeasurable_mk
  have hA_sm : StronglyMeasurable A_mk := (Lp.memLp Aj).aestronglyMeasurable.stronglyMeasurable_mk
  have hd1_ae : (D1 : ℝ × ℝ → ℂ) =ᵐ[μT2] d1_mk := (Lp.memLp D1).aestronglyMeasurable.ae_eq_mk
  have hd2_ae : (D2 : ℝ × ℝ → ℂ) =ᵐ[μT2] d2_mk := (Lp.memLp D2).aestronglyMeasurable.ae_eq_mk
  have hA_ae : (Aj : ℝ × ℝ → ℂ) =ᵐ[μT2] A_mk := (Lp.memLp Aj).aestronglyMeasurable.ae_eq_mk
  have hR_sub_sq : Metric.ball z₀ R ⊆ sqIoc z_Ω r_big :=
    (Metric.ball_subset_closedBall.trans (hcl_Ω.trans hΩ_sub)).trans ((Metric.ball_subset_ball hrb_ge.le).trans (ball_subset_sqIoc z_Ω r_big))
  have hsc_inv : sc ^ 2 * (Real.pi / r_big) ^ 2 = 1 := by dsimp [sc]; field_simp [hrb_pos.ne', Real.pi_pos.ne']
  have hpull_int : ∀ {F : ℝ × ℝ → ℝ}, StronglyMeasurable F → (∀ p, 0 ≤ F p) → Integrable F μT2 →
      IntegrableOn (fun z => F (ofC_sq z_Ω r_big z)) (Metric.ball z₀ R) ∧
      ∫ z in Metric.ball z₀ R, F (ofC_sq z_Ω r_big z) ≤ sc ^ 2 * ∫ p, F p ∂μT2 := fun {F} hFm hFnn hFi => by
    have hF_c_m : AEStronglyMeasurable (fun z => F (ofC_sq z_Ω r_big z)) (volume.restrict (sqIoc z_Ω r_big)) :=
      (hFm.comp_measurable (contDiff_ofC_sq z_Ω r_big).continuous.measurable).aestronglyMeasurable
    have hsm : Integrable (fun z => F (ofC_sq z_Ω r_big z)) (Measure.map (toC_sq z_Ω r_big) μT2) :=
      (integrable_map_measure (hF_c_m.mono_ac (by rw [map_toC_sq hrb_pos]; exact Measure.smul_absolutelyContinuous))
        (continuous_toC_sq z_Ω r_big).aemeasurable).mpr (by
          show Integrable (fun p => F (ofC_sq z_Ω r_big (toC_sq z_Ω r_big p))) μT2
          simpa [ofC_toC_sq hrb_pos] using hFi)
    rw [map_toC_sq hrb_pos] at hsm
    have hsq_i : IntegrableOn (fun z => F (ofC_sq z_Ω r_big z)) (sqIoc z_Ω r_big) :=
      (integrable_smul_measure (by positivity : ENNReal.ofReal ((Real.pi / r_big) ^ 2) ≠ 0) ENNReal.ofReal_ne_top).mp hsm
    have hval := integral_toC_sq_eq (z₀ := z_Ω) hrb_pos (fun z => F (ofC_sq z_Ω r_big z)) hF_c_m
    simp_rw [ofC_toC_sq hrb_pos, smul_eq_mul] at hval
    have hsq_val : ∫ z in sqIoc z_Ω r_big, F (ofC_sq z_Ω r_big z) = sc ^ 2 * ∫ p, F p ∂μT2 := by
      have hm := congrArg (sc ^ 2 * ·) hval
      rw [← mul_assoc, hsc_inv, one_mul] at hm; exact hm.symm
    exact ⟨hsq_i.mono_set hR_sub_sq,
      (setIntegral_mono_set hsq_i (Filter.Eventually.of_forall fun z => hFnn _) (Filter.Eventually.of_forall hR_sub_sq)).trans_eq hsq_val⟩
  -- Pull back `Aj =ᵐ A_mk` from `μT2` to `ball z₀ R` via `integral_toC_sq_eq`
  have hA_p : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ R)), A_mk (ofC_sq z_Ω r_big z) = Aj (ofC_sq z_Ω r_big z) := by
    let F : ℝ × ℝ → ℝ := fun p => ‖Aj p - A_mk p‖
    have hF_m : AEStronglyMeasurable (fun z => F (ofC_sq z_Ω r_big z)) (volume.restrict (sqIoc z_Ω r_big)) := by
      have h1 : AEStronglyMeasurable F μT2 := ((Lp.aestronglyMeasurable Aj).sub hA_sm.aestronglyMeasurable).norm
      have hmap : Measure.map (ofC_sq z_Ω r_big) (volume.restrict (sqIoc z_Ω r_big)) =
          ENNReal.ofReal (sc ^ 2) • μT2 := by
        have hm_ofC : Measurable (ofC_sq z_Ω r_big) := (contDiff_ofC_sq z_Ω r_big).continuous.measurable
        have h1' := congrArg (Measure.map (ofC_sq z_Ω r_big)) (map_toC_sq (z₀ := z_Ω) hrb_pos)
        rw [Measure.map_map hm_ofC (continuous_toC_sq z_Ω r_big).measurable,
            show ofC_sq z_Ω r_big ∘ toC_sq z_Ω r_big = id from funext (ofC_toC_sq hrb_pos),
            Measure.map_id] at h1'
        have hsm_map : Measure.map (ofC_sq z_Ω r_big) (ENNReal.ofReal ((Real.pi / r_big) ^ 2) • volume.restrict (sqIoc z_Ω r_big)) =
            ENNReal.ofReal ((Real.pi / r_big) ^ 2) • Measure.map (ofC_sq z_Ω r_big) (volume.restrict (sqIoc z_Ω r_big)) := by
          ext s hs
          rw [Measure.map_apply hm_ofC hs, smul_apply, smul_apply, Measure.map_apply hm_ofC hs]
        rw [hsm_map] at h1'
        have hm := congrArg (ENNReal.ofReal (sc ^ 2) • ·) h1'
        rw [smul_smul, ← ENNReal.ofReal_mul (sq_nonneg sc), hsc_inv, ENNReal.ofReal_one, one_smul] at hm
        exact hm.symm
      exact h1.comp_quasiMeasurePreserving ⟨(contDiff_ofC_sq z_Ω r_big).continuous.measurable.aemeasurable, by
        rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
    have hval := integral_toC_sq_eq (z₀ := z_Ω) hrb_pos (fun z => F (ofC_sq z_Ω r_big z)) hF_m
    simp_rw [ofC_toC_sq hrb_pos, smul_eq_mul] at hval
    have h0 : ∫ p, F p ∂μT2 = 0 := integral_eq_zero_of_ae (hA_ae.mono fun p hp => by dsimp [F]; simp [hp])
    rw [h0] at hval
    have hsq0 : ∫ z in sqIoc z_Ω r_big, F (ofC_sq z_Ω r_big z) = 0 := by
      have := (mul_eq_zero.mp hval.symm).resolve_left (by positivity : (Real.pi / r_big) ^ 2 ≠ 0)
      exact this
    have hsq_i : IntegrableOn (fun z => F (ofC_sq z_Ω r_big z)) (sqIoc z_Ω r_big) := by
      have hsm : Integrable (fun z => F (ofC_sq z_Ω r_big z)) (Measure.map (toC_sq z_Ω r_big) μT2) :=
        (integrable_map_measure (hF_m.mono_ac (by rw [map_toC_sq hrb_pos]; exact Measure.smul_absolutelyContinuous))
          (continuous_toC_sq z_Ω r_big).aemeasurable).mpr (by
            show Integrable (fun p => F (ofC_sq z_Ω r_big (toC_sq z_Ω r_big p))) μT2
            simp_rw [ofC_toC_sq hrb_pos]
            exact integrable_zero _ _ _ |>.congr (hA_ae.symm.mono fun p hp => by dsimp [F]; simp [hp]))
      rw [map_toC_sq hrb_pos] at hsm
      exact (integrable_smul_measure (by positivity : ENNReal.ofReal ((Real.pi / r_big) ^ 2) ≠ 0) ENNReal.ofReal_ne_top).mp hsm
    have hae_sq : ∀ᵐ z ∂(volume.restrict (sqIoc z_Ω r_big)), F (ofC_sq z_Ω r_big z) = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hsq_i).mp hsq0
    have hae_b : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ R)), F (ofC_sq z_Ω r_big z) = 0 :=
      ae_mono (Measure.restrict_mono hR_sub_sq le_rfl) hae_sq
    exact hae_b.mono fun z hz => (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  -- `L²(μT2)` convergence of Fourier box finite sums
  let box : ℕ → Finset (ℤ × ℤ) := fun N => Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  let SN : ℕ → ℝ × ℝ → ℂ := fun N p => ∑ k ∈ box N, fcoeff2 Aj k * e2 k p
  let SNx : ℕ → ℝ × ℝ → ℂ := fun N p => ∑ k ∈ box N, (Complex.I * (k.1 : ℂ) * fcoeff2 Aj k) * e2 k p
  let SNy : ℕ → ℝ × ℝ → ℂ := fun N p => ∑ k ∈ box N, (Complex.I * (k.2 : ℂ) * fcoeff2 Aj k) * e2 k p
  have hSN_t : ∀ {c : ℤ × ℤ → ℂ} {L : Lp ℂ 2 μT2}, Summable (fun k => ‖c k‖ ^ 2) → (∀ k, fcoeff2 L k = c k) →
      Tendsto (fun N => ∫ p, ‖(∑ k ∈ box N, c k * e2 k p) - L p‖ ^ 2 ∂μT2) atTop (𝓝 0) := by
    intro c L hcs hLfc
    have hsq_N : ∀ N, ∫ p, ‖(∑ k ∈ box N, c k * e2 k p) - L p‖ ^ 2 ∂μT2 =
        twoPi ^ 2 * ∑' k, (if k ∈ box N then (0 : ℝ) else ‖c k‖ ^ 2) := fun N => by
      let pN : ℝ × ℝ → ℂ := fun p => ∑ k ∈ box N, c k * e2 k p
      have hpN_c : Continuous pN := continuous_sum_e2 (box N) c
      have hpN_lp : MemLp pN 2 μT2 := memLp_μT2_of_cont hpN_c
      have hfc_N : ∀ k, fcoeff2 pN k = if k ∈ box N then c k else 0 := fun k => by
        unfold fcoeff2 pN
        have hi : ∀ j ∈ box N, Integrable (fun p => c j * (e2 (-k) p * e2 j p)) μT2 := fun j _ =>
          integrable_μT2_of_cont (continuous_const.mul ((contDiff_e2 (-k)).continuous.mul (contDiff_e2 j).continuous))
        have hsum_i : ∫ p, e2 (-k) p * ∑ j ∈ box N, c j * e2 j p ∂μT2 =
            ∑ j ∈ box N, ∫ p, c j * (e2 (-k) p * e2 j p) ∂μT2 := by
          have h1 : (fun p => e2 (-k) p * ∑ j ∈ box N, c j * e2 j p) =
              fun p => ∑ j ∈ box N, c j * (e2 (-k) p * e2 j p) := funext fun p => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          rw [h1]; exact integral_sum_e2 (box N) (fun j p => c j * (e2 (-k) p * e2 j p)) hi
        rw [hsum_i, Finset.mul_sum]
        have hterm : ∀ j : ℤ × ℤ, ((twoPi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ p, c j * (e2 (-k) p * e2 j p) ∂μT2 =
            if j = k then c j else 0 := fun j => by
          rw [integral_const_mul, mul_left_comm]
          change c j * fcoeff2 (e2 j) k = _; rw [fcoeff2_e2 j k]; split_ifs <;> simp
        simp_rw [hterm]
        by_cases hk : k ∈ box N
        · rw [ite_eq_left hk, Finset.sum_ite_eq' (box N) k, ite_eq_left hk]
        · rw [ite_eq_right hk, Finset.sum_ite_eq' (box N) k, ite_eq_right hk]
      have hpar := (hasSum_sq_fcoeff2 (hpN_lp.sub (Lp.memLp L))).tsum_eq
      have hfc_d : ∀ k, ‖fcoeff2 (pN - L) k‖ ^ 2 = if k ∈ box N then (0 : ℝ) else ‖c k‖ ^ 2 := fun k => by
        change ‖fcoeff2 (fun p => pN p - L p) k‖ ^ 2 = _
        rw [fcoeff2_sub (hpN_lp.integrable one_le_two) ((Lp.memLp L).integrable one_le_two) k, hfc_N k, hLfc k]
        split_ifs <;> simp
      simp_rw [hfc_d] at hpar
      have hmul := congrArg (twoPi ^ 2 * ·) hpar
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 twoPi_pos.ne'), one_mul] at hmul
      exact hmul.symm
    simp_rw [hsq_N]
    have htail : Tendsto (fun N => ∑' k, (if k ∈ box N then (0 : ℝ) else ‖c k‖ ^ 2)) atTop (𝓝 0) := by
      have hsp : ∀ N, ∑' k, (if k ∈ box N then (0 : ℝ) else ‖c k‖ ^ 2) = (∑' k, ‖c k‖ ^ 2) - ∑ k ∈ box N, ‖c k‖ ^ 2 := fun N => by
        have hs1 : Summable (fun k => if k ∈ box N then ‖c k‖ ^ 2 else 0) := summable_of_ne_finset_zero (s := box N) fun k hk => by simp [hk]
        have hs2 : Summable (fun k => if k ∈ box N then (0 : ℝ) else ‖c k‖ ^ 2) := hcs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> simp)
        have h : (∑' k, if k ∈ box N then ‖c k‖ ^ 2 else 0) + (∑' k, if k ∈ box N then (0 : ℝ) else ‖c k‖ ^ 2) = ∑' k, ‖c k‖ ^ 2 :=
          (hs1.tsum_add hs2).symm.trans (tsum_congr fun k => by split_ifs <;> ring)
        have hsum1 : ∑' k, (if k ∈ box N then ‖c k‖ ^ 2 else 0) = ∑ k ∈ box N, ‖c k‖ ^ 2 :=
          (tsum_eq_sum (s := box N) fun k hk => by simp [hk]).trans (Finset.sum_congr rfl fun k hk => by simp [hk])
        linarith
      simp_rw [hsp]
      have hmono : Tendsto (fun N => ∑ k ∈ box N, ‖c k‖ ^ 2) atTop (𝓝 (∑' k, ‖c k‖ ^ 2)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hcs.hasSum ε hε
        let M := s.sup fun k => max k.1.natAbs k.2.natAbs
        refine ⟨M, fun N hN => ?_⟩
        have hss : s ⊆ box N := fun k hk => by
          have hle := (Finset.le_sup (f := fun k : ℤ × ℤ => max k.1.natAbs k.2.natAbs) hk).trans hN
          have h1 := (le_max_left _ _).trans hle; have h2 := (le_max_right _ _).trans hle
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        exact hs (box N) hss
      have hsub := (tendsto_const_nhds (x := ∑' k, ‖c k‖ ^ 2)).sub hmono
      rwa [sub_self] at hsub
    simpa using htail.const_mul (twoPi ^ 2)
  have hfin_b : IsFiniteMeasure (volume.restrict (Metric.ball z₀ R)) := isFiniteMeasure_ball z₀ R
  have hcs_b : ∀ {g h : ℂ → ℂ}, MemLp g 2 (volume.restrict (Metric.ball z₀ R)) → MemLp h 2 (volume.restrict (Metric.ball z₀ R)) →
      ‖∫ z in Metric.ball z₀ R, g z * h z‖ ≤ Real.sqrt (∫ z in Metric.ball z₀ R, ‖g z‖ ^ 2) * Real.sqrt (∫ z in Metric.ball z₀ R, ‖h z‖ ^ 2) := fun {g h} hg hh => by
    have hhold := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) (μ := volume.restrict (Metric.ball z₀ R))
      (by constructor <;> norm_num) hg hh
    have hr1 : (∫ z in Metric.ball z₀ R, ‖g z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z in Metric.ball z₀ R, ‖g z‖ ^ 2) := by
      simp_rw [Real.rpow_two, Real.sqrt_eq_rpow]
    have hr2 : (∫ z in Metric.ball z₀ R, ‖h z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z in Metric.ball z₀ R, ‖h z‖ ^ 2) := by
      simp_rw [Real.rpow_two, Real.sqrt_eq_rpow]
    rw [hr1, hr2] at hhold
    exact (norm_integral_le_integral_norm _).trans ((by simp_rw [norm_mul] : ∫ z in Metric.ball z₀ R, ‖g z * h z‖ = ∫ z in Metric.ball z₀ R, ‖g z‖ * ‖h z‖).le.trans hhold)
  -- Identify `dx Uj =ᵐ (d1_mk ∘ ofC_sq).re` and `dy Uj =ᵐ (d2_mk ∘ ofC_sq).re`
  have hderiv_ae : dx Uj =ᵐ[volume.restrict (Metric.ball z₀ R)] (fun z => (d1_mk (ofC_sq z_Ω r_big z)).re) ∧
      dy Uj =ᵐ[volume.restrict (Metric.ball z₀ R)] (fun z => (d2_mk (ofC_sq z_Ω r_big z)).re) := by
    have hmem_re : ∀ {M : Lp ℂ 2 μT2} {m : ℝ × ℝ → ℂ}, StronglyMeasurable m → (M : ℝ × ℝ → ℂ) =ᵐ[μT2] m →
        MemLp (fun z => ((m (ofC_sq z_Ω r_big z)).re : ℂ)) 2 (volume.restrict (Metric.ball z₀ R)) ∧
        MemLp (fun z => m (ofC_sq z_Ω r_big z)) 2 (volume.restrict (Metric.ball z₀ R)) := fun {M m} hm hae => by
      have hi := (hpull_int (hm.norm.pow 2) (fun _ => sq_nonneg _) (((Lp.memLp M).ae_eq hae).norm.integrable_sq)).1
      have hmc : MemLp (fun z => m (ofC_sq z_Ω r_big z)) 2 (volume.restrict (Metric.ball z₀ R)) :=
        (memLp_two_iff_integrable_sq_norm (hm.comp_measurable (contDiff_ofC_sq z_Ω r_big).continuous.measurable).aestronglyMeasurable).mpr hi
      have hmr : MemLp (fun z => ((m (ofC_sq z_Ω r_big z)).re : ℂ)) 2 (volume.restrict (Metric.ball z₀ R)) :=
        hmc.norm.mono' (Complex.continuous_ofReal.comp_stronglyMeasurable (Complex.continuous_re.comp_stronglyMeasurable
          (hm.comp_measurable (contDiff_ofC_sq z_Ω r_big).continuous.measurable))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ => by rw [Complex.norm_real]; exact Complex.abs_re_le_norm _)
      exact ⟨hmr, hmc⟩
    have ⟨hd1_re_lp, hd1_c_lp⟩ := hmem_re hd1_sm hd1_ae
    have ⟨hd2_re_lp, hd2_c_lp⟩ := hmem_re hd2_sm hd2_ae
    have ⟨_, hA_c_lp⟩ := hmem_re hA_sm hA_ae
    have hmem_c : ∀ {g : ℂ → ℝ}, Continuous g → MemLp (fun z => (g z : ℂ)) 2 (volume.restrict (Metric.ball z₀ R)) := fun {g} hg => by
      obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hg.continuousOn
      exact MemLp.of_bound (Complex.continuous_ofReal.comp hg).aestronglyMeasurable M
        ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
          change ‖(g z : ℂ)‖ ≤ M; rw [Complex.norm_real]; exact hM z (Metric.ball_subset_closedBall hz))
    have hdxU_b := hmem_c (contDiff_dx hUj_cd).continuous
    have hdyU_b := hmem_c (contDiff_dy hUj_cd).continuous
    have ht_pull : ∀ {c : ℤ × ℤ → ℂ} {L : Lp ℂ 2 μT2} {m : ℝ × ℝ → ℂ},
        Summable (fun k => ‖c k‖ ^ 2) → (∀ k, fcoeff2 L k = c k) → StronglyMeasurable m → (L : ℝ × ℝ → ℂ) =ᵐ[μT2] m →
        Tendsto (fun N => ∫ z in Metric.ball z₀ R, ‖(∑ k ∈ box N, c k * e2 k (ofC_sq z_Ω r_big z)) - m (ofC_sq z_Ω r_big z)‖ ^ 2) atTop (𝓝 0) :=
      fun {c L m} hcs hLfc hm hae =>
        squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun N => by
          have hpN_c : Continuous (fun p => ∑ k ∈ box N, c k * e2 k p) := continuous_sum_e2 (box N) c
          have hFm : StronglyMeasurable (fun p => ‖(∑ k ∈ box N, c k * e2 k p) - m p‖ ^ 2) :=
            (hpN_c.stronglyMeasurable.sub hm).norm.pow 2
          have hFi : Integrable (fun p => ‖(∑ k ∈ box N, c k * e2 k p) - m p‖ ^ 2) μT2 :=
            ((memLp_μT2_of_cont hpN_c).sub ((Lp.memLp L).ae_eq hae)).norm.integrable_sq
          have h := (hpull_int hFm (fun _ => sq_nonneg _) hFi).2
          have hae' : ∫ p, ‖(∑ k ∈ box N, c k * e2 k p) - m p‖ ^ 2 ∂μT2 =
              ∫ p, ‖(∑ k ∈ box N, c k * e2 k p) - L p‖ ^ 2 ∂μT2 :=
            integral_congr_ae (hae.symm.mono fun p hp => by simp only [hp])
          exact h.trans_eq (by rw [hae']))
          (by simpa only [mul_zero] using (hSN_t hcs hLfc).const_mul (sc ^ 2))
    have ht_U := ht_pull h0_sum (fun _ => rfl) hA_sm hA_ae
    have ht_1 := ht_pull h1_sum hD1_fc hd1_sm hd1_ae
    have ht_2 := ht_pull h2_sum hD2_fc hd2_sm hd2_ae
    have hdx_e2 : ∀ (k : ℤ × ℤ) (z : ℂ), deriv (fun t : ℝ => e2 k (ofC_sq z_Ω r_big (z + (t : ℂ)))) 0 =
        (sc : ℂ)⁻¹ * (Complex.I * (k.1 : ℂ) * e2 k (ofC_sq z_Ω r_big z)) := fun k z => deriv_e2_ofC_x hrb_pos k z
    have hdy_e2 : ∀ (k : ℤ × ℤ) (z : ℂ), deriv (fun t : ℝ => e2 k (ofC_sq z_Ω r_big (z + Complex.I * (t : ℂ)))) 0 =
        (sc : ℂ)⁻¹ * (Complex.I * (k.2 : ℂ) * e2 k (ofC_sq z_Ω r_big z)) := fun k z => deriv_e2_ofC_y hrb_pos k z
    have hsc_c_ne : (sc : ℂ) ≠ 0 := by exact_mod_cast hsc_pos.ne'
    have hSN_cd : ∀ N, ContDiff ℝ smTop (fun z => (sc : ℂ) * SN N (ofC_sq z_Ω r_big z)) := fun N =>
      contDiff_const.mul ((contDiff_sum_e2 (box N) (fcoeff2 Aj)).comp (contDiff_ofC_sq z_Ω r_big))
    have hSN_dx : ∀ N z, deriv (fun t : ℝ => (sc : ℂ) * SN N (ofC_sq z_Ω r_big (z + (t : ℂ)))) 0 = SNx N (ofC_sq z_Ω r_big z) := fun N z => by
      have hd_term : ∀ k : ℤ × ℤ, HasDerivAt (fun t : ℝ => (sc : ℂ) * (fcoeff2 Aj k * e2 k (ofC_sq z_Ω r_big (z + (t : ℂ)))))
          ((Complex.I * (k.1 : ℂ) * fcoeff2 Aj k) * e2 k (ofC_sq z_Ω r_big z)) 0 := fun k => by
        have h1 : DifferentiableAt ℝ (fun t : ℝ => e2 k (ofC_sq z_Ω r_big (z + (t : ℂ)))) 0 :=
          (((contDiff_e2 k).comp (contDiff_ofC_sq z_Ω r_big)).differentiable smTop_ne_zero _).comp (0 : ℝ)
            ((differentiableAt_const z).add Complex.ofRealCLM.differentiableAt)
        exact (((h1.hasDerivAt.congr_deriv (hdx_e2 k z)).const_mul (fcoeff2 Aj k)).const_mul (sc : ℂ)).congr_deriv
          (by field_simp [hsc_c_ne])
      have hsum_d : HasDerivAt (fun t : ℝ => ∑ k ∈ box N, (sc : ℂ) * (fcoeff2 Aj k * e2 k (ofC_sq z_Ω r_big (z + (t : ℂ)))))
          (∑ k ∈ box N, (Complex.I * (k.1 : ℂ) * fcoeff2 Aj k) * e2 k (ofC_sq z_Ω r_big z)) 0 :=
        HasDerivAt.fun_sum fun k _ => hd_term k
      rw [show (fun t : ℝ => (sc : ℂ) * SN N (ofC_sq z_Ω r_big (z + (t : ℂ)))) =
        fun t : ℝ => ∑ k ∈ box N, (sc : ℂ) * (fcoeff2 Aj k * e2 k (ofC_sq z_Ω r_big (z + (t : ℂ)))) from
          funext fun t => by dsimp [SN]; rw [Finset.mul_sum]]
      exact hsum_d.deriv
    have hSN_dy : ∀ N z, deriv (fun t : ℝ => (sc : ℂ) * SN N (ofC_sq z_Ω r_big (z + Complex.I * (t : ℂ)))) 0 = SNy N (ofC_sq z_Ω r_big z) := fun N z => by
      have hd_term : ∀ k : ℤ × ℤ, HasDerivAt (fun t : ℝ => (sc : ℂ) * (fcoeff2 Aj k * e2 k (ofC_sq z_Ω r_big (z + Complex.I * (t : ℂ)))))
          ((Complex.I * (k.2 : ℂ) * fcoeff2 Aj k) * e2 k (ofC_sq z_Ω r_big z)) 0 := fun k => by
        have h1 : DifferentiableAt ℝ (fun t : ℝ => e2 k (ofC_sq z_Ω r_big (z + Complex.I * (t : ℂ)))) 0 :=
          (((contDiff_e2 k).comp (contDiff_ofC_sq z_Ω r_big)).differentiable smTop_ne_zero _).comp (0 : ℝ)
            ((differentiableAt_const z).add (Complex.ofRealCLM.differentiableAt.const_mul Complex.I))
        exact (((h1.hasDerivAt.congr_deriv (hdy_e2 k z)).const_mul (fcoeff2 Aj k)).const_mul (sc : ℂ)).congr_deriv
          (by field_simp [hsc_c_ne])
      have hsum_d : HasDerivAt (fun t : ℝ => ∑ k ∈ box N, (sc : ℂ) * (fcoeff2 Aj k * e2 k (ofC_sq z_Ω r_big (z + Complex.I * (t : ℂ)))))
          (∑ k ∈ box N, (Complex.I * (k.2 : ℂ) * fcoeff2 Aj k) * e2 k (ofC_sq z_Ω r_big z)) 0 :=
        HasDerivAt.fun_sum fun k _ => hd_term k
      rw [show (fun t : ℝ => (sc : ℂ) * SN N (ofC_sq z_Ω r_big (z + Complex.I * (t : ℂ)))) =
        fun t : ℝ => ∑ k ∈ box N, (sc : ℂ) * (fcoeff2 Aj k * e2 k (ofC_sq z_Ω r_big (z + Complex.I * (t : ℂ)))) from
          funext fun t => by dsimp [SN]; rw [Finset.mul_sum]]
      exact hsum_d.deriv
    have hcs_tend : ∀ {seq : ℕ → ℂ → ℂ} {lim : ℂ → ℂ} {ψ : ℂ → ℝ},
        Continuous ψ → (∀ N, MemLp (seq N) 2 (volume.restrict (Metric.ball z₀ R))) →
        MemLp lim 2 (volume.restrict (Metric.ball z₀ R)) →
        Tendsto (fun N => ∫ z in Metric.ball z₀ R, ‖seq N z - lim z‖ ^ 2) atTop (𝓝 0) →
        Tendsto (fun N => ∫ z in Metric.ball z₀ R, seq N z * (ψ z : ℂ)) atTop
          (𝓝 (∫ z in Metric.ball z₀ R, lim z * (ψ z : ℂ))) := fun {seq lim ψ} hψ hseq hlim ht => by
      have hψ_lp := hmem_c hψ
      rw [Metric.tendsto_atTop]; intro ε hε
      let K := Real.sqrt (∫ z in Metric.ball z₀ R, ‖(ψ z : ℂ)‖ ^ 2)
      have ht' : Tendsto (fun N => Real.sqrt (∫ z in Metric.ball z₀ R, ‖seq N z - lim z‖ ^ 2) * K) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp ht).mul_const K
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht' ε hε
      refine ⟨N₀, fun N hN => ?_⟩
      have hi1 := (hseq N).integrable_mul hψ_lp
      have hi2 := hlim.integrable_mul hψ_lp
      have heq : (fun z => (seq N * fun w => (ψ w : ℂ)) z - (lim * fun w => (ψ w : ℂ)) z) =
          fun z => (seq N z - lim z) * (ψ z : ℂ) := funext fun _ => by dsimp only [Pi.mul_apply]; ring
      rw [dist_eq_norm]
      have hsub := (integral_sub hi1 hi2).symm
      change ‖(∫ z in Metric.ball z₀ R, (seq N * fun w => (ψ w : ℂ)) z) -
        ∫ z in Metric.ball z₀ R, (lim * fun w => (ψ w : ℂ)) z‖ < ε
      rw [hsub]
      change ‖∫ z in Metric.ball z₀ R, ((seq N * fun w => (ψ w : ℂ)) z - (lim * fun w => (ψ w : ℂ)) z)‖ < ε
      rw [heq]
      have hbd := hcs_b ((hseq N).sub hlim) hψ_lp
      have hlt := hN₀ N hN; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact hbd.trans_lt hlt
    have hSN_lp_b : ∀ {c : ℤ × ℤ → ℂ} (N : ℕ), MemLp (fun z => ∑ k ∈ box N, c k * e2 k (ofC_sq z_Ω r_big z)) 2 (volume.restrict (Metric.ball z₀ R)) :=
      fun {c} N => memLp_box_sum_ball (box N) c
    have hderiv_ofReal_x : ∀ z, deriv (fun t : ℝ => (Uj (z + (t : ℂ)) : ℂ)) 0 = (dx Uj z : ℂ) := deriv_ofReal_x hUj_cd
    have hderiv_ofReal_y : ∀ z, deriv (fun t : ℝ => (Uj (z + Complex.I * (t : ℂ)) : ℂ)) 0 = (dy Uj z : ℂ) := deriv_ofReal_y hUj_cd
    constructor
    · refine (ae_eq_of_integral_mul_eq_zero_ball hR (hdxU_b.sub hd1_re_lp) ?_).mono fun z hz =>
        Complex.ofReal_injective (sub_eq_zero.mp hz)
      intro φ hφ hcs hts
      have h0_φ : ∀ z, z ∉ Metric.ball z₀ R → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hts hm)
      have h0_dxφ : ∀ z, z ∉ Metric.ball z₀ R → dx φ z = 0 := fun z hz =>
        dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hz (hts hm))
          fun _ hw => image_eq_zero_of_notMem_tsupport hw)
      have hibp_N : ∀ N, ∫ z in Metric.ball z₀ R, ((sc : ℂ) * SN N (ofC_sq z_Ω r_big z)) * (dx φ z : ℂ) =
          -∫ z in Metric.ball z₀ R, SNx N (ofC_sq z_Ω r_big z) * (φ z : ℂ) := fun N => by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [h0_dxφ z hz]),
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [h0_φ z hz]),
            integral_mul_dx_univ_c (hSN_cd N) hφ hcs]
        congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only; rw [hSN_dx N z])
      have ht_lhs : Tendsto (fun N => ∫ z in Metric.ball z₀ R, ((sc : ℂ) * SN N (ofC_sq z_Ω r_big z)) * (dx φ z : ℂ)) atTop
          (𝓝 (∫ z in Metric.ball z₀ R, ((sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)) * (dx φ z : ℂ))) :=
        hcs_tend (contDiff_dx hφ).continuous (fun N => (hSN_lp_b N).const_mul (sc : ℂ)) (hA_c_lp.const_mul (sc : ℂ))
          (by
            have : (fun N => ∫ z in Metric.ball z₀ R, ‖(sc : ℂ) * SN N (ofC_sq z_Ω r_big z) - (sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)‖ ^ 2) =
              fun N => sc ^ 2 * ∫ z in Metric.ball z₀ R, ‖SN N (ofC_sq z_Ω r_big z) - A_mk (ofC_sq z_Ω r_big z)‖ ^ 2 :=
              funext fun N => by
                rw [← integral_const_mul]; refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_
                rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, mul_pow]
            rw [this]; simpa using ht_U.const_mul (sc ^ 2))
      have ht_rhs : Tendsto (fun N => -∫ z in Metric.ball z₀ R, SNx N (ofC_sq z_Ω r_big z) * (φ z : ℂ)) atTop
          (𝓝 (-∫ z in Metric.ball z₀ R, d1_mk (ofC_sq z_Ω r_big z) * (φ z : ℂ))) :=
        (hcs_tend hφ.continuous (fun N => hSN_lp_b N) hd1_c_lp ht_1).neg
      have hlim_eq : ∫ z in Metric.ball z₀ R, ((sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)) * (dx φ z : ℂ) =
          -∫ z in Metric.ball z₀ R, d1_mk (ofC_sq z_Ω r_big z) * (φ z : ℂ) :=
        tendsto_nhds_unique (ht_lhs.congr hibp_N) ht_rhs
      have hre_l : (∫ z in Metric.ball z₀ R, ((sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)) * (dx φ z : ℂ)).re =
          ∫ z in Metric.ball z₀ R, (((sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)) * (dx φ z : ℂ)).re :=
        (Complex.reCLM.integral_comp_comm (show Integrable (fun z => ((sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)) * (dx φ z : ℂ)) (volume.restrict (Metric.ball z₀ R)) from
          (hA_c_lp.const_mul (sc : ℂ)).integrable_mul (hmem_c (contDiff_dx hφ).continuous))).symm
      have hre_r : (∫ z in Metric.ball z₀ R, d1_mk (ofC_sq z_Ω r_big z) * (φ z : ℂ)).re =
          ∫ z in Metric.ball z₀ R, (d1_mk (ofC_sq z_Ω r_big z) * (φ z : ℂ)).re :=
        (Complex.reCLM.integral_comp_comm (show Integrable (fun z => d1_mk (ofC_sq z_Ω r_big z) * (φ z : ℂ)) (volume.restrict (Metric.ball z₀ R)) from
          hd1_c_lp.integrable_mul (hmem_c hφ.continuous))).symm
      have hre_eq : ∫ z in Metric.ball z₀ R, (((sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)) * (dx φ z : ℂ)).re =
          -∫ z in Metric.ball z₀ R, (d1_mk (ofC_sq z_Ω r_big z) * (φ z : ℂ)).re := by
        have hc := congrArg Complex.re hlim_eq; rw [hre_l, Complex.neg_re, hre_r] at hc; exact hc
      have hl_re : ∫ z in Metric.ball z₀ R, (((sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)) * (dx φ z : ℂ)).re =
          ∫ z in Metric.ball z₀ R, Uj z * dx φ z := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
          ae_mono (Measure.restrict_mono (Metric.ball_subset_closedBall.trans hcl_Ω) le_rfl) hAj_ae, hA_p] with z hz hAjz hAp
        rw [hUj_eq z hz, hAjz, hAp]
        dsimp [sc]; simp [Complex.mul_re]
      have hr_re : ∫ z in Metric.ball z₀ R, (d1_mk (ofC_sq z_Ω r_big z) * (φ z : ℂ)).re =
          ∫ z in Metric.ball z₀ R, (d1_mk (ofC_sq z_Ω r_big z)).re * φ z :=
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by simp [Complex.mul_re]
      rw [hl_re, hr_re] at hre_eq
      have hibp_U : ∫ z in Metric.ball z₀ R, Uj z * dx φ z = -∫ z in Metric.ball z₀ R, dx Uj z * φ z := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [h0_dxφ z hz]),
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [h0_φ z hz])]
        have hc := congrArg Complex.re (integral_mul_dx_univ_c (Complex.ofRealCLM.contDiff.comp hUj_cd) hφ hcs)
        simp only [Function.comp_apply, Complex.ofRealCLM_apply, hderiv_ofReal_x, Complex.neg_re] at hc
        have h1 : (∫ z : ℂ, (Uj z : ℂ) * (dx φ z : ℂ)).re = ∫ z : ℂ, Uj z * dx φ z := by
          rw [show (fun z : ℂ => (Uj z : ℂ) * (dx φ z : ℂ)) = fun z : ℂ => ((Uj z * dx φ z : ℝ) : ℂ) from
            funext fun _ => by push_cast; rfl, integral_complex_ofReal, Complex.ofReal_re]
        have h2 : (∫ z : ℂ, (dx Uj z : ℂ) * (φ z : ℂ)).re = ∫ z : ℂ, dx Uj z * φ z := by
          rw [show (fun z : ℂ => (dx Uj z : ℂ) * (φ z : ℂ)) = fun z : ℂ => ((dx Uj z * φ z : ℝ) : ℂ) from
            funext fun _ => by push_cast; rfl, integral_complex_ofReal, Complex.ofReal_re]
        rwa [h1, h2] at hc
      have hreal0 : ∫ z in Metric.ball z₀ R, (dx Uj z - (d1_mk (ofC_sq z_Ω r_big z)).re) * φ z = 0 := by
        have h1 : IntegrableOn (fun z => dx Uj z * φ z) (Metric.ball z₀ R) :=
          ((contDiff_dx hUj_cd).continuous.mul hφ.continuous).continuousOn.integrableOn_compact (isCompact_closedBall z₀ R) |>.mono_set Metric.ball_subset_closedBall
        have h2 : IntegrableOn (fun z => (d1_mk (ofC_sq z_Ω r_big z)).re * φ z) (Metric.ball z₀ R) := by
          have := hd1_re_lp.integrable_mul (hmem_c hφ.continuous)
          exact (Complex.reCLM.integrable_comp this).congr (Filter.Eventually.of_forall fun _ => by simp [Complex.mul_re])
        rw [show (fun z => (dx Uj z - (d1_mk (ofC_sq z_Ω r_big z)).re) * φ z) = fun z => dx Uj z * φ z - (d1_mk (ofC_sq z_Ω r_big z)).re * φ z from funext fun _ => by ring,
            integral_sub h1 h2]
        linarith
      calc ∫ z in Metric.ball z₀ R, (((dx Uj z : ℂ) - ((d1_mk (ofC_sq z_Ω r_big z)).re : ℂ)) * (φ z : ℂ))
          = ∫ z in Metric.ball z₀ R, (((dx Uj z - (d1_mk (ofC_sq z_Ω r_big z)).re) * φ z : ℝ) : ℂ) :=
            setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by push_cast; ring
        _ = ((∫ z in Metric.ball z₀ R, (dx Uj z - (d1_mk (ofC_sq z_Ω r_big z)).re) * φ z : ℝ) : ℂ) := integral_ofReal
        _ = 0 := by rw [hreal0, Complex.ofReal_zero]
    · refine (ae_eq_of_integral_mul_eq_zero_ball hR (hdyU_b.sub hd2_re_lp) ?_).mono fun z hz =>
        Complex.ofReal_injective (sub_eq_zero.mp hz)
      intro φ hφ hcs hts
      have h0_φ : ∀ z, z ∉ Metric.ball z₀ R → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hts hm)
      have h0_dyφ : ∀ z, z ∉ Metric.ball z₀ R → dy φ z = 0 := fun z hz =>
        dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hz (hts hm))
          fun _ hw => image_eq_zero_of_notMem_tsupport hw)
      have hibp_N : ∀ N, ∫ z in Metric.ball z₀ R, ((sc : ℂ) * SN N (ofC_sq z_Ω r_big z)) * (dy φ z : ℂ) =
          -∫ z in Metric.ball z₀ R, SNy N (ofC_sq z_Ω r_big z) * (φ z : ℂ) := fun N => by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [h0_dyφ z hz]),
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [h0_φ z hz]),
            integral_mul_dy_univ_c (hSN_cd N) hφ hcs]
        congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only; rw [hSN_dy N z])
      have ht_lhs : Tendsto (fun N => ∫ z in Metric.ball z₀ R, ((sc : ℂ) * SN N (ofC_sq z_Ω r_big z)) * (dy φ z : ℂ)) atTop
          (𝓝 (∫ z in Metric.ball z₀ R, ((sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)) * (dy φ z : ℂ))) :=
        hcs_tend (contDiff_dy hφ).continuous (fun N => (hSN_lp_b N).const_mul (sc : ℂ)) (hA_c_lp.const_mul (sc : ℂ))
          (by
            have : (fun N => ∫ z in Metric.ball z₀ R, ‖(sc : ℂ) * SN N (ofC_sq z_Ω r_big z) - (sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)‖ ^ 2) =
              fun N => sc ^ 2 * ∫ z in Metric.ball z₀ R, ‖SN N (ofC_sq z_Ω r_big z) - A_mk (ofC_sq z_Ω r_big z)‖ ^ 2 :=
              funext fun N => by
                rw [← integral_const_mul]; refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => ?_
                rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, mul_pow]
            rw [this]; simpa using ht_U.const_mul (sc ^ 2))
      have ht_rhs : Tendsto (fun N => -∫ z in Metric.ball z₀ R, SNy N (ofC_sq z_Ω r_big z) * (φ z : ℂ)) atTop
          (𝓝 (-∫ z in Metric.ball z₀ R, d2_mk (ofC_sq z_Ω r_big z) * (φ z : ℂ))) :=
        (hcs_tend hφ.continuous (fun N => hSN_lp_b N) hd2_c_lp ht_2).neg
      have hlim_eq : ∫ z in Metric.ball z₀ R, ((sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)) * (dy φ z : ℂ) =
          -∫ z in Metric.ball z₀ R, d2_mk (ofC_sq z_Ω r_big z) * (φ z : ℂ) :=
        tendsto_nhds_unique (ht_lhs.congr hibp_N) ht_rhs
      have hre_l : (∫ z in Metric.ball z₀ R, ((sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)) * (dy φ z : ℂ)).re =
          ∫ z in Metric.ball z₀ R, (((sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)) * (dy φ z : ℂ)).re :=
        (Complex.reCLM.integral_comp_comm (show Integrable (fun z => ((sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)) * (dy φ z : ℂ)) (volume.restrict (Metric.ball z₀ R)) from
          (hA_c_lp.const_mul (sc : ℂ)).integrable_mul (hmem_c (contDiff_dy hφ).continuous))).symm
      have hre_r : (∫ z in Metric.ball z₀ R, d2_mk (ofC_sq z_Ω r_big z) * (φ z : ℂ)).re =
          ∫ z in Metric.ball z₀ R, (d2_mk (ofC_sq z_Ω r_big z) * (φ z : ℂ)).re :=
        (Complex.reCLM.integral_comp_comm (show Integrable (fun z => d2_mk (ofC_sq z_Ω r_big z) * (φ z : ℂ)) (volume.restrict (Metric.ball z₀ R)) from
          hd2_c_lp.integrable_mul (hmem_c hφ.continuous))).symm
      have hre_eq : ∫ z in Metric.ball z₀ R, (((sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)) * (dy φ z : ℂ)).re =
          -∫ z in Metric.ball z₀ R, (d2_mk (ofC_sq z_Ω r_big z) * (φ z : ℂ)).re := by
        have hc := congrArg Complex.re hlim_eq; rw [hre_l, Complex.neg_re, hre_r] at hc; exact hc
      have hl_re : ∫ z in Metric.ball z₀ R, (((sc : ℂ) * A_mk (ofC_sq z_Ω r_big z)) * (dy φ z : ℂ)).re =
          ∫ z in Metric.ball z₀ R, Uj z * dy φ z := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
          ae_mono (Measure.restrict_mono (Metric.ball_subset_closedBall.trans hcl_Ω) le_rfl) hAj_ae, hA_p] with z hz hAjz hAp
        rw [hUj_eq z hz, hAjz, hAp]
        dsimp [sc]; simp [Complex.mul_re]
      have hr_re : ∫ z in Metric.ball z₀ R, (d2_mk (ofC_sq z_Ω r_big z) * (φ z : ℂ)).re =
          ∫ z in Metric.ball z₀ R, (d2_mk (ofC_sq z_Ω r_big z)).re * φ z :=
        setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by simp [Complex.mul_re]
      rw [hl_re, hr_re] at hre_eq
      have hibp_U : ∫ z in Metric.ball z₀ R, Uj z * dy φ z = -∫ z in Metric.ball z₀ R, dy Uj z * φ z := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [h0_dyφ z hz]),
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [h0_φ z hz])]
        have hc := congrArg Complex.re (integral_mul_dy_univ_c (Complex.ofRealCLM.contDiff.comp hUj_cd) hφ hcs)
        simp only [Function.comp_apply, Complex.ofRealCLM_apply, hderiv_ofReal_y, Complex.neg_re] at hc
        have h1 : (∫ z : ℂ, (Uj z : ℂ) * (dy φ z : ℂ)).re = ∫ z : ℂ, Uj z * dy φ z := by
          rw [show (fun z : ℂ => (Uj z : ℂ) * (dy φ z : ℂ)) = fun z : ℂ => ((Uj z * dy φ z : ℝ) : ℂ) from
            funext fun _ => by push_cast; rfl, integral_complex_ofReal, Complex.ofReal_re]
        have h2 : (∫ z : ℂ, (dy Uj z : ℂ) * (φ z : ℂ)).re = ∫ z : ℂ, dy Uj z * φ z := by
          rw [show (fun z : ℂ => (dy Uj z : ℂ) * (φ z : ℂ)) = fun z : ℂ => ((dy Uj z * φ z : ℝ) : ℂ) from
            funext fun _ => by push_cast; rfl, integral_complex_ofReal, Complex.ofReal_re]
        rwa [h1, h2] at hc
      have hreal0 : ∫ z in Metric.ball z₀ R, (dy Uj z - (d2_mk (ofC_sq z_Ω r_big z)).re) * φ z = 0 := by
        have h1 : IntegrableOn (fun z => dy Uj z * φ z) (Metric.ball z₀ R) :=
          ((contDiff_dy hUj_cd).continuous.mul hφ.continuous).continuousOn.integrableOn_compact (isCompact_closedBall z₀ R) |>.mono_set Metric.ball_subset_closedBall
        have h2 : IntegrableOn (fun z => (d2_mk (ofC_sq z_Ω r_big z)).re * φ z) (Metric.ball z₀ R) := by
          have := hd2_re_lp.integrable_mul (hmem_c hφ.continuous)
          exact (Complex.reCLM.integrable_comp this).congr (Filter.Eventually.of_forall fun _ => by simp [Complex.mul_re])
        rw [show (fun z => (dy Uj z - (d2_mk (ofC_sq z_Ω r_big z)).re) * φ z) = fun z => dy Uj z * φ z - (d2_mk (ofC_sq z_Ω r_big z)).re * φ z from funext fun _ => by ring,
            integral_sub h1 h2]
        linarith
      calc ∫ z in Metric.ball z₀ R, (((dy Uj z : ℂ) - ((d2_mk (ofC_sq z_Ω r_big z)).re : ℂ)) * (φ z : ℂ))
          = ∫ z in Metric.ball z₀ R, (((dy Uj z - (d2_mk (ofC_sq z_Ω r_big z)).re) * φ z : ℝ) : ℂ) :=
            setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by push_cast; ring
        _ = ((∫ z in Metric.ball z₀ R, (dy Uj z - (d2_mk (ofC_sq z_Ω r_big z)).re) * φ z : ℝ) : ℂ) := integral_ofReal
        _ = 0 := by rw [hreal0, Complex.ofReal_zero]
  -- Combine L² bounds of `Uj, dx Uj, dy Uj`
  have h0_le : ∫ z in Metric.ball z₀ R, Uj z ^ 2 ≤ twoPi ^ 2 * sc ^ 4 * ∑' k, ‖fcoeff2 Aj k‖ ^ 2 := by
    have hp := hpull_int (F := fun p => ‖A_mk p‖ ^ 2) ((continuous_pow 2).comp_stronglyMeasurable hA_sm.norm) (fun _ => sq_nonneg _) (((Lp.memLp Aj).ae_eq hA_ae).norm.integrable_sq)
    have hpar : ∫ p, ‖A_mk p‖ ^ 2 ∂μT2 = twoPi ^ 2 * ∑' k, ‖fcoeff2 Aj k‖ ^ 2 := by
      rw [integral_congr_ae (hA_ae.symm.mono fun p hp => by rw [hp])]
      have h := congrArg (twoPi ^ 2 * ·) (hasSum_sq_fcoeff2 (Lp.memLp Aj)).tsum_eq
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 twoPi_pos.ne'), one_mul] at h
      exact h.symm
    have h1 : ∫ z in Metric.ball z₀ R, Uj z ^ 2 ≤ sc ^ 2 * ∫ z in Metric.ball z₀ R, ‖A_mk (ofC_sq z_Ω r_big z)‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_ae
        (((hUj_cd.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z₀ R)).mono_set Metric.ball_subset_closedBall)
        (hp.1.const_mul (sc ^ 2)) ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
        ae_mono (Measure.restrict_mono (Metric.ball_subset_closedBall.trans hcl_Ω) le_rfl) hAj_ae, hA_p] with z hz hAz hAp
      rw [hUj_eq z hz, hAz, hAp]; change (sc * _) ^ 2 ≤ sc ^ 2 * _; rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hre := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (Aj (ofC_sq z_Ω r_big z))) 2
      rwa [sq_abs] at hre
    have h2 := mul_le_mul_of_nonneg_left hp.2 (sq_nonneg sc)
    rw [hpar] at h2; linarith
  have h1_le : ∫ z in Metric.ball z₀ R, dx Uj z ^ 2 ≤ twoPi ^ 2 * sc ^ 2 * ∑' k, (k.1 : ℝ) ^ 2 * ‖fcoeff2 Aj k‖ ^ 2 := by
    have hp := hpull_int (F := fun p => ‖d1_mk p‖ ^ 2) ((continuous_pow 2).comp_stronglyMeasurable hd1_sm.norm) (fun _ => sq_nonneg _) (((Lp.memLp D1).ae_eq hd1_ae).norm.integrable_sq)
    have hpar : ∫ p, ‖d1_mk p‖ ^ 2 ∂μT2 = twoPi ^ 2 * ∑' k, (k.1 : ℝ) ^ 2 * ‖fcoeff2 Aj k‖ ^ 2 := by
      rw [integral_congr_ae (hd1_ae.symm.mono fun p hp => by rw [hp])]
      have h2 := congrArg (twoPi ^ 2 * ·) (hasSum_sq_fcoeff2 (Lp.memLp D1)).tsum_eq
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 twoPi_pos.ne'), one_mul] at h2
      refine h2.symm.trans (congrArg (twoPi ^ 2 * ·) (tsum_congr fun k => ?_))
      rw [hD1_fc k, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
    have hle : ∫ z in Metric.ball z₀ R, dx Uj z ^ 2 ≤ ∫ z in Metric.ball z₀ R, ‖d1_mk (ofC_sq z_Ω r_big z)‖ ^ 2 :=
      integral_mono_ae (((contDiff_dx hUj_cd).continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z₀ R) |>.mono_set Metric.ball_subset_closedBall) hp.1
        (hderiv_ae.1.mono fun z hz => by
          change dx Uj z ^ 2 ≤ ‖d1_mk (ofC_sq z_Ω r_big z)‖ ^ 2
          rw [show dx Uj z = (d1_mk (ofC_sq z_Ω r_big z)).re from hz]
          have hre := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (d1_mk (ofC_sq z_Ω r_big z))) 2
          rwa [sq_abs] at hre)
    exact hle.trans (hp.2.trans_eq (by rw [hpar]; ring))
  have h2_le : ∫ z in Metric.ball z₀ R, dy Uj z ^ 2 ≤ twoPi ^ 2 * sc ^ 2 * ∑' k, (k.2 : ℝ) ^ 2 * ‖fcoeff2 Aj k‖ ^ 2 := by
    have hp := hpull_int (F := fun p => ‖d2_mk p‖ ^ 2) ((continuous_pow 2).comp_stronglyMeasurable hd2_sm.norm) (fun _ => sq_nonneg _) (((Lp.memLp D2).ae_eq hd2_ae).norm.integrable_sq)
    have hpar : ∫ p, ‖d2_mk p‖ ^ 2 ∂μT2 = twoPi ^ 2 * ∑' k, (k.2 : ℝ) ^ 2 * ‖fcoeff2 Aj k‖ ^ 2 := by
      rw [integral_congr_ae (hd2_ae.symm.mono fun p hp => by rw [hp])]
      have h2 := congrArg (twoPi ^ 2 * ·) (hasSum_sq_fcoeff2 (Lp.memLp D2)).tsum_eq
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 twoPi_pos.ne'), one_mul] at h2
      refine h2.symm.trans (congrArg (twoPi ^ 2 * ·) (tsum_congr fun k => ?_))
      rw [hD2_fc k, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
    have hle : ∫ z in Metric.ball z₀ R, dy Uj z ^ 2 ≤ ∫ z in Metric.ball z₀ R, ‖d2_mk (ofC_sq z_Ω r_big z)‖ ^ 2 :=
      integral_mono_ae (((contDiff_dy hUj_cd).continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z₀ R) |>.mono_set Metric.ball_subset_closedBall) hp.1
        (hderiv_ae.2.mono fun z hz => by
          change dy Uj z ^ 2 ≤ ‖d2_mk (ofC_sq z_Ω r_big z)‖ ^ 2
          rw [show dy Uj z = (d2_mk (ofC_sq z_Ω r_big z)).re from hz]
          have hre := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (d2_mk (ofC_sq z_Ω r_big z))) 2
          rwa [sq_abs] at hre)
    exact hle.trans (hp.2.trans_eq (by rw [hpar]; ring))
  have hi0 : IntegrableOn (fun z => Uj z ^ 2) (Metric.ball z₀ R) :=
    ((hUj_cd.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z₀ R)).mono_set Metric.ball_subset_closedBall
  have hi1 : IntegrableOn (fun z => dx Uj z ^ 2) (Metric.ball z₀ R) :=
    (((contDiff_dx hUj_cd).continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z₀ R)).mono_set Metric.ball_subset_closedBall
  have hi2 : IntegrableOn (fun z => dy Uj z ^ 2) (Metric.ball z₀ R) :=
    (((contDiff_dy hUj_cd).continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z₀ R)).mono_set Metric.ball_subset_closedBall
  have hi01 : IntegrableOn (fun z => Uj z ^ 2 + dx Uj z ^ 2) (Metric.ball z₀ R) := hi0.add hi1
  rw [integral_add hi01 hi2, integral_add hi0 hi1]
  have htot : (∑' k, ‖fcoeff2 Aj k‖ ^ 2) + (∑' k, (k.1 : ℝ) ^ 2 * ‖fcoeff2 Aj k‖ ^ 2) + (∑' k, (k.2 : ℝ) ^ 2 * ‖fcoeff2 Aj k‖ ^ 2) =
      ∑' k, wt k * ‖fcoeff2 Aj k‖ ^ 2 := by
    have hs1 := h1_sum.congr fun k => by rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
    have hs2 := h2_sum.congr fun k => by rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
    rw [← h0_sum.tsum_add hs1, ← (h0_sum.add hs1).tsum_add hs2]
    exact tsum_congr fun k => by unfold wt; ring
  have hnn0 : 0 ≤ ∑' k, ‖fcoeff2 Aj k‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hnn1 : 0 ≤ ∑' k, (k.1 : ℝ) ^ 2 * ‖fcoeff2 Aj k‖ ^ 2 := tsum_nonneg fun _ => by positivity
  have hnn2 : 0 ≤ ∑' k, (k.2 : ℝ) ^ 2 * ‖fcoeff2 Aj k‖ ^ 2 := tsum_nonneg fun _ => by positivity
  calc (∫ z in Metric.ball z₀ R, Uj z ^ 2) + (∫ z in Metric.ball z₀ R, dx Uj z ^ 2) +
        (∫ z in Metric.ball z₀ R, dy Uj z ^ 2)
      ≤ twoPi ^ 2 * sc ^ 4 * ∑' k, ‖fcoeff2 Aj k‖ ^ 2 +
        twoPi ^ 2 * sc ^ 2 * ∑' k, (k.1 : ℝ) ^ 2 * ‖fcoeff2 Aj k‖ ^ 2 +
        twoPi ^ 2 * sc ^ 2 * ∑' k, (k.2 : ℝ) ^ 2 * ‖fcoeff2 Aj k‖ ^ 2 := by linarith
    _ ≤ twoPi ^ 2 * (sc ^ 4 + sc ^ 2) *
          ((∑' k, ‖fcoeff2 Aj k‖ ^ 2) + (∑' k, (k.1 : ℝ) ^ 2 * ‖fcoeff2 Aj k‖ ^ 2) +
           (∑' k, (k.2 : ℝ) ^ 2 * ‖fcoeff2 Aj k‖ ^ 2)) := by
        have hp0 : 0 ≤ twoPi ^ 2 * sc ^ 2 * ∑' k, ‖fcoeff2 Aj k‖ ^ 2 :=
          mul_nonneg (mul_nonneg (sq_nonneg twoPi) (sq_nonneg sc)) hnn0
        have hp1 : 0 ≤ twoPi ^ 2 * sc ^ 4 * ∑' k, (k.1 : ℝ) ^ 2 * ‖fcoeff2 Aj k‖ ^ 2 :=
          mul_nonneg (mul_nonneg (sq_nonneg twoPi) (pow_nonneg hsc_pos.le 4)) hnn1
        have hp2 : 0 ≤ twoPi ^ 2 * sc ^ 4 * ∑' k, (k.2 : ℝ) ^ 2 * ‖fcoeff2 Aj k‖ ^ 2 :=
          mul_nonneg (mul_nonneg (sq_nonneg twoPi) (pow_nonneg hsc_pos.le 4)) hnn2
        linarith
    _ = twoPi ^ 2 * (sc ^ 4 + sc ^ 2) * ∑' k, wt k * ‖fcoeff2 Aj k‖ ^ 2 := by rw [htot]

/-- Given a smooth field `U` on `Ω` and `closedBall z₀ R ⊆ Ω`, produce a gauge-equivalent
    smooth field `Ũ` with `curl Ũ.2 = B U`, `div Ũ.2 = 0` on `ball z₀ R`, and uniform
    `H¹(ball z₀ R)` bound on `(Ũ.2.1, Ũ.2.2)` controlled purely by `∫_Ω B U ^ 2`! -/
lemma biot_savart_coulomb_gauge {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {z_Ω : ℂ} {R_Ω : ℝ} (hRΩ : 0 < R_Ω) (hΩ_sub : Ω ⊆ Metric.ball z_Ω R_Ω)
    {z₀ : ℂ} {R : ℝ} (hR : 0 < R) (hcl_Ω : Metric.closedBall z₀ R ⊆ Ω) :
    ∃ C_BS : ℝ, 0 ≤ C_BS ∧ ∀ U : Field, okS U →
      ∃ U' : Field, okS U' ∧
        (∀ z, ‖U'.1 z‖ = ‖U.1 z‖) ∧
        (∀ z, B U' z = B U z) ∧
        (∀ k a s q H : ℂ → ℝ, energy Ω k a s q H U' = energy Ω k a s q H U) ∧
        (∀ z ∈ Metric.ball z₀ R, dx U'.2.1 z + dy U'.2.2 z = 0) ∧
        (∫ z in Metric.ball z₀ R,
          (U'.2.1 z ^ 2 + dx U'.2.1 z ^ 2 + dy U'.2.1 z ^ 2 +
           U'.2.2 z ^ 2 + dx U'.2.2 z ^ 2 + dy U'.2.2 z ^ 2)) ≤ C_BS * ∫ z in Ω, B U z ^ 2 := by
  obtain ⟨C₀, hC₀_nn, hBS⟩ := biot_savart_domain hΩ.1 hRΩ hΩ_sub
  let r_big : ℝ := R_Ω + 2
  have hrb_pos : 0 < r_big := by dsimp [r_big]; linarith
  let sc : ℝ := r_big / Real.pi
  have hsc_pos : 0 < sc := div_pos hrb_pos Real.pi_pos
  let C_BS : ℝ := twoPi ^ 2 * (sc ^ 4 + sc ^ 2) * C₀
  have hmid_ex : ∃ δ > 0, Metric.closedBall z₀ (R + δ) ⊆ Ω := by
    by_cases hfe : (frontier Ω).Nonempty
    · obtain ⟨w₀, hw₀, hw₀_min⟩ := (isCompact_closedBall z₀ R).exists_isMinOn (Metric.nonempty_closedBall.mpr hR.le)
        (Metric.continuous_infDist_pt (frontier Ω)).continuousOn
      have hpos : 0 < Metric.infDist w₀ (frontier Ω) := by
        rw [← IsClosed.notMem_iff_infDist_pos isClosed_frontier hfe]
        intro hf; have h1 : w₀ ∈ interior Ω := by rw [hΩ.1.interior_eq]; exact hcl_Ω hw₀
        exact hf.2 h1
      let δ := Metric.infDist w₀ (frontier Ω) / 2
      refine ⟨δ, half_pos hpos, fun z hz => ?_⟩
      by_contra hnΩ
      have hz_d : dist z z₀ ≤ R + δ := Metric.mem_closedBall.mp hz
      by_cases hzr : z ∈ Metric.closedBall z₀ R
      · exact hnΩ (hcl_Ω hzr)
      · have hdist_gt : R < dist z z₀ := lt_of_not_ge (by rwa [Metric.mem_closedBall] at hzr)
        let p : ℂ := z₀ + ((R / dist z z₀ : ℝ) : ℂ) * (z - z₀)
        have hp_mem : p ∈ Metric.closedBall z₀ R := by
          rw [Metric.mem_closedBall, dist_eq_norm]; dsimp [p]
          rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              ← dist_eq_norm, div_mul_cancel₀ _ (by linarith)]
        have hp_Ω : p ∈ Ω := hcl_Ω hp_mem
        have hseg : ∃ t ∈ Set.Icc (0 : ℝ) 1, p + (t : ℂ) * (z - p) ∈ frontier Ω := by
          let γ : ℝ → ℂ := fun t => p + (t : ℂ) * (z - p)
          have hγc : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
          let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∉ Ω}
          have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by dsimp [γ]; simp [hnΩ]⟩
          have hS_bdd : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
          let t₀ := sInf S
          have ht0_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_csInf hS_ne fun _ ht => ht.1.1, csInf_le hS_bdd ⟨⟨zero_le_one, le_rfl⟩, by dsimp [γ]; simp [hnΩ]⟩⟩
          have ht0_not : γ t₀ ∉ Ω := by
            have hcl : IsClosed S := isClosed_Icc.inter (hΩ.1.isClosed_compl.preimage hγc)
            exact (hcl.csInf_mem hS_ne hS_bdd).2
          have ht0_cl : γ t₀ ∈ closure Ω := by
            by_cases h0 : t₀ = 0
            · rw [h0]; dsimp [γ]; simp [subset_closure hp_Ω]
            · have hp0 : 0 < t₀ := lt_of_le_of_ne ht0_mem.1 (Ne.symm h0)
              have ht_ev : ∀ n : ℕ, γ (t₀ - t₀ / (n + 2 : ℝ)) ∈ Ω := fun n => by
                have hlt : t₀ - t₀ / (n + 2 : ℝ) < t₀ := by linarith [div_pos hp0 (by positivity : (0 : ℝ) < n + 2)]
                have hge : 0 ≤ t₀ - t₀ / (n + 2 : ℝ) := by
                  have : t₀ / (n + 2 : ℝ) ≤ t₀ := div_le_self hp0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
                  linarith
                by_contra hn
                exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hge, hlt.le.trans ht0_mem.2⟩, hn⟩) hlt
              have hlim : Tendsto (fun n : ℕ => γ (t₀ - t₀ / (n + 2 : ℝ))) atTop (𝓝 (γ t₀)) :=
                hγc.continuousAt.tendsto.comp (by
                  simpa [sub_zero] using (tendsto_const_nhds (x := t₀)).sub
                    ((tendsto_const_nhds (x := t₀)).div_atTop
                      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))))
              exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall ht_ev)
          exact ⟨t₀, ht0_mem, ht0_cl, fun h => ht0_not (hΩ.1.interior_eq ▸ h)⟩
        obtain ⟨t, ht, hfr⟩ := hseg
        have hdpz : ‖z - p‖ = dist z z₀ - R := by
          have : z - p = (((dist z z₀ - R) / dist z z₀ : ℝ) : ℂ) * (z - z₀) := by
            dsimp [p]; push_cast; field_simp [(by linarith : dist z z₀ ≠ 0)]; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
              ← dist_eq_norm, div_mul_cancel₀ _ (by linarith)]
        have hd_le : Metric.infDist p (frontier Ω) ≤ δ := by
          calc Metric.infDist p (frontier Ω) ≤ dist p (p + (t : ℂ) * (z - p)) := Metric.infDist_le_dist_of_mem hfr
            _ = t * ‖z - p‖ := by rw [dist_eq_norm, show p - (p + (t : ℂ) * (z - p)) = -((t : ℂ) * (z - p)) by ring,
                norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
            _ ≤ 1 * (dist z z₀ - R) := mul_le_mul ht.2 hdpz.le (norm_nonneg _) zero_le_one
            _ ≤ δ := by linarith
        have hmin_p : Metric.infDist w₀ (frontier Ω) ≤ Metric.infDist p (frontier Ω) := hw₀_min hp_mem
        dsimp [δ] at hd_le; linarith
    · exfalso
      have hne_Ω : Ω.Nonempty := ⟨z₀, hcl_Ω (Metric.mem_closedBall_self hR.le)⟩
      have hne_c : Ωᶜ.Nonempty := by
        refine ⟨z_Ω + ((R_Ω + 1 : ℝ) : ℂ), fun hm => ?_⟩
        have hb := Metric.mem_ball.mp (hΩ_sub hm)
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hb; linarith
      obtain ⟨w, hw⟩ : ∃ w, w ∈ frontier Ω := by
        by_contra h; push Not at h
        have hcl : IsClosed Ω := closure_subset_iff_isClosed.mp fun z hz => by
          by_contra hn; exact h z ⟨hz, fun hi => hn (interior_subset hi)⟩
        rcases isClopen_iff.mp ⟨hcl, hΩ.1⟩ with h0 | hu
        · exact hne_Ω.ne_empty h0
        · rw [hu] at hne_c; exact hne_c.ne_empty Set.compl_univ
      exact hfe ⟨w, hw⟩
  obtain ⟨δ_m, hδm_pos, hδm_sub⟩ := hmid_ex
  obtain ⟨η, hη_cd, _, hη_one, _, hη_out⟩ :=
    Mollify.exists_smooth_cutoff (isCompact_closedBall z₀ R) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by linarith : R < R + δ_m / 2))
  have hη_ts_Ω : tsupport η ⊆ Ω :=
    (closure_minimal (fun z hz => by
      by_contra hnb; exact hz (hη_out z (fun hm => hnb (Metric.ball_subset_closedBall hm)))) Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_closedBall (by linarith : R + δ_m / 2 ≤ R + δ_m)).trans hδm_sub)
  refine ⟨C_BS, by positivity, fun U hU => ?_⟩
  have hB_cd : ContDiff ℝ smTop (B U) := contDiff_B hU
  have hB_l2 : MemLp (B U) 2 (volume.restrict Ω) := by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top⟩
    obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hB_cd.continuous.continuousOn
    exact MemLp.of_bound hB_cd.continuous.aestronglyMeasurable M
      ((ae_restrict_mem hΩ.1.measurableSet).mono fun z hz => hM z (subset_closure hz))
  obtain ⟨u, A1, A2, _, hA1_H1, hA2_H1, hH1_bd, hreal, _, _, hu_l2, hA1_l2, hA2_l2, hwg, hcurl, _⟩ := hBS (B U) hB_l2
  let A1_r : ℂ → ℝ := fun z => sc * (A1 (ofC_sq z_Ω r_big z)).re
  let A2_r : ℂ → ℝ := fun z => sc * (A2 (ofC_sq z_Ω r_big z)).re
  obtain ⟨A1_sm, A2_sm, hA1_cd, hA2_cd, hA1_ae, hA2_ae, hpt⟩ :=
    biot_savart_smooth_on hΩ.1 hB_cd.contDiffOn hu_l2 hA1_l2 hA2_l2 hwg hcurl
  let A1_ext : ℂ → ℝ := fun z => η z * A1_sm z
  let A2_ext : ℂ → ℝ := fun z => η z * A2_sm z
  have hAext_cd : ContDiff ℝ smTop A1_ext ∧ ContDiff ℝ smTop A2_ext := by
    constructor <;> refine contDiff_iff_contDiffAt.mpr fun z => ?_
    · by_cases hz : z ∈ Ω
      · exact hη_cd.contDiffAt.mul (hA1_cd.contDiffAt (hΩ.1.mem_nhds hz))
      · have hnt : z ∉ tsupport η := fun hm => hz (hη_ts_Ω hm)
        exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem ((isClosed_tsupport η).isOpen_compl.mem_nhds hnt)
          fun w hw => by dsimp [A1_ext]; rw [image_eq_zero_of_notMem_tsupport hw, zero_mul])
    · by_cases hz : z ∈ Ω
      · exact hη_cd.contDiffAt.mul (hA2_cd.contDiffAt (hΩ.1.mem_nhds hz))
      · have hnt : z ∉ tsupport η := fun hm => hz (hη_ts_Ω hm)
        exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem ((isClosed_tsupport η).isOpen_compl.mem_nhds hnt)
          fun w hw => by dsimp [A2_ext]; rw [image_eq_zero_of_notMem_tsupport hw, zero_mul])
  -- Radial Poincaré on `W = (U.2.1 - A1_ext, U.2.2 - A2_ext)` (curl-free on `ball z₀ R`)
  have hcurl_W : ∀ z ∈ Metric.ball z₀ R, dx (fun w => U.2.2 w - A2_ext w) z - dy (fun w => U.2.1 w - A1_ext w) z = 0 := by
    intro z hz
    have hη_ev : ∀ᶠ w in nhds z, η w = 1 := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz)
      fun w hw => hη_one w (Metric.ball_subset_closedBall hw)
    have hdx_e : dx A2_ext z = dx A2_sm z := by
      have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
      have hev : (fun t : ℝ => A2_ext (z + (t : ℂ))) =ᶠ[nhds 0] fun t : ℝ => A2_sm (z + (t : ℂ)) :=
        (hc.tendsto.eventually (show ∀ᶠ w in nhds (z + ((0 : ℝ) : ℂ)), η w = 1 by rwa [Complex.ofReal_zero, add_zero])).mono
          fun t ht => by dsimp [A2_ext]; rw [ht, one_mul]
      exact hev.deriv_eq
    have hdy_e : dy A1_ext z = dy A1_sm z := by
      have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
      have hev : (fun t : ℝ => A1_ext (z + Complex.I * (t : ℂ))) =ᶠ[nhds 0] fun t : ℝ => A1_sm (z + Complex.I * (t : ℂ)) :=
        (hc.tendsto.eventually (show ∀ᶠ w in nhds (z + Complex.I * ((0 : ℝ) : ℂ)), η w = 1 by rwa [Complex.ofReal_zero, mul_zero, add_zero])).mono
          fun t ht => by dsimp [A1_ext]; rw [ht, one_mul]
      exact hev.deriv_eq
    have h1 := (hU.2.2.differentiable smTop_ne_zero z).hasFDerivAt.sub (hAext_cd.2.differentiable smTop_ne_zero z).hasFDerivAt
    have h2 := (hU.2.1.differentiable smTop_ne_zero z).hasFDerivAt.sub (hAext_cd.1.differentiable smTop_ne_zero z).hasFDerivAt
    rw [show dx (fun w => U.2.2 w - A2_ext w) z = fderiv ℝ (U.2.2 - A2_ext) z 1 from dx_eq_fderiv h1.differentiableAt,
        h1.fderiv, sub_apply, ← dx_eq_fderiv (hU.2.2.differentiable smTop_ne_zero z), ← dx_eq_fderiv (hAext_cd.2.differentiable smTop_ne_zero z),
        show dy (fun w => U.2.1 w - A1_ext w) z = fderiv ℝ (U.2.1 - A1_ext) z Complex.I from dy_eq_fderiv h2.differentiableAt,
        h2.fderiv, sub_apply, ← dy_eq_fderiv (hU.2.1.differentiable smTop_ne_zero z), ← dy_eq_fderiv (hAext_cd.1.differentiable smTop_ne_zero z),
        hdx_e, hdy_e]
    have hBc := (hpt z (hcl_Ω (Metric.ball_subset_closedBall hz))).1
    dsimp [B] at hBc; linarith
  obtain ⟨ψ, hψ_cd, hψ_grad⟩ := radial_poincare_ball z₀ (hU.2.1.sub hAext_cd.1) (hU.2.2.sub hAext_cd.2) hcurl_W
  let U' : Field := (fun z => Complex.exp (-Complex.I * (ψ z : ℂ)) * U.1 z,
    fun z => U.2.1 z - dx ψ z, fun z => U.2.2 z - dy ψ z)
  obtain ⟨hU'_ok, hnorm_eq, hB_eq, _⟩ := energy_phase_gauge_pub (k := fun _ => 0) (a := fun _ => 0) (s := fun _ => 0) (q := fun _ => 0) (H := fun _ => 0) hΩ hU hψ_cd
  have hU'_eq : ∀ z ∈ Metric.ball z₀ R, U'.2.1 z = A1_sm z ∧ U'.2.2 z = A2_sm z := fun z hz => by
    have ⟨hx, hy⟩ := hψ_grad z hz
    have h1 := hη_one z (Metric.ball_subset_closedBall hz)
    exact ⟨by dsimp [U', A1_ext] at hx ⊢; rw [hx, h1, one_mul]; ring,
           by dsimp [U', A2_ext] at hy ⊢; rw [hy, h1, one_mul]; ring⟩
  have hdiv_U' : ∀ z ∈ Metric.ball z₀ R, dx U'.2.1 z + dy U'.2.2 z = 0 := fun z hz => by
    have hc_x : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
    have hc_y : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
    have he1 : dx U'.2.1 z = dx A1_sm z := Filter.EventuallyEq.deriv_eq
      ((hc_x.tendsto.eventually (show ∀ᶠ w in nhds (z + ((0 : ℝ) : ℂ)), w ∈ Metric.ball z₀ R by
        rw [Complex.ofReal_zero, add_zero]; exact Metric.isOpen_ball.mem_nhds hz)).mono fun t ht => (hU'_eq _ ht).1)
    have he2 : dy U'.2.2 z = dy A2_sm z := Filter.EventuallyEq.deriv_eq
      ((hc_y.tendsto.eventually (show ∀ᶠ w in nhds (z + Complex.I * ((0 : ℝ) : ℂ)), w ∈ Metric.ball z₀ R by
        rw [Complex.ofReal_zero, mul_zero, add_zero]; exact Metric.isOpen_ball.mem_nhds hz)).mono fun t ht => (hU'_eq _ ht).2)
    rw [he1, he2]; exact (hpt z (hcl_Ω (Metric.ball_subset_closedBall hz))).2
  -- Uniform `H¹(ball z₀ R)` bound via Parseval on `A1, A2 ∈ H¹(𝕋²)`!
  have hH1_ball : ∫ z in Metric.ball z₀ R,
      (U'.2.1 z ^ 2 + dx U'.2.1 z ^ 2 + dy U'.2.1 z ^ 2 +
       U'.2.2 z ^ 2 + dx U'.2.2 z ^ 2 + dy U'.2.2 z ^ 2) ≤ C_BS * ∫ z in Ω, B U z ^ 2 := by
    have h1 := torus_H1_ball_bound hrb_pos hR hΩ_sub (by dsimp [r_big]; linarith) hcl_Ω hA1_H1 hA1_ae (fun z hz => (hU'_eq z hz).1) hU'_ok.2.1
    have h2 := torus_H1_ball_bound hrb_pos hR hΩ_sub (by dsimp [r_big]; linarith) hcl_Ω hA2_H1 hA2_ae (fun z hz => (hU'_eq z hz).2) hU'_ok.2.2
    have hsum_H1 : (∑' k, wt k * ‖fcoeff2 A1 k‖ ^ 2) + (∑' k, wt k * ‖fcoeff2 A2 k‖ ^ 2) =
        ∑' k, wt k * (‖fcoeff2 A1 k‖ ^ 2 + ‖fcoeff2 A2 k‖ ^ 2) := by
      rw [← (hA1_H1.congr fun k => by rw [pow_one]).tsum_add (hA2_H1.congr fun k => by rw [pow_one])]
      exact tsum_congr fun k => by ring
    have hi1 : IntegrableOn (fun z => U'.2.1 z ^ 2 + dx U'.2.1 z ^ 2 + dy U'.2.1 z ^ 2) (Metric.ball z₀ R) :=
      ((hU'_ok.2.1.continuous.pow 2).add ((contDiff_dx hU'_ok.2.1).continuous.pow 2) |>.add ((contDiff_dy hU'_ok.2.1).continuous.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall z₀ R) |>.mono_set Metric.ball_subset_closedBall
    have hi2 : IntegrableOn (fun z => U'.2.2 z ^ 2 + dx U'.2.2 z ^ 2 + dy U'.2.2 z ^ 2) (Metric.ball z₀ R) :=
      ((hU'_ok.2.2.continuous.pow 2).add ((contDiff_dx hU'_ok.2.2).continuous.pow 2) |>.add ((contDiff_dy hU'_ok.2.2).continuous.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall z₀ R) |>.mono_set Metric.ball_subset_closedBall
    calc ∫ z in Metric.ball z₀ R, (U'.2.1 z ^ 2 + dx U'.2.1 z ^ 2 + dy U'.2.1 z ^ 2 + U'.2.2 z ^ 2 + dx U'.2.2 z ^ 2 + dy U'.2.2 z ^ 2)
        = (∫ z in Metric.ball z₀ R, (U'.2.1 z ^ 2 + dx U'.2.1 z ^ 2 + dy U'.2.1 z ^ 2)) +
          (∫ z in Metric.ball z₀ R, (U'.2.2 z ^ 2 + dx U'.2.2 z ^ 2 + dy U'.2.2 z ^ 2)) := by
            rw [← integral_add hi1 hi2]; exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by ring
      _ ≤ twoPi ^ 2 * (sc ^ 4 + sc ^ 2) * ∑' k, wt k * (‖fcoeff2 A1 k‖ ^ 2 + ‖fcoeff2 A2 k‖ ^ 2) := by
            rw [← hsum_H1]; linarith
      _ ≤ C_BS * ∫ z in Ω, B U z ^ 2 := by
            dsimp [C_BS]; rw [mul_assoc (twoPi ^ 2 * (sc ^ 4 + sc ^ 2))]
            exact mul_le_mul_of_nonneg_left hH1_bd (by positivity)
  exact ⟨U', hU'_ok, hnorm_eq, hB_eq, fun k a s q H => (energy_phase_gauge_pub hΩ hU hψ_cd).2.2.2, hdiv_U', hH1_ball⟩

end Compact
end GeoFreeBdy
