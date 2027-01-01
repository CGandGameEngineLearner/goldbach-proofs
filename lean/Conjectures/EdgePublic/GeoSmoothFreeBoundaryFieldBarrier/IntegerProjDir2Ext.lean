import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TransverseExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Mollify
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRow
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridCohomology
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridPotentialBuild
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorRegLinear
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorRegGL
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjSub
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjCollar
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace IntProj

open WeightedX GridCohom IntReg Transverse TorusH Mollify

/-! ### Step 2: `L²` stability and Biot–Savart pair for `B_ε` and its mollifications -/

private lemma qmp_ofC_sq_sqIoc (z₀ : ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    QuasiMeasurePreserving (ofC_sq z₀ r₀) (volume.restrict (sqIoc z₀ r₀)) μT2 := by
  have hof : Measurable (ofC_sq z₀ r₀) := by unfold ofC_sq; fun_prop
  have hme_toC : MeasurableEmbedding (toC_sq z₀ r₀) :=
    (Homeomorph.mk ⟨toC_sq z₀ r₀, ofC_sq z₀ r₀, ofC_toC_sq hr₀, toC_ofC_sq hr₀⟩
      (continuous_toC_sq z₀ r₀) (by unfold ofC_sq; fun_prop)).measurableEmbedding
  refine ⟨hof.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
  have hmt : MeasurableSet (toC_sq z₀ r₀ '' s) := hme_toC.measurableSet_image.mpr hs
  have h1 := congrArg (fun μ => μ (toC_sq z₀ r₀ '' s)) (map_toC_sq (z₀ := z₀) hr₀)
  rw [Measure.map_apply hme_toC.measurable hmt, hme_toC.injective.preimage_image, hs0,
      smul_apply, smul_eq_mul, Measure.restrict_apply hmt] at h1
  have hvol0 : volume (toC_sq z₀ r₀ '' s ∩ sqIoc z₀ r₀) = 0 :=
    (mul_eq_zero.mp h1.symm).resolve_left ((ENNReal.ofReal_pos.mpr (by positivity)).ne')
  rw [Measure.map_apply hof hs, Measure.restrict_apply' (sqIoc_measurableSet z₀ r₀)]
  exact measure_mono_null (show ofC_sq z₀ r₀ ⁻¹' s ∩ sqIoc z₀ r₀ ⊆ toC_sq z₀ r₀ '' s ∩ sqIoc z₀ r₀ from
    fun z hz => ⟨⟨ofC_sq z₀ r₀ z, hz.1, toC_ofC_sq hr₀ z⟩, hz.2⟩) hvol0

private lemma map_ofC_sq_sqIoc (z₀ : ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Measure.map (ofC_sq z₀ r₀) (volume.restrict (sqIoc z₀ r₀)) =
      ENNReal.ofReal ((r₀ / Real.pi) ^ 2) • μT2 := by
  have hof : Measurable (ofC_sq z₀ r₀) := by unfold ofC_sq; fun_prop
  have hme_toC : MeasurableEmbedding (toC_sq z₀ r₀) :=
    (Homeomorph.mk ⟨toC_sq z₀ r₀, ofC_sq z₀ r₀, ofC_toC_sq hr₀, toC_ofC_sq hr₀⟩
      (continuous_toC_sq z₀ r₀) (by unfold ofC_sq; fun_prop)).measurableEmbedding
  have h1 : μT2 = ENNReal.ofReal ((Real.pi / r₀) ^ 2) •
      Measure.map (ofC_sq z₀ r₀) (volume.restrict (sqIoc z₀ r₀)) := by
    have h0 := congrArg (Measure.map (ofC_sq z₀ r₀)) (map_toC_sq (z₀ := z₀) hr₀)
    rw [Measure.map_map hof hme_toC.measurable, show ofC_sq z₀ r₀ ∘ toC_sq z₀ r₀ = id from
      funext (ofC_toC_sq hr₀), Measure.map_id] at h0
    rw [Measure.map_smul] at h0
    · exact h0
    · exact hof.aemeasurable
  have h2 := congrArg (fun μ => ENNReal.ofReal ((r₀ / Real.pi) ^ 2) • μ) h1
  rw [smul_smul, ← ENNReal.ofReal_mul (by positivity),
      show (r₀ / Real.pi) ^ 2 * (Real.pi / r₀) ^ 2 = 1 by field_simp [hr₀.ne', Real.pi_ne_zero],
      ENNReal.ofReal_one, one_smul] at h2
  exact h2.symm

/-- Exact `L²`-bound from `biot_savart_domain` using Parseval's identity. -/
lemma biot_savart_l2_bound {Ω : Set ℂ} (hΩo : IsOpen Ω) {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hΩ_sub : Ω ⊆ Metric.ball z₀ R) :
    ∃ C_l2 : ℝ, 0 ≤ C_l2 ∧ ∀ (B : ℂ → ℝ), MemLp B 2 (volume.restrict Ω) →
      let r₀ := R + 2
      let sc := r₀ / Real.pi
      ∃ (u A₁ A₂ : Lp ℂ 2 μT2),
        let u_r : ℂ → ℝ := fun z => sc ^ 2 * (u (ofC_sq z₀ r₀ z)).re
        let A₁_r : ℂ → ℝ := fun z => sc * (A₁ (ofC_sq z₀ r₀ z)).re
        let A₂_r : ℂ → ℝ := fun z => sc * (A₂ (ofC_sq z₀ r₀ z)).re
        MemLp u_r 2 (volume.restrict Ω) ∧
        MemLp A₁_r 2 (volume.restrict Ω) ∧
        MemLp A₂_r 2 (volume.restrict Ω) ∧
        (∫ z in Ω, (A₁_r z ^ 2 + A₂_r z ^ 2)) ≤ C_l2 * ∫ z in Ω, B z ^ 2 ∧
        HasWeakGrad Ω (fun z => (u_r z : ℂ)) (fun z => (-A₂_r z : ℂ)) (fun z => (A₁_r z : ℂ)) ∧
        (∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          ∫ z in Ω, ((-A₂_r z) * dx φ z + A₁_r z * dy φ z - B z * φ z) = 0) ∧
        (∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          ∫ z in Ω, (A₁_r z * dx φ z + A₂_r z * dy φ z) = 0) := by
  obtain ⟨C, hC_nn, hbs⟩ := biot_savart_domain hΩo hR hΩ_sub
  let r₀ : ℝ := R + 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith only [hR]
  let sc : ℝ := r₀ / Real.pi
  have hsc_pos : 0 < sc := div_pos hr₀ Real.pi_pos
  have hΩ_sq : Ω ⊆ sqIoc z₀ r₀ :=
    hΩ_sub.trans ((Metric.ball_subset_ball (by dsimp [r₀]; linarith only [hR])).trans (ball_subset_sqIoc z₀ r₀))
  refine ⟨sc ^ 4 * twoPi ^ 2 * C, by positivity, fun B hB => ?_⟩
  obtain ⟨u, A₁, A₂, _, hH1, hH2, hbd_H, _, _, _, hu_l2, hA1_l2, hA2_l2, hwg, hcurl, hdiv⟩ := hbs B hB
  refine ⟨u, A₁, A₂, hu_l2, hA1_l2, hA2_l2, ?_, hwg, hcurl, hdiv⟩
  have hre_bound : ∀ (A : Lp ℂ 2 μT2), InHs 1 (fcoeff2 A) →
      (∫ z in Ω, (sc * (A (ofC_sq z₀ r₀ z)).re) ^ 2) ≤
        sc ^ 4 * twoPi ^ 2 * ∑' k : ℤ × ℤ, wt k * ‖fcoeff2 A k‖ ^ 2 := fun A hHs => by
    have hof : Measurable (ofC_sq z₀ r₀) := by unfold ofC_sq; fun_prop
    have hmap := map_ofC_sq_sqIoc z₀ hr₀
    have hchg : (∫ z in sqIoc z₀ r₀, ‖A (ofC_sq z₀ r₀ z)‖ ^ 2) = sc ^ 2 * ∫ p : ℝ × ℝ, ‖A p‖ ^ 2 ∂μT2 := by
      have h := integral_map hof.aemeasurable
        (((Lp.aestronglyMeasurable A).norm.pow 2).mono_ac (by rw [hmap]; exact Measure.smul_absolutelyContinuous))
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h
      exact h.symm
    have hi_sq : Integrable (fun z => ‖A (ofC_sq z₀ r₀ z)‖ ^ 2) (volume.restrict (sqIoc z₀ r₀)) := by
      have hA_sq : Integrable (fun p : ℝ × ℝ => ‖A p‖ ^ 2) (ENNReal.ofReal (sc ^ 2) • μT2) :=
        ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable A).norm).mp (Lp.memLp A).norm).smul_measure ENNReal.ofReal_ne_top
      exact (integrable_map_measure
        (((Lp.aestronglyMeasurable A).norm.pow 2).mono_ac (by rw [hmap]; exact Measure.smul_absolutelyContinuous))
        hof.aemeasurable).mp (hmap ▸ hA_sq)
    have hre_le : ∀ p : ℝ × ℝ, (A p).re ^ 2 ≤ ‖A p‖ ^ 2 := fun p => by
      have := Complex.abs_re_le_norm (A p)
      calc (A p).re ^ 2 = |(A p).re| ^ 2 := (sq_abs _).symm
        _ ≤ ‖A p‖ ^ 2 := by nlinarith only [this, abs_nonneg (A p).re, norm_nonneg (A p)]
    have hqmp := qmp_ofC_sq_sqIoc z₀ hr₀
    have hi_re : Integrable (fun z => (A (ofC_sq z₀ r₀ z)).re ^ 2) (volume.restrict Ω) :=
      (hi_sq.mono_measure (Measure.restrict_mono hΩ_sq le_rfl)).mono'
        (((Complex.continuous_re.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable A).comp_quasiMeasurePreserving hqmp)).mono_measure
          (Measure.restrict_mono hΩ_sq le_rfl)).pow 2)
        (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hre_le _)
    have hsq_Ω : (∫ z in Ω, (sc * (A (ofC_sq z₀ r₀ z)).re) ^ 2) ≤
        sc ^ 2 * ∫ z in sqIoc z₀ r₀, ‖A (ofC_sq z₀ r₀ z)‖ ^ 2 := by
      rw [show (fun z => (sc * (A (ofC_sq z₀ r₀ z)).re) ^ 2) = fun z => sc ^ 2 * (A (ofC_sq z₀ r₀ z)).re ^ 2 from
        funext fun _ => by ring, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg sc)
      exact (setIntegral_mono_on hi_re (hi_sq.mono_measure (Measure.restrict_mono hΩ_sq le_rfl))
        hΩo.measurableSet fun z _ => hre_le _).trans
        (setIntegral_mono_set hi_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall fun _ hz => hΩ_sq hz))
    have hsum := hasSum_sq_fcoeff2 (Lp.memLp A)
    have hpars : ∫ p : ℝ × ℝ, ‖A p‖ ^ 2 ∂μT2 ≤ twoPi ^ 2 * ∑' k : ℤ × ℤ, wt k * ‖fcoeff2 A k‖ ^ 2 := by
      have h1 : (twoPi ^ 2)⁻¹ * ∫ p : ℝ × ℝ, ‖A p‖ ^ 2 ∂μT2 = ∑' k : ℤ × ℤ, ‖fcoeff2 A k‖ ^ 2 := hsum.tsum_eq.symm
      have h2 : ∑' k : ℤ × ℤ, ‖fcoeff2 A k‖ ^ 2 ≤ ∑' k : ℤ × ℤ, wt k * ‖fcoeff2 A k‖ ^ 2 := by
        have hHs' : Summable (fun k : ℤ × ℤ => wt k * ‖fcoeff2 A k‖ ^ 2) := by
          change Summable (fun k : ℤ × ℤ => wt k ^ 1 * ‖fcoeff2 A k‖ ^ 2) at hHs
          simpa only [pow_one] using hHs
        refine hsum.summable.tsum_le_tsum (fun k => ?_) hHs'
        have hw1 : (1 : ℝ) ≤ wt k := wt_ge_one k
        nlinarith only [hw1, sq_nonneg ‖fcoeff2 A k‖]
      have htp : 0 < twoPi ^ 2 := sq_pos_of_pos twoPi_pos
      have := mul_le_mul_of_nonneg_left (h1.le.trans h2) htp.le
      rwa [← mul_assoc, mul_inv_cancel₀ htp.ne', one_mul] at this
    calc (∫ z in Ω, (sc * (A (ofC_sq z₀ r₀ z)).re) ^ 2)
        ≤ sc ^ 2 * (sc ^ 2 * ∫ p : ℝ × ℝ, ‖A p‖ ^ 2 ∂μT2) := by rwa [hchg] at hsq_Ω
      _ = sc ^ 4 * ∫ p : ℝ × ℝ, ‖A p‖ ^ 2 ∂μT2 := by ring
      _ ≤ sc ^ 4 * (twoPi ^ 2 * ∑' k : ℤ × ℤ, wt k * ‖fcoeff2 A k‖ ^ 2) := mul_le_mul_of_nonneg_left hpars (by positivity)
      _ = sc ^ 4 * twoPi ^ 2 * ∑' k : ℤ × ℤ, wt k * ‖fcoeff2 A k‖ ^ 2 := by ring
  have htsum_add : (∑' k : ℤ × ℤ, wt k * ‖fcoeff2 A₁ k‖ ^ 2) + (∑' k : ℤ × ℤ, wt k * ‖fcoeff2 A₂ k‖ ^ 2) =
      ∑' k : ℤ × ℤ, wt k * (‖fcoeff2 A₁ k‖ ^ 2 + ‖fcoeff2 A₂ k‖ ^ 2) := by
    have hs1 : Summable (fun k : ℤ × ℤ => wt k * ‖fcoeff2 A₁ k‖ ^ 2) := by
      change Summable (fun k : ℤ × ℤ => wt k ^ 1 * ‖fcoeff2 A₁ k‖ ^ 2) at hH1
      simpa only [pow_one] using hH1
    have hs2 : Summable (fun k : ℤ × ℤ => wt k * ‖fcoeff2 A₂ k‖ ^ 2) := by
      change Summable (fun k : ℤ × ℤ => wt k ^ 1 * ‖fcoeff2 A₂ k‖ ^ 2) at hH2
      simpa only [pow_one] using hH2
    rw [← hs1.tsum_add hs2]; congr 1; funext k; ring
  rw [integral_add hA1_l2.integrable_sq hA2_l2.integrable_sq]
  calc (∫ z in Ω, (sc * (A₁ (ofC_sq z₀ r₀ z)).re) ^ 2) + (∫ z in Ω, (sc * (A₂ (ofC_sq z₀ r₀ z)).re) ^ 2)
      ≤ sc ^ 4 * twoPi ^ 2 * (∑' k : ℤ × ℤ, wt k * ‖fcoeff2 A₁ k‖ ^ 2) +
        sc ^ 4 * twoPi ^ 2 * (∑' k : ℤ × ℤ, wt k * ‖fcoeff2 A₂ k‖ ^ 2) := add_le_add (hre_bound A₁ hH1) (hre_bound A₂ hH2)
    _ = sc ^ 4 * twoPi ^ 2 * ∑' k : ℤ × ℤ, wt k * (‖fcoeff2 A₁ k‖ ^ 2 + ‖fcoeff2 A₂ k‖ ^ 2) := by rw [← mul_add, htsum_add]
    _ ≤ sc ^ 4 * twoPi ^ 2 * (C * ∫ z in Ω, B z ^ 2) := mul_le_mul_of_nonneg_left hbd_H (by positivity)
    _ = sc ^ 4 * twoPi ^ 2 * C * ∫ z in Ω, B z ^ 2 := by ring

private lemma continuous_moll_bounded {B : ℂ → ℝ} {M_B σ : ℝ} (hM_nn : 0 ≤ M_B) (hσ : 0 < σ)
    (hB_m : Measurable B) (hB_bd : ∀ z, |B z| ≤ M_B) : Continuous (moll σ B) := by
  unfold moll
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let σ2 : ℝ := Real.sqrt 2 * σ
  have hσ2 : 0 < σ2 := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hσ
  have hσ2_sq : σ2 ^ 2 = 2 * σ ^ 2 := by dsimp [σ2]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  let C_dom : ℝ := 2 * Real.exp (1 / σ ^ 2) * M_B
  refine continuousAt_of_dominated (bound := fun w : ℂ => C_dom * gauss σ2 (z - w))
    (Filter.Eventually.of_forall fun z' =>
      (((gauss_contDiff_top (δ := σ)).continuous.comp (continuous_const.sub continuous_id)).measurable.mul hB_m).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z one_pos) fun z' hz' =>
      Filter.Eventually.of_forall fun w => by
        rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (gauss_pos hσ _).le, Real.norm_eq_abs]
        have hd : ‖z - w‖ ^ 2 ≤ 2 * ‖z' - w‖ ^ 2 + 2 := by
          have ht : ‖z - w‖ ≤ ‖z - z'‖ + ‖z' - w‖ := by
            have := norm_sub_le (z - z') (w - z')
            rw [show (z - z') - (w - z') = z - w by ring, norm_sub_rev w z'] at this; exact this
          have hz1 : ‖z - z'‖ ≤ 1 := by rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.mp hz').le
          nlinarith only [ht, hz1, norm_nonneg (z - w), norm_nonneg (z' - w), sq_nonneg (‖z' - w‖ - 1)]
        have hgb : gauss σ (z' - w) ≤ 2 * Real.exp (1 / σ ^ 2) * gauss σ2 (z - w) := by
          unfold gauss; rw [hσ2_sq]
          have hpre : (Real.pi * σ ^ 2)⁻¹ = 2 * (Real.pi * (2 * σ ^ 2))⁻¹ := by
            field_simp [Real.pi_ne_zero, hσ.ne']
          have hexp : -‖z' - w‖ ^ 2 / σ ^ 2 ≤ 1 / σ ^ 2 + -‖z - w‖ ^ 2 / (2 * σ ^ 2) := by
            rw [show (1 : ℝ) / σ ^ 2 + -‖z - w‖ ^ 2 / (2 * σ ^ 2) = (2 - ‖z - w‖ ^ 2) / (2 * σ ^ 2) by
              field_simp [hσ.ne']; ring,
              div_le_div_iff₀ (sq_pos_of_pos hσ) (mul_pos (by norm_num) (sq_pos_of_pos hσ))]
            nlinarith only [hd, sq_pos_of_pos hσ]
          have hre := Real.exp_le_exp.mpr hexp; rw [Real.exp_add] at hre
          rw [hpre]; have hp : 0 ≤ (Real.pi * (2 * σ ^ 2))⁻¹ := by positivity
          nlinarith only [hre, hp]
        calc gauss σ (z' - w) * |B w|
            ≤ gauss σ (z' - w) * M_B := mul_le_mul_of_nonneg_left (hB_bd w) (gauss_pos hσ _).le
          _ ≤ (2 * Real.exp (1 / σ ^ 2) * gauss σ2 (z - w)) * M_B := mul_le_mul_of_nonneg_right hgb hM_nn
          _ = C_dom * gauss σ2 (z - w) := by dsimp [C_dom]; ring)
    (((integrable_gauss hσ2).comp_sub_left z).const_mul C_dom)
    (Filter.Eventually.of_forall fun w =>
      (((gauss_contDiff_top (δ := σ)).continuous.comp (continuous_id.sub continuous_const)).smul continuous_const).continuousAt)

/-- Pointwise a.e. convergence and `L²` convergence for Gaussian mollification of a bounded a.e.-continuous function. -/
lemma moll_tendsto_l2_of_bounded_ae_cont {B : ℂ → ℝ} {S_bad B_big : Set ℂ} {M_B : ℝ}
    (hM_nn : 0 ≤ M_B) (hB_m : Measurable B) (hB_bd : ∀ z, |B z| ≤ M_B)
    (hbad_zero : volume S_bad = 0)
    (hcont : ∀ z ∉ S_bad, ContinuousAt B z)
    (hBbig_fin : volume B_big < ⊤) :
    Tendsto (fun σ : ℝ => ∫ z in B_big, (moll σ B z - B z) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hm_bd : ∀ σ : ℝ, 0 < σ → ∀ z : ℂ, |moll σ B z| ≤ M_B := fun σ hσ z => by
    unfold moll
    have hi : Integrable (fun w : ℂ => gauss σ (z - w) * M_B) volume :=
      ((integrable_gauss hσ).comp_sub_left z).mul_const M_B
    have hgi : Integrable (fun w : ℂ => gauss σ (z - w) * B w) volume :=
      hi.mono' (((gauss_contDiff_top (δ := σ)).continuous.comp (continuous_const.sub continuous_id)).measurable.mul hB_m).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => by
          rw [norm_mul, Real.norm_of_nonneg (gauss_pos hσ _).le, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hB_bd w) (gauss_pos hσ _).le)
    have h1 : |∫ w : ℂ, gauss σ (z - w) • B w| ≤ ∫ w : ℂ, gauss σ (z - w) * M_B :=
      (norm_integral_le_integral_norm _).trans (integral_mono hgi.norm hi fun w => by
        show ‖gauss σ (z - w) * B w‖ ≤ gauss σ (z - w) * M_B
        rw [norm_mul, Real.norm_of_nonneg (gauss_pos hσ _).le, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB_bd w) (gauss_pos hσ _).le)
    have h2 : ∫ w : ℂ, gauss σ (z - w) * M_B = M_B := by
      rw [integral_mul_const, integral_sub_left_eq_self (gauss σ) volume z, integral_gauss hσ, one_mul]
    simpa [Real.norm_eq_abs, smul_eq_mul, h2] using h1
  have hpt : ∀ z ∉ S_bad, Tendsto (fun σ : ℝ => (moll σ B z - B z) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro z hz
    have ht : Tendsto (fun σ : ℝ => moll σ B z) (nhdsWithin 0 (Set.Ioi 0)) (nhds (B z)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hcont z hz) (ε / 2) (half_pos hε)
      have htail_lim : Tendsto (fun σ : ℝ => (4 * M_B + 1) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have harg : Tendsto (fun σ : ℝ => -r ^ 2 / (2 * σ ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
          have hsq : Tendsto (fun σ : ℝ => 2 * σ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have hc : Continuous (fun σ : ℝ => 2 * σ ^ 2) := by fun_prop
            have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
            simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using h0
          rw [Filter.tendsto_atBot]; intro M
          let c : ℝ := max (-M) 1
          have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_right _ _)
          filter_upwards [hsq.eventually (Iio_mem_nhds (div_pos (sq_pos_of_pos hr_pos) hc)), self_mem_nhdsWithin]
            with σ hσ_lt hσ_pos
          have hd_pos : 0 < 2 * σ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (Set.mem_Ioi.mp hσ_pos))
          have h1 : c * (2 * σ ^ 2) < r ^ 2 :=
            calc c * (2 * σ ^ 2) < c * (r ^ 2 / c) := mul_lt_mul_of_pos_left (Set.mem_Iio.mp hσ_lt) hc
              _ = r ^ 2 := mul_div_cancel₀ (r ^ 2) hc.ne'
          rw [div_le_iff₀ hd_pos]; nlinarith only [h1, le_max_left (-M) 1, hd_pos]
        simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (4 * M_B + 1)
      obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.tendsto_nhdsWithin_nhds.mp htail_lim) (ε / 2) (half_pos hε)
      refine ⟨δ, hδ_pos, fun σ hσ_pos hσ_lt => ?_⟩
      have hσ : 0 < σ := Set.mem_Ioi.mp hσ_pos
      have hsub : moll σ B z - B z = ∫ y : ℂ, gauss σ y • (B (z - y) - B z) := by
        rw [moll_eq_sub σ B z]
        have hi1 : Integrable (fun y : ℂ => gauss σ y • B (z - y)) volume :=
          ((integrable_gauss hσ).mul_const M_B).mono'
            ((gauss_contDiff_top (δ := σ)).continuous.measurable.mul (hB_m.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun y => by
              rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (gauss_pos hσ _).le, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hB_bd _) (gauss_pos hσ _).le)
        have hi2 : Integrable (fun y : ℂ => gauss σ y • B z) volume := (integrable_gauss hσ).smul_const (B z)
        have h1 : ∫ y : ℂ, gauss σ y • B z = B z := by rw [integral_smul_const, integral_gauss hσ, one_smul]
        calc (∫ y : ℂ, gauss σ y • B (z - y)) - B z
            = (∫ y : ℂ, gauss σ y • B (z - y)) - ∫ y : ℂ, gauss σ y • B z := by rw [h1]
          _ = ∫ y : ℂ, (gauss σ y • B (z - y) - gauss σ y • B z) := (integral_sub hi1 hi2).symm
          _ = ∫ y : ℂ, gauss σ y • (B (z - y) - B z) := integral_congr_ae (Filter.Eventually.of_forall fun y => (smul_sub _ _ _).symm)
      have hi_tot : Integrable (fun y : ℂ => gauss σ y * |B (z - y) - B z|) volume :=
        ((integrable_gauss hσ).mul_const (2 * M_B)).mono'
          ((gauss_contDiff_top (δ := σ)).continuous.measurable.mul
            ((hB_m.comp (measurable_const.sub measurable_id)).sub measurable_const |>.abs)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => by
            rw [norm_mul, Real.norm_of_nonneg (gauss_pos hσ _).le, Real.norm_of_nonneg (abs_nonneg _)]
            exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [hB_bd (z - y), hB_bd z])) (gauss_pos hσ _).le)
      have hdiff_le : |∫ y : ℂ, gauss σ y • (B (z - y) - B z)| ≤ ∫ y : ℂ, gauss σ y * |B (z - y) - B z| :=
        (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => norm_nonneg _) hi_tot
          (Filter.Eventually.of_forall fun y => by
            show ‖gauss σ y * (B (z - y) - B z)‖ ≤ gauss σ y * |B (z - y) - B z|
            rw [norm_mul, Real.norm_of_nonneg (gauss_pos hσ _).le, Real.norm_eq_abs]))
      have hsplit : (∫ y : ℂ, gauss σ y * |B (z - y) - B z|) =
          (∫ y in Metric.ball (0 : ℂ) r, gauss σ y * |B (z - y) - B z|) +
          (∫ y in (Metric.ball (0 : ℂ) r)ᶜ, gauss σ y * |B (z - y) - B z|) :=
        (integral_add_compl Metric.isOpen_ball.measurableSet hi_tot).symm
      have hin : ∫ y in Metric.ball (0 : ℂ) r, gauss σ y * |B (z - y) - B z| ≤ ε / 2 :=
        calc ∫ y in Metric.ball (0 : ℂ) r, gauss σ y * |B (z - y) - B z|
            ≤ ∫ y in Metric.ball (0 : ℂ) r, gauss σ y * (ε / 2) :=
              setIntegral_mono_on hi_tot.integrableOn ((integrable_gauss hσ).mul_const _).integrableOn
                Metric.isOpen_ball.measurableSet fun y hy => mul_le_mul_of_nonneg_left
                  (by have hdy : dist (z - y) z < r := by simpa [dist_eq_norm] using hy
                      exact (Real.dist_eq _ _ ▸ hr hdy).le) (gauss_pos hσ _).le
          _ ≤ ∫ y : ℂ, gauss σ y * (ε / 2) :=
              setIntegral_le_integral ((integrable_gauss hσ).mul_const _)
                (Filter.Eventually.of_forall fun _ => mul_nonneg (gauss_pos hσ _).le (half_pos hε).le)
          _ = ε / 2 := by rw [integral_mul_const, integral_gauss hσ, one_mul]
      have hout : ∫ y in (Metric.ball (0 : ℂ) r)ᶜ, gauss σ y * |B (z - y) - B z| < ε / 2 := by
        have heq_set : (Metric.ball (0 : ℂ) r)ᶜ = {y : ℂ | r ≤ ‖y‖} := by ext y; simp [Metric.mem_ball, dist_eq_norm]
        have h1 : ∫ y in (Metric.ball (0 : ℂ) r)ᶜ, gauss σ y * |B (z - y) - B z| ≤
            (2 * M_B) * ∫ y in {y : ℂ | r ≤ ‖y‖}, gauss σ y := by
          rw [heq_set, ← integral_const_mul]
          refine setIntegral_mono_on (heq_set ▸ hi_tot.integrableOn)
            ((integrable_gauss hσ).const_mul _).integrableOn
            (isClosed_le continuous_const continuous_norm).measurableSet fun y _ => by
              have hab : |B (z - y) - B z| ≤ 2 * M_B := (abs_sub _ _).trans (by linarith only [hB_bd (z - y), hB_bd z])
              have hm := mul_le_mul_of_nonneg_left hab (gauss_pos hσ y).le
              linarith only [hm]
        have h2 : (2 * M_B) * ∫ y in {y : ℂ | r ≤ ‖y‖}, gauss σ y ≤
            (4 * M_B + 1) * Real.exp (-r ^ 2 / (2 * σ ^ 2)) :=
          calc (2 * M_B) * ∫ y in {y : ℂ | r ≤ ‖y‖}, gauss σ y
              ≤ (2 * M_B) * (2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))) :=
                mul_le_mul_of_nonneg_left (integral_gauss_tail hσ hr_pos.le) (by linarith only [hM_nn])
            _ = (4 * M_B) * Real.exp (-r ^ 2 / (2 * σ ^ 2)) := by ring
            _ ≤ (4 * M_B + 1) * Real.exp (-r ^ 2 / (2 * σ ^ 2)) :=
                mul_le_mul_of_nonneg_right (by linarith only []) (Real.exp_pos _).le
        have h3 := hδ hσ_pos hσ_lt
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by linarith only [hM_nn]) (Real.exp_pos _).le)] at h3
        linarith only [h1, h2, h3]
      rw [Real.dist_eq, hsub]
      linarith only [hdiff_le, hsplit, hin, hout]
    simpa [sub_self] using (ht.sub_const (B z)).pow 2
  have hae_pt : ∀ᵐ z ∂(volume.restrict B_big),
      Tendsto (fun σ : ℝ => (moll σ B z - B z) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (ae_restrict_of_ae (ae_iff.mpr (by simpa [Classical.not_not] using hbad_zero))).mono fun z hz => hpt z hz
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℂ => (2 * M_B) ^ 2)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun σ hσ =>
      (((continuous_moll_bounded hM_nn (Set.mem_Ioi.mp hσ) hB_m hB_bd).aestronglyMeasurable.sub
        hB_m.aestronglyMeasurable).pow 2))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun σ hσ => Filter.Eventually.of_forall fun z => by
      dsimp only [Pi.pow_apply, Pi.sub_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : |moll σ B z - B z| ≤ 2 * M_B := (abs_sub _ _).trans (by linarith only [hm_bd σ (Set.mem_Ioi.mp hσ) z, hB_bd z])
      rw [← sq_abs (moll σ B z - B z)]; nlinarith only [h1, abs_nonneg (moll σ B z - B z), hM_nn])
    (integrableOn_const (hs := hBbig_fin.ne))
    hae_pt
  simpa using hlim

private lemma integrableOn_mul_cont_ball {R : ℝ} {g ψ : ℂ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Metric.ball (0 : ℂ) R))) (hψ : Continuous ψ) :
    IntegrableOn (fun z => g z * ψ z) (Metric.ball (0 : ℂ) R) volume := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
          (isCompact_closedBall (0 : ℂ) R).measure_lt_top⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hψ.continuousOn
  have hψ_l2 : MemLp ψ 2 (volume.restrict (Metric.ball (0 : ℂ) R)) :=
    MemLp.of_bound hψ.aestronglyMeasurable (max M 0)
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz =>
        (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
  exact hg.integrable_mul hψ_l2

private lemma integrableOn_mul_ofReal_cont_ball {R : ℝ} {g ψ : ℂ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Metric.ball (0 : ℂ) R))) (hψ : Continuous ψ) :
    IntegrableOn (fun z => (g z : ℂ) * (ψ z : ℂ)) (Metric.ball (0 : ℂ) R) volume := by
  have hi := integrableOn_mul_cont_ball hg hψ
  exact (Complex.ofRealCLM.integrable_comp hi).congr
    (Filter.Eventually.of_forall fun z => by simp [Complex.ofReal_mul])

private lemma setIntegral_subset_eq_of_tsupport {U V : Set ℂ} (hUm : MeasurableSet U) (hVm : MeasurableSet V)
    (hVU : V ⊆ U) {f : ℂ → ℝ} (hzero : ∀ z ∈ U, z ∉ V → f z = 0) :
    ∫ z in U, f z = ∫ z in V, f z := by
  rw [← integral_indicator hUm, ← integral_indicator hVm]
  congr 1; funext z
  by_cases hzV : z ∈ V
  · rw [Set.indicator_of_mem (hVU hzV), Set.indicator_of_mem hzV]
  · rw [Set.indicator_of_notMem hzV]
    by_cases hzU : z ∈ U
    · rw [Set.indicator_of_mem hzU, hzero z hzU hzV]
    · rw [Set.indicator_of_notMem hzU]

private lemma setIntegral_subset_eq_of_tsupport_complex {U V : Set ℂ} (hUm : MeasurableSet U) (hVm : MeasurableSet V)
    (hVU : V ⊆ U) {f : ℂ → ℂ} (hzero : ∀ z ∈ U, z ∉ V → f z = 0) :
    ∫ z in U, f z = ∫ z in V, f z := by
  rw [← integral_indicator hUm, ← integral_indicator hVm]
  congr 1; funext z
  by_cases hzV : z ∈ V
  · rw [Set.indicator_of_mem (hVU hzV), Set.indicator_of_mem hzV]
  · rw [Set.indicator_of_notMem hzV]
    by_cases hzU : z ∈ U
    · rw [Set.indicator_of_mem hzU, hzero z hzU hzV]
    · rw [Set.indicator_of_notMem hzU]

/-- Given `Y_sm` from `dir2_smooth_Y_rep`, construct the smooth Biot–Savart vector potential
    `(A₀₁, A₀₂)` on `O_punc`, together with mollified global approximations `A_σ` on `B_big`
    whose curls equal `moll σ B_ε` and which converge to `(A₀₁, A₀₂)` in `L²(Ω)`. -/
lemma dir2_biot_savart_pair {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {Hε Y_sm : ℂ → ℝ} (hHε : ContDiff ℝ smTop Hε)
    {hε : ℝ} (hhε : 0 ≤ hε)
    (hY_sm_cd : ContDiffOn ℝ smTop Y_sm (Ω \ Set.range D.zs))
    (hY_bd : ∀ z ∈ Ω \ Set.range D.zs, |Y_sm z| ≤ hε) :
    let O_punc : Set ℂ := Ω \ Set.range D.zs
    let B_ε : ℂ → ℝ := fun z => if z ∈ O_punc then D.χ z * (Y_sm z + Hε z) else 0
    ∃ (R_big : ℝ) (A₀₁ A₀₂ : ℂ → ℝ),
      0 < R_big ∧
      closure Ω ⊆ Metric.ball (0 : ℂ) (R_big - 2) ∧
      ContDiffOn ℝ smTop A₀₁ O_punc ∧
      ContDiffOn ℝ smTop A₀₂ O_punc ∧
      MemLp A₀₁ 2 (volume.restrict Ω) ∧
      MemLp A₀₂ 2 (volume.restrict Ω) ∧
      (∀ z ∈ O_punc, dx A₀₂ z - dy A₀₁ z = B_ε z ∧ dx A₀₁ z + dy A₀₂ z = 0) ∧
      (∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ z in Ω, ((-A₀₂ z) * dx φ z + A₀₁ z * dy φ z - B_ε z * φ z) = 0) ∧
      (∀ τ > 0, ∃ (σ : ℝ) (A₁s A₂s : ℂ → ℝ),
        0 < σ ∧
        ContDiffOn ℝ smTop A₁s (Metric.ball (0 : ℂ) R_big) ∧
        ContDiffOn ℝ smTop A₂s (Metric.ball (0 : ℂ) R_big) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) R_big, dx A₂s z - dy A₁s z = moll σ B_ε z) ∧
        (∫ z in Ω, ((A₁s z - A₀₁ z) ^ 2 + (A₂s z - A₀₂ z) ^ 2)) ≤ τ ∧
        (∫ z in Ω, (moll σ B_ε z - B_ε z) ^ 2) ≤ τ) := by
  intro O_punc B_ε
  have hO_open : IsOpen O_punc := hΩ.1.sdiff (Set.finite_range D.zs).isClosed
  obtain ⟨R₀, hR₀⟩ := hΩ.2.2.1.isBounded.subset_closedBall (0 : ℂ)
  let R_big : ℝ := max R₀ 1 + 3
  have hR_big : 0 < R_big := by dsimp [R_big]; linarith only [le_max_right R₀ 1]
  have hcl_sub : closure Ω ⊆ Metric.ball (0 : ℂ) (R_big - 2) := fun z hz => by
    rw [Metric.mem_ball]; dsimp [R_big]; linarith only [Metric.mem_closedBall.mp (hR₀ hz), le_max_left R₀ 1]
  let B_big : Set ℂ := Metric.ball (0 : ℂ) R_big
  have hΩ_big : Ω ⊆ B_big := subset_closure.trans (hcl_sub.trans (Metric.ball_subset_ball (by linarith only [])))
  have hO_big : O_punc ⊆ B_big := Set.sdiff_subset.trans hΩ_big
  have hBbig_fin : volume B_big < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall (0 : ℂ) R_big).measure_lt_top
  have : IsFiniteMeasure (volume.restrict B_big) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨Mχ, hMχ⟩ := hΩ.2.2.1.exists_bound_of_continuousOn D.hχ_cd.continuous.continuousOn
  obtain ⟨MH, hMH⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hHε.continuous.continuousOn
  let M_B : ℝ := max Mχ 0 * (hε + max MH 0)
  have hMB_nn : 0 ≤ M_B := mul_nonneg (le_max_right _ _) (add_nonneg hhε (le_max_right _ _))
  have hB_bd : ∀ z : ℂ, |B_ε z| ≤ M_B := fun z => by
    dsimp [B_ε]; split_ifs with hz
    · rw [abs_mul]
      have h1 : |D.χ z| ≤ max Mχ 0 :=
        (show |D.χ z| ≤ Mχ from by simpa [Real.norm_eq_abs] using hMχ z (subset_closure hz.1)).trans (le_max_left _ _)
      have h2 : |Y_sm z + Hε z| ≤ hε + max MH 0 :=
        (abs_add_le _ _).trans (add_le_add (hY_bd z hz)
          ((show |Hε z| ≤ MH from by simpa [Real.norm_eq_abs] using hMH z (subset_closure hz.1)).trans (le_max_left _ _)))
      exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
    · simpa using hMB_nn
  have hB_m : Measurable B_ε := by
    have hY_ext_m : Measurable (O_punc.indicator Y_sm) := by
      refine measurable_of_isOpen fun U hU => ?_
      have heq : O_punc.indicator Y_sm ⁻¹' U =
          (O_punc ∩ (Y_sm ⁻¹' U)) ∪ (if (0 : ℝ) ∈ U then O_puncᶜ else ∅) := by
        ext z; by_cases hz : z ∈ O_punc
        · simp [hz]
        · by_cases h0 : (0 : ℝ) ∈ U <;> simp [hz, h0]
      rw [heq]
      have h1 : IsOpen (O_punc ∩ Y_sm ⁻¹' U) := by
        rw [isOpen_iff_mem_nhds]; intro z ⟨hzO, hzU⟩
        exact Filter.inter_mem (hO_open.mem_nhds hzO)
          ((hY_sm_cd.continuousOn.continuousAt (hO_open.mem_nhds hzO)).preimage_mem_nhds (hU.mem_nhds hzU))
      refine h1.measurableSet.union ?_
      split_ifs
      · exact hO_open.isClosed_compl.measurableSet
      · exact MeasurableSet.empty
    have heq : B_ε = O_punc.indicator (fun w => D.χ w * (O_punc.indicator Y_sm w + Hε w)) :=
      funext fun z => by by_cases hz : z ∈ O_punc <;> simp [B_ε, hz]
    rw [heq]
    exact (D.hχ_cd.continuous.measurable.mul (hY_ext_m.add hHε.continuous.measurable)).indicator hO_open.measurableSet
  have hB_l2_big : MemLp B_ε 2 (volume.restrict B_big) :=
    MemLp.of_bound hB_m.aestronglyMeasurable M_B (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hB_bd z)
  obtain ⟨C_l2, hCl2_nn, hbs_l2⟩ := biot_savart_l2_bound Metric.isOpen_ball hR_big subset_rfl
  obtain ⟨u₀, A₀₁_t, A₀₂_t, hu0_l2, hA01_l2, hA02_l2, _, hwg0, hcurl0, _⟩ := hbs_l2 B_ε hB_l2_big
  let r₀ : ℝ := R_big + 2
  let sc : ℝ := r₀ / Real.pi
  let u0_r : ℂ → ℝ := fun z => sc ^ 2 * (u₀ (ofC_sq 0 r₀ z)).re
  let A01_r : ℂ → ℝ := fun z => sc * (A₀₁_t (ofC_sq 0 r₀ z)).re
  let A02_r : ℂ → ℝ := fun z => sc * (A₀₂_t (ofC_sq 0 r₀ z)).re
  have hB_cd_O : ContDiffOn ℝ smTop B_ε O_punc :=
    (D.hχ_cd.contDiffOn.mul (hY_sm_cd.add hHε.contDiffOn)).congr fun z hz => by
      change (if z ∈ O_punc then D.χ z * (Y_sm z + Hε z) else 0) = _
      exact ite_eq_left_iff.mpr fun h => absurd hz h
  have hwg_O : HasWeakGrad O_punc (fun z => (u0_r z : ℂ)) (fun z => (-A02_r z : ℂ)) (fun z => (A01_r z : ℂ)) :=
    ⟨fun φ hφ hcs hts => by
      have h1 := hwg0.1 φ hφ hcs (hts.trans hO_big)
      have he1 := setIntegral_subset_eq_of_tsupport_complex Metric.isOpen_ball.measurableSet hO_open.measurableSet hO_big
        (f := fun z => (u0_r z : ℂ) * (dx φ z : ℂ)) fun z _ hn => by
          have hev : φ =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm => hn (hts hm)
          simp [dx_eq_fderiv (hφ.differentiable smTop_ne_zero z), hev.fderiv_eq]
      have he2 := setIntegral_subset_eq_of_tsupport_complex Metric.isOpen_ball.measurableSet hO_open.measurableSet hO_big
        (f := fun z => (-A02_r z : ℂ) * (φ z : ℂ)) fun z _ hn => by
          simp [image_eq_zero_of_notMem_tsupport fun hm => hn (hts hm)]
      rw [← he1, ← he2]; exact h1,
     fun φ hφ hcs hts => by
      have h1 := hwg0.2 φ hφ hcs (hts.trans hO_big)
      have he1 := setIntegral_subset_eq_of_tsupport_complex Metric.isOpen_ball.measurableSet hO_open.measurableSet hO_big
        (f := fun z => (u0_r z : ℂ) * (dy φ z : ℂ)) fun z _ hn => by
          have hev : φ =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm => hn (hts hm)
          simp [dy_eq_fderiv (hφ.differentiable smTop_ne_zero z), hev.fderiv_eq]
      have he2 := setIntegral_subset_eq_of_tsupport_complex Metric.isOpen_ball.measurableSet hO_open.measurableSet hO_big
        (f := fun z => (A01_r z : ℂ) * (φ z : ℂ)) fun z _ hn => by
          simp [image_eq_zero_of_notMem_tsupport fun hm => hn (hts hm)]
      rw [← he1, ← he2]; exact h1⟩
  have hcurl_O : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ O_punc →
      ∫ z in O_punc, ((-A02_r z) * dx φ z + A01_r z * dy φ z - B_ε z * φ z) = 0 := fun φ hφ hcs hts => by
    rw [← setIntegral_subset_eq_of_tsupport Metric.isOpen_ball.measurableSet hO_open.measurableSet hO_big
      fun z _ hn => by
        have hev : φ =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm => hn (hts hm)
        simp [dx_eq_fderiv (hφ.differentiable smTop_ne_zero z), dy_eq_fderiv (hφ.differentiable smTop_ne_zero z),
              hev.fderiv_eq, image_eq_zero_of_notMem_tsupport fun hm => hn (hts hm)]]
    exact hcurl0 φ hφ hcs (hts.trans hO_big)
  obtain ⟨A₀₁, A₀₂, hA01_cd, hA02_cd, hA01_ae_O, hA02_ae_O, hA0_pde⟩ :=
    biot_savart_smooth_on hO_open hB_cd_O
      (hu0_l2.mono_measure (Measure.restrict_mono hO_big le_rfl))
      (hA01_l2.mono_measure (Measure.restrict_mono hO_big le_rfl))
      (hA02_l2.mono_measure (Measure.restrict_mono hO_big le_rfl))
      hwg_O hcurl_O
  have hzero_range : volume (Set.range D.zs) = 0 := (Set.finite_range D.zs).measure_zero volume
  have hO_ae_Ω : ∀ {f g : ℂ → ℝ}, f =ᵐ[volume.restrict O_punc] g → f =ᵐ[volume.restrict Ω] g := by
    intro f g h
    change ∀ᵐ z ∂(volume.restrict Ω), f z = g z
    rw [ae_iff, Measure.restrict_apply' hΩ.1.measurableSet]
    have h1 : volume ({a | ¬f a = g a} ∩ O_punc) = 0 := by
      have := ae_iff.mp h; rwa [Measure.restrict_apply' hO_open.measurableSet] at this
    exact le_antisymm ((measure_mono (show {a | ¬f a = g a} ∩ Ω ⊆ ({a | ¬f a = g a} ∩ O_punc) ∪ Set.range D.zs from
      fun z ⟨hneq, hzΩ⟩ =>
        by by_cases hO : z ∈ O_punc; exact Or.inl ⟨hneq, hO⟩
           exact Or.inr (by by_contra hnr; exact hO ⟨hzΩ, hnr⟩))).trans
      ((measure_union_le _ _).trans (by rw [h1, hzero_range, add_zero]))) bot_le
  have hA01_ae_Ω : A₀₁ =ᵐ[volume.restrict Ω] A01_r := hO_ae_Ω hA01_ae_O
  have hA02_ae_Ω : A₀₂ =ᵐ[volume.restrict Ω] A02_r := hO_ae_Ω hA02_ae_O
  refine ⟨R_big, A₀₁, A₀₂, hR_big, hcl_sub, hA01_cd, hA02_cd,
    (hA01_l2.mono_measure (Measure.restrict_mono hΩ_big le_rfl)).ae_eq hA01_ae_Ω.symm,
    (hA02_l2.mono_measure (Measure.restrict_mono hΩ_big le_rfl)).ae_eq hA02_ae_Ω.symm,
    hA0_pde, ?_, ?_⟩
  · intro φ hφ hcs hts
    have h1 : ∫ z in Ω, ((-A02_r z) * dx φ z + A01_r z * dy φ z - B_ε z * φ z) = 0 := by
      rw [← setIntegral_subset_eq_of_tsupport Metric.isOpen_ball.measurableSet hΩ.1.measurableSet hΩ_big
        fun z _ hn => by
          have hev : φ =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm => hn (hts hm)
          simp [dx_eq_fderiv (hφ.differentiable smTop_ne_zero z), dy_eq_fderiv (hφ.differentiable smTop_ne_zero z),
                hev.fderiv_eq, image_eq_zero_of_notMem_tsupport fun hm => hn (hts hm)]]
      exact hcurl0 φ hφ hcs (hts.trans hΩ_big)
    rw [← h1]
    exact integral_congr_ae (by filter_upwards [hA01_ae_Ω, hA02_ae_Ω] with z h1z h2z; rw [h1z, h2z])
  · intro τ hτ
    let S_bad : Set ℂ := frontier Ω ∪ Set.range D.zs
    have hbad_zero : volume S_bad = 0 := by
      have hfr0 : volume (frontier Ω) = 0 := by
        simpa only [Set.image_id] using volume_frontier_zero hΩ (P := id) contDiff_id
      have hle := measure_union_le (μ := volume) (frontier Ω) (Set.range D.zs)
      rw [hfr0, hzero_range, add_zero] at hle
      exact le_antisymm hle bot_le
    have hcont_B : ∀ z ∉ S_bad, ContinuousAt B_ε z := fun z hz => by
      have hnfr : z ∉ frontier Ω := fun h => hz (Or.inl h)
      have hnr : z ∉ Set.range D.zs := fun h => hz (Or.inr h)
      by_cases hzΩ : z ∈ Ω
      · have hzO : z ∈ O_punc := ⟨hzΩ, hnr⟩
        have hev : B_ε =ᶠ[nhds z] fun w => D.χ w * (Y_sm w + Hε w) :=
          Filter.eventually_of_mem (hO_open.mem_nhds hzO) fun w hw => by
            change (if w ∈ O_punc then _ else _) = _; exact ite_eq_left_iff.mpr fun h => absurd hw h
        exact (D.hχ_cd.continuous.continuousAt.mul
          ((hY_sm_cd.continuousOn.continuousAt (hO_open.mem_nhds hzO)).add hHε.continuous.continuousAt)).congr hev.symm
      · have hnotcl : z ∉ closure Ω := fun hcl => hnfr ⟨hcl, fun hi => hzΩ (interior_subset hi)⟩
        have hev : B_ε =ᶠ[nhds z] 0 :=
          Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hnotcl) fun w hw => by
            change (if w ∈ O_punc then _ else _) = 0; exact ite_eq_right_iff.mpr fun h => absurd (subset_closure h.1) hw
        exact continuousAt_const.congr hev.symm
    have htend := moll_tendsto_l2_of_bounded_ae_cont hMB_nn hB_m hB_bd hbad_zero hcont_B hBbig_fin
    let ε_B : ℝ := min τ (τ / (C_l2 + 1))
    have hεB_pos : 0 < ε_B := lt_min hτ (div_pos hτ (add_pos_of_nonneg_of_pos hCl2_nn one_pos))
    obtain ⟨δ_σ, hδσ_pos, hδσ⟩ := (Metric.tendsto_nhdsWithin_nhds.mp htend) ε_B hεB_pos
    let σ : ℝ := δ_σ / 2
    have hσ_pos : 0 < σ := half_pos hδσ_pos
    have hB_diff_le : ∫ z in B_big, (moll σ B_ε z - B_ε z) ^ 2 ≤ ε_B := by
      have hdist : dist σ 0 < δ_σ :=
        calc dist σ 0 = |σ| := by rw [Real.dist_eq, sub_zero]
          _ = σ := abs_of_pos hσ_pos
          _ < δ_σ := half_lt_self hδσ_pos
      have h := hδσ hσ_pos hdist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h
      exact h.le
    have hBσ_cd : ContDiff ℝ ⊤ (moll σ B_ε) := by
      have hsupp : ∀ w ∉ closure Ω, B_ε w = 0 := fun w hw => by
        change (if w ∈ O_punc then _ else _) = 0; exact ite_eq_right_iff.mpr fun h => absurd (subset_closure h.1) hw
      have hB_on : IntegrableOn B_ε (closure Ω) volume :=
        (integrableOn_const (C := M_B) (hs := hΩ.2.2.1.measure_lt_top.ne)).mono' hB_m.aestronglyMeasurable
          (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hB_bd w)
      have hB_int_all : Integrable B_ε volume := by
        rw [show B_ε = (closure Ω).indicator B_ε from funext fun w => by
          by_cases hw : w ∈ closure Ω
          · simp [hw]
          · simp [hw, hsupp w hw]]
        exact (integrable_indicator_iff isClosed_closure.measurableSet).mpr hB_on
      exact moll_contDiff_top_real hσ_pos hΩ.2.2.1 hB_int_all hsupp
    have hBσ_sm : ContDiff ℝ smTop (moll σ B_ε) := hBσ_cd.of_le smTop_le_top
    have hBσ_l2_big : MemLp (moll σ B_ε) 2 (volume.restrict B_big) := by
      obtain ⟨Mσ, hMσ⟩ := (isCompact_closedBall (0 : ℂ) R_big).exists_bound_of_continuousOn hBσ_sm.continuous.continuousOn
      exact MemLp.of_bound hBσ_sm.continuous.aestronglyMeasurable (max Mσ 0)
        ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz =>
          (hMσ z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
    obtain ⟨ud, Ad1_t, Ad2_t, hud_l2, hAd1_l2, hAd2_l2, hAd_bd, hwg_d, hcurl_d, _⟩ :=
      hbs_l2 (fun z => moll σ B_ε z - B_ε z) (hBσ_l2_big.sub hB_l2_big)
    let ud_r : ℂ → ℝ := fun z => sc ^ 2 * (ud (ofC_sq 0 r₀ z)).re
    let Ad1_r : ℂ → ℝ := fun z => sc * (Ad1_t (ofC_sq 0 r₀ z)).re
    let Ad2_r : ℂ → ℝ := fun z => sc * (Ad2_t (ofC_sq 0 r₀ z)).re
    have hwg_sum : HasWeakGrad B_big
        (fun z => (((fun z => sc ^ 2 * (u₀ (ofC_sq 0 r₀ z)).re) + (fun z => sc ^ 2 * (ud (ofC_sq 0 r₀ z)).re)) z : ℂ))
        (fun z => -(((fun z => sc * (A₀₂_t (ofC_sq 0 r₀ z)).re) + (fun z => sc * (Ad2_t (ofC_sq 0 r₀ z)).re)) z : ℂ))
        (fun z => (((fun z => sc * (A₀₁_t (ofC_sq 0 r₀ z)).re) + (fun z => sc * (Ad1_t (ofC_sq 0 r₀ z)).re)) z : ℂ)) :=
      ⟨fun φ hφ hcs hts => by
        have h1 := hwg0.1 φ hφ hcs hts; have h2 := hwg_d.1 φ hφ hcs hts
        have he1 : (∫ z in B_big, ((u0_r z + ud_r z : ℝ) : ℂ) * (dx φ z : ℂ)) =
            (∫ z in B_big, (u0_r z : ℂ) * (dx φ z : ℂ)) + ∫ z in B_big, (ud_r z : ℂ) * (dx φ z : ℂ) := by
          rw [← integral_add (integrableOn_mul_ofReal_cont_ball hu0_l2 (contDiff_dx hφ).continuous)
            (integrableOn_mul_ofReal_cont_ball hud_l2 (contDiff_dx hφ).continuous)]
          exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
            dsimp only [u0_r, ud_r, sc, r₀]; push_cast; ring
        have he2 : (∫ z in B_big, (-(A02_r z + Ad2_r z : ℝ) : ℂ) * (φ z : ℂ)) =
            (∫ z in B_big, (-A02_r z : ℂ) * (φ z : ℂ)) + ∫ z in B_big, (-Ad2_r z : ℂ) * (φ z : ℂ) := by
          have ha0 : IntegrableOn (fun z => (-A02_r z : ℂ) * (φ z : ℂ)) B_big volume :=
            (integrableOn_mul_ofReal_cont_ball hA02_l2 hφ.continuous).neg.congr
              (Filter.Eventually.of_forall fun z => by dsimp only [A02_r, sc, r₀, Pi.neg_apply]; ring)
          have had : IntegrableOn (fun z => (-Ad2_r z : ℂ) * (φ z : ℂ)) B_big volume :=
            (integrableOn_mul_ofReal_cont_ball hAd2_l2 hφ.continuous).neg.congr
              (Filter.Eventually.of_forall fun z => by dsimp only [Ad2_r, sc, r₀, Pi.neg_apply]; ring)
          rw [← integral_add ha0 had]
          exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by push_cast; ring
        change (∫ z in B_big, ((u0_r z + ud_r z : ℝ) : ℂ) * (dx φ z : ℂ)) =
            -∫ z in B_big, (-(A02_r z + Ad2_r z : ℝ) : ℂ) * (φ z : ℂ)
        rw [he1, he2]
        have h1' : (∫ z in B_big, (u0_r z : ℂ) * (dx φ z : ℂ)) = -∫ z in B_big, (-A02_r z : ℂ) * (φ z : ℂ) := h1
        have h2' : (∫ z in B_big, (ud_r z : ℂ) * (dx φ z : ℂ)) = -∫ z in B_big, (-Ad2_r z : ℂ) * (φ z : ℂ) := h2
        rw [h1', h2']; ring,
       fun φ hφ hcs hts => by
        have h1 := hwg0.2 φ hφ hcs hts; have h2 := hwg_d.2 φ hφ hcs hts
        have he1 : (∫ z in B_big, ((u0_r z + ud_r z : ℝ) : ℂ) * (dy φ z : ℂ)) =
            (∫ z in B_big, (u0_r z : ℂ) * (dy φ z : ℂ)) + ∫ z in B_big, (ud_r z : ℂ) * (dy φ z : ℂ) := by
          rw [← integral_add (integrableOn_mul_ofReal_cont_ball hu0_l2 (contDiff_dy hφ).continuous)
            (integrableOn_mul_ofReal_cont_ball hud_l2 (contDiff_dy hφ).continuous)]
          exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
            dsimp only [u0_r, ud_r, sc, r₀]; push_cast; ring
        have he2 : (∫ z in B_big, ((A01_r z + Ad1_r z : ℝ) : ℂ) * (φ z : ℂ)) =
            (∫ z in B_big, (A01_r z : ℂ) * (φ z : ℂ)) + ∫ z in B_big, (Ad1_r z : ℂ) * (φ z : ℂ) := by
          rw [← integral_add (integrableOn_mul_ofReal_cont_ball hA01_l2 hφ.continuous)
            (integrableOn_mul_ofReal_cont_ball hAd1_l2 hφ.continuous)]
          exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
            dsimp only [A01_r, Ad1_r, sc, r₀]; push_cast; ring
        change (∫ z in B_big, ((u0_r z + ud_r z : ℝ) : ℂ) * (dy φ z : ℂ)) =
            -∫ z in B_big, ((A01_r z + Ad1_r z : ℝ) : ℂ) * (φ z : ℂ)
        rw [he1, he2]
        have h1' : (∫ z in B_big, (u0_r z : ℂ) * (dy φ z : ℂ)) = -∫ z in B_big, (A01_r z : ℂ) * (φ z : ℂ) := h1
        have h2' : (∫ z in B_big, (ud_r z : ℂ) * (dy φ z : ℂ)) = -∫ z in B_big, (Ad1_r z : ℂ) * (φ z : ℂ) := h2
        rw [h1', h2']; ring⟩
    have hcurl_sum : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ B_big →
        ∫ z in B_big, (-(((fun z => sc * (A₀₂_t (ofC_sq 0 r₀ z)).re) + (fun z => sc * (Ad2_t (ofC_sq 0 r₀ z)).re)) z) * dx φ z +
          (((fun z => sc * (A₀₁_t (ofC_sq 0 r₀ z)).re) + (fun z => sc * (Ad1_t (ofC_sq 0 r₀ z)).re)) z) * dy φ z -
          moll σ B_ε z * φ z) = 0 :=
      fun φ hφ hcs hts => by
        have h1 : ∫ z in B_big, (-A02_r z * dx φ z + A01_r z * dy φ z - B_ε z * φ z) = 0 := hcurl0 φ hφ hcs hts
        have h2 : ∫ z in B_big, (-Ad2_r z * dx φ z + Ad1_r z * dy φ z - (moll σ B_ε z - B_ε z) * φ z) = 0 := hcurl_d φ hφ hcs hts
        have hi0 : IntegrableOn (fun z => -A02_r z * dx φ z + A01_r z * dy φ z - B_ε z * φ z) B_big volume :=
          ((integrableOn_mul_cont_ball hA02_l2.neg (contDiff_dx hφ).continuous).add
            (integrableOn_mul_cont_ball hA01_l2 (contDiff_dy hφ).continuous)).sub
            (integrableOn_mul_cont_ball hB_l2_big hφ.continuous)
        have hid : IntegrableOn (fun z => -Ad2_r z * dx φ z + Ad1_r z * dy φ z - (moll σ B_ε z - B_ε z) * φ z) B_big volume :=
          ((integrableOn_mul_cont_ball hAd2_l2.neg (contDiff_dx hφ).continuous).add
            (integrableOn_mul_cont_ball hAd1_l2 (contDiff_dy hφ).continuous)).sub
            (integrableOn_mul_cont_ball (hBσ_l2_big.sub hB_l2_big) hφ.continuous)
        have hfun : (∫ z in B_big, (-(A02_r z + Ad2_r z) * dx φ z + (A01_r z + Ad1_r z) * dy φ z - moll σ B_ε z * φ z)) =
            ∫ z in B_big, ((-A02_r z * dx φ z + A01_r z * dy φ z - B_ε z * φ z) +
              (-Ad2_r z * dx φ z + Ad1_r z * dy φ z - (moll σ B_ε z - B_ε z) * φ z)) :=
          setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by ring
        change (∫ z in B_big, (-(A02_r z + Ad2_r z) * dx φ z + (A01_r z + Ad1_r z) * dy φ z - moll σ B_ε z * φ z)) = 0
        rw [hfun, integral_add hi0 hid, h1, h2, add_zero]
    obtain ⟨A₁s, A₂s, hA1s_cd, hA2s_cd, hA1s_ae, hA2s_ae, hAs_pde⟩ :=
      biot_savart_smooth_on Metric.isOpen_ball hBσ_sm.contDiffOn
        (hu0_l2.add hud_l2) (hA01_l2.add hAd1_l2) (hA02_l2.add hAd2_l2) hwg_sum hcurl_sum
    refine ⟨σ, A₁s, A₂s, hσ_pos, hA1s_cd, hA2s_cd, fun z hz => (hAs_pde z hz).1, ?_, ?_⟩
    · have hA1s_Ω : A₁s =ᵐ[volume.restrict Ω] fun z => A01_r z + Ad1_r z :=
        ae_restrict_of_ae_restrict_of_subset hΩ_big hA1s_ae
      have hA2s_Ω : A₂s =ᵐ[volume.restrict Ω] fun z => A02_r z + Ad2_r z :=
        ae_restrict_of_ae_restrict_of_subset hΩ_big hA2s_ae
      have heq_int : (∫ z in Ω, ((A₁s z - A₀₁ z) ^ 2 + (A₂s z - A₀₂ z) ^ 2)) =
          ∫ z in Ω, (Ad1_r z ^ 2 + Ad2_r z ^ 2) :=
        integral_congr_ae (by
          filter_upwards [hA1s_Ω, hA2s_Ω, hA01_ae_Ω, hA02_ae_Ω] with z h1s h2s h10 h20
          rw [h1s, h2s, h10, h20]; ring)
      rw [heq_int]
      have hmono := setIntegral_mono_set (hAd1_l2.integrable_sq.add hAd2_l2.integrable_sq)
        (Filter.Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Filter.Eventually.of_forall fun _ hz => hΩ_big hz)
      have hCl2_1 : C_l2 * ε_B ≤ τ := by
        have hpos : 0 < C_l2 + 1 := add_pos_of_nonneg_of_pos hCl2_nn one_pos
        calc C_l2 * ε_B ≤ (C_l2 + 1) * (τ / (C_l2 + 1)) :=
              mul_le_mul (by linarith only []) (min_le_right _ _) hεB_pos.le hpos.le
          _ = τ := mul_div_cancel₀ _ hpos.ne'
      exact hmono.trans (hAd_bd.trans ((mul_le_mul_of_nonneg_left hB_diff_le hCl2_nn).trans hCl2_1))
    · have hmono := setIntegral_mono_set (hBσ_l2_big.sub hB_l2_big).integrable_sq
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hz => hΩ_big hz)
      exact hmono.trans (hB_diff_le.trans (min_le_left _ _))

end IntProj
end GeoFreeBdy
