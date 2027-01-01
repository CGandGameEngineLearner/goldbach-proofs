import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusSobolev
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusFourier
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusElliptic
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorReg
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorRegLinear

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace IntReg

open TorusH

/-! ### Gluing local smooth a.e. representatives on an open set `Ω ⊆ ℂ` -/

lemma glue_smooth_of_local {Ω : Set ℂ} (hΩo : IsOpen Ω) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E}
    (hloc : ∀ z ∈ Ω, ∃ r > 0, Metric.ball z r ⊆ Ω ∧
      ∃ g : ℂ → E, ContDiffOn ℝ smTop g (Metric.ball z r) ∧
        g =ᵐ[volume.restrict (Metric.ball z r)] f) :
    ∃ F : ℂ → E, ContDiffOn ℝ smTop F Ω ∧ F =ᵐ[volume.restrict Ω] f := by
  have hchoice : ∀ z : Ω, ∃ r > 0, Metric.ball z.1 r ⊆ Ω ∧
      ∃ g : ℂ → E, ContDiffOn ℝ smTop g (Metric.ball z.1 r) ∧
        g =ᵐ[volume.restrict (Metric.ball z.1 r)] f := fun z => hloc z.1 z.2
  choose rz hrz_pos hrz_sub gz hgz_cd hgz_ae using hchoice
  have hagree : ∀ (z₁ z₂ : Ω) (w : ℂ), w ∈ Metric.ball z₁.1 (rz z₁) ∩ Metric.ball z₂.1 (rz z₂) →
      gz z₁ w = gz z₂ w := by
    intro z₁ z₂ w hw
    have ho : IsOpen (Metric.ball z₁.1 (rz z₁) ∩ Metric.ball z₂.1 (rz z₂)) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    have hae : gz z₁ =ᵐ[volume.restrict (Metric.ball z₁.1 (rz z₁) ∩ Metric.ball z₂.1 (rz z₂))] gz z₂ := by
      have h1 := ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_left (s := Metric.ball z₁.1 (rz z₁)) (t := Metric.ball z₂.1 (rz z₂))) (hgz_ae z₁)
      have h2 := ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_right (s := Metric.ball z₁.1 (rz z₁)) (t := Metric.ball z₂.1 (rz z₂))) (hgz_ae z₂)
      filter_upwards [h1, h2] with u hu1 hu2
      exact hu1.trans hu2.symm
    exact Measure.eqOn_open_of_ae_eq hae ho
      ((hgz_cd z₁).continuousOn.mono Set.inter_subset_left)
      ((hgz_cd z₂).continuousOn.mono Set.inter_subset_right) hw
  let F : ℂ → E := fun w => if hw : w ∈ Ω then gz ⟨w, hw⟩ w else 0
  have hF_eq_ball : ∀ (z : Ω) (w : ℂ), w ∈ Metric.ball z.1 (rz z) → F w = gz z w := by
    intro z w hw
    have hwΩ : w ∈ Ω := hrz_sub z hw
    dsimp [F]; rw [dite_eq_left hwΩ]
    exact hagree ⟨w, hwΩ⟩ z w ⟨Metric.mem_ball_self (hrz_pos ⟨w, hwΩ⟩), hw⟩
  have hF_cd : ContDiffOn ℝ smTop F Ω := by
    refine hΩo.contDiffOn_iff.mpr fun w hw => ?_
    have h1 := (hgz_cd ⟨w, hw⟩).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hrz_pos ⟨w, hw⟩)))
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hrz_pos ⟨w, hw⟩)))
      (hF_eq_ball ⟨w, hw⟩))
  have hcov : Ω = ⋃ z : Ω, Metric.ball z.1 (rz z) :=
    Set.Subset.antisymm (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hrz_pos ⟨w, hw⟩)⟩)
      (Set.iUnion_subset fun z => hrz_sub z)
  obtain ⟨T, hT_ct, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : Ω => Metric.ball z.1 (rz z)) (fun _ => Metric.isOpen_ball)
  have hF_ae : F =ᵐ[volume.restrict Ω] f := by
    change ∀ᵐ w ∂volume.restrict Ω, F w = f w
    rw [ae_iff, Measure.restrict_apply' hΩo.measurableSet]
    have hsub : {w | ¬ F w = f w} ∩ Ω ⊆ ⋃ z ∈ T, ({w | ¬ gz z w = f w} ∩ Metric.ball z.1 (rz z)) := by
      rintro w ⟨hne, hwΩ⟩
      have hwm : w ∈ ⋃ z ∈ T, Metric.ball z.1 (rz z) := by rw [hT_cov, ← hcov]; exact hwΩ
      obtain ⟨z, hzT, hzw⟩ := Set.mem_iUnion₂.mp hwm
      exact Set.mem_iUnion₂.mpr ⟨z, hzT, fun heq => hne (by rw [hF_eq_ball z w hzw, heq]), hzw⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff hT_ct).mpr fun z _ => ?_)
    have h : ∀ᵐ w ∂volume.restrict (Metric.ball z.1 (rz z)), gz z w = f w := hgz_ae z
    rw [ae_iff, Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at h
    exact h
  exact ⟨F, hF_cd, hF_ae⟩

/-! ### Complex Parseval inner product, slice derivatives, and pullback `MemLp` -/

private lemma hasSum_parseval_inner {f g : ℝ × ℝ → ℂ} (hf : MemLp f 2 μT2) (hg : MemLp g 2 μT2) :
    HasSum (fun k : ℤ × ℤ => fcoeff2 f k * starRingEnd ℂ (fcoeff2 g k))
      ((↑(twoPi ^ 2) : ℂ)⁻¹ * ∫ p, f p * starRingEnd ℂ (g p) ∂μT2) := by
  have h1 := hasSum_sq_fcoeff2 (hf.add hg)
  have h2 := hasSum_sq_fcoeff2 (hf.sub hg)
  have h3 := hasSum_sq_fcoeff2 (hf.add (hg.const_mul Complex.I))
  have h4 := hasSum_sq_fcoeff2 (hf.sub (hg.const_mul Complex.I))
  have hpol_c : ∀ a b : ℂ,
      4 * (a * starRingEnd ℂ b) =
        (((‖a + b‖ ^ 2 - ‖a - b‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((‖a + Complex.I * b‖ ^ 2 - ‖a - Complex.I * b‖ ^ 2 : ℝ) : ℂ)) := by
    intro a b
    have hn : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_sub, hn, map_add, map_sub, map_mul, Complex.conj_I]
    ring_nf; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
  have hcomb : HasSum (fun k : ℤ × ℤ =>
      (4 : ℂ)⁻¹ * ((((‖fcoeff2 (f + g) k‖ ^ 2 - ‖fcoeff2 (f - g) k‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * (((‖fcoeff2 (f + fun p => Complex.I * g p) k‖ ^ 2 -
          ‖fcoeff2 (f - fun p => Complex.I * g p) k‖ ^ 2 : ℝ) : ℂ))))
      ((4 : ℂ)⁻¹ * (((((twoPi ^ 2)⁻¹ * ∫ p, ‖(f + g) p‖ ^ 2 ∂μT2 -
      (twoPi ^ 2)⁻¹ * ∫ p, ‖(f - g) p‖ ^ 2 ∂μT2 : ℝ) : ℂ)) +
      Complex.I * ((((twoPi ^ 2)⁻¹ * ∫ p, ‖(f + fun p => Complex.I * g p) p‖ ^ 2 ∂μT2 -
      (twoPi ^ 2)⁻¹ * ∫ p, ‖(f - fun p => Complex.I * g p) p‖ ^ 2 ∂μT2 : ℝ) : ℂ)))) :=
    (((Complex.ofRealCLM.hasSum (h1.sub h2)).add ((Complex.ofRealCLM.hasSum (h3.sub h4)).mul_left Complex.I)).mul_left (4 : ℂ)⁻¹)
  have hterm : ∀ k : ℤ × ℤ,
      (4 : ℂ)⁻¹ * ((((‖fcoeff2 (f + g) k‖ ^ 2 - ‖fcoeff2 (f - g) k‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * (((‖fcoeff2 (f + fun p => Complex.I * g p) k‖ ^ 2 -
          ‖fcoeff2 (f - fun p => Complex.I * g p) k‖ ^ 2 : ℝ) : ℂ))) =
      fcoeff2 f k * starRingEnd ℂ (fcoeff2 g k) := fun k => by
    have hfi := hf.integrable one_le_two
    have hgi := hg.integrable one_le_two
    have ha : fcoeff2 (f + g) k = fcoeff2 f k + fcoeff2 g k := fcoeff2_add hfi hgi k
    have hs : fcoeff2 (f - g) k = fcoeff2 f k - fcoeff2 g k := fcoeff2_sub hfi hgi k
    have hi : fcoeff2 (f + fun p => Complex.I * g p) k = fcoeff2 f k + Complex.I * fcoeff2 g k := by
      change fcoeff2 (fun p => f p + Complex.I * g p) k = _
      rw [fcoeff2_add hfi (hgi.const_mul Complex.I) k, fcoeff2_smul]
    have hsi : fcoeff2 (f - fun p => Complex.I * g p) k = fcoeff2 f k - Complex.I * fcoeff2 g k := by
      change fcoeff2 (fun p => f p - Complex.I * g p) k = _
      rw [fcoeff2_sub hfi (hgi.const_mul Complex.I) k, fcoeff2_smul]
    rw [ha, hs, hi, hsi, ← hpol_c]; ring
  have hsum_eq : (4 : ℂ)⁻¹ * (((((twoPi ^ 2)⁻¹ * ∫ p, ‖(f + g) p‖ ^ 2 ∂μT2 -
      (twoPi ^ 2)⁻¹ * ∫ p, ‖(f - g) p‖ ^ 2 ∂μT2 : ℝ) : ℂ)) +
      Complex.I * ((((twoPi ^ 2)⁻¹ * ∫ p, ‖(f + fun p => Complex.I * g p) p‖ ^ 2 ∂μT2 -
      (twoPi ^ 2)⁻¹ * ∫ p, ‖(f - fun p => Complex.I * g p) p‖ ^ 2 ∂μT2 : ℝ) : ℂ))) =
      (↑(twoPi ^ 2) : ℂ)⁻¹ * ∫ p, f p * starRingEnd ℂ (g p) ∂μT2 := by
    have hsq_i : ∀ {h : ℝ × ℝ → ℂ}, MemLp h 2 μT2 → Integrable (fun p => ‖h p‖ ^ 2) μT2 := fun hh =>
      (memLp_two_iff_integrable_sq hh.aestronglyMeasurable.norm).mp hh.norm
    have hi1 := hsq_i (hf.add hg)
    have hi2 := hsq_i (hf.sub hg)
    have hi3 := hsq_i (hf.add (hg.const_mul Complex.I))
    have hi4 := hsq_i (hf.sub (hg.const_mul Complex.I))
    have h12 : (∫ p, ‖(f + g) p‖ ^ 2 ∂μT2) - ∫ p, ‖(f - g) p‖ ^ 2 ∂μT2 =
        ∫ p, (‖(f + g) p‖ ^ 2 - ‖(f - g) p‖ ^ 2) ∂μT2 := (integral_sub hi1 hi2).symm
    have h34 : (∫ p, ‖(f + fun p => Complex.I * g p) p‖ ^ 2 ∂μT2) -
        ∫ p, ‖(f - fun p => Complex.I * g p) p‖ ^ 2 ∂μT2 =
        ∫ p, (‖(f + fun p => Complex.I * g p) p‖ ^ 2 - ‖(f - fun p => Complex.I * g p) p‖ ^ 2) ∂μT2 :=
      (integral_sub hi3 hi4).symm
    have hr1 : Integrable (fun p => ((‖(f + g) p‖ ^ 2 - ‖(f - g) p‖ ^ 2 : ℝ) : ℂ)) μT2 :=
      Complex.ofRealCLM.integrable_comp (hi1.sub hi2)
    have hr2 : Integrable (fun p => ((‖(f + fun p => Complex.I * g p) p‖ ^ 2 -
        ‖(f - fun p => Complex.I * g p) p‖ ^ 2 : ℝ) : ℂ)) μT2 :=
      Complex.ofRealCLM.integrable_comp (hi3.sub hi4)
    rw [show (twoPi ^ 2)⁻¹ * ∫ p, ‖(f + g) p‖ ^ 2 ∂μT2 - (twoPi ^ 2)⁻¹ * ∫ p, ‖(f - g) p‖ ^ 2 ∂μT2 =
          (twoPi ^ 2)⁻¹ * ∫ p, (‖(f + g) p‖ ^ 2 - ‖(f - g) p‖ ^ 2) ∂μT2 by rw [← mul_sub, h12],
        show (twoPi ^ 2)⁻¹ * ∫ p, ‖(f + fun p => Complex.I * g p) p‖ ^ 2 ∂μT2 -
          (twoPi ^ 2)⁻¹ * ∫ p, ‖(f - fun p => Complex.I * g p) p‖ ^ 2 ∂μT2 =
          (twoPi ^ 2)⁻¹ * ∫ p, (‖(f + fun p => Complex.I * g p) p‖ ^ 2 -
            ‖(f - fun p => Complex.I * g p) p‖ ^ 2) ∂μT2 by rw [← mul_sub, h34]]
    push_cast
    rw [show ((∫ p, (‖(f + g) p‖ ^ 2 - ‖(f - g) p‖ ^ 2) ∂μT2 : ℝ) : ℂ) =
          ∫ p, ((‖(f + g) p‖ ^ 2 - ‖(f - g) p‖ ^ 2 : ℝ) : ℂ) ∂μT2 from
          (Complex.ofRealCLM.integral_comp_comm (hi1.sub hi2)).symm,
        show ((∫ p, (‖(f + fun p => Complex.I * g p) p‖ ^ 2 -
          ‖(f - fun p => Complex.I * g p) p‖ ^ 2) ∂μT2 : ℝ) : ℂ) =
          ∫ p, ((‖(f + fun p => Complex.I * g p) p‖ ^ 2 -
            ‖(f - fun p => Complex.I * g p) p‖ ^ 2 : ℝ) : ℂ) ∂μT2 from
          (Complex.ofRealCLM.integral_comp_comm (hi3.sub hi4)).symm]
    have h2pi : ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ = (↑(twoPi ^ 2) : ℂ)⁻¹ := by
      congr 1; unfold twoPi; push_cast; ring
    have hfactor : (4 : ℂ)⁻¹ * ((↑(twoPi ^ 2) : ℂ)⁻¹ * ∫ p, ((‖(f + g) p‖ ^ 2 - ‖(f - g) p‖ ^ 2 : ℝ) : ℂ) ∂μT2 +
        Complex.I * ((↑(twoPi ^ 2) : ℂ)⁻¹ * ∫ p, ((‖(f + fun p => Complex.I * g p) p‖ ^ 2 -
          ‖(f - fun p => Complex.I * g p) p‖ ^ 2 : ℝ) : ℂ) ∂μT2)) =
        (↑(twoPi ^ 2) : ℂ)⁻¹ * ((4 : ℂ)⁻¹ * ∫ p, (((‖(f + g) p‖ ^ 2 - ‖(f - g) p‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((‖(f + fun p => Complex.I * g p) p‖ ^ 2 -
            ‖(f - fun p => Complex.I * g p) p‖ ^ 2 : ℝ) : ℂ)) ∂μT2) := by
      rw [integral_add hr1 (hr2.const_mul Complex.I), integral_const_mul]; ring
    simp_rw [h2pi]; rw [hfactor, ← integral_const_mul]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun p => by
      dsimp only [Pi.add_apply, Pi.sub_apply]; rw [← hpol_c]; ring)
  rw [← hsum_eq]; exact hcomb.congr_fun fun k => (hterm k).symm

private lemma map_ofC_sq {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Measure.map (ofC_sq z₀ r₀) (volume.restrict (sqIoc z₀ r₀)) =
      ENNReal.ofReal ((r₀ / Real.pi) ^ 2) • μT2 := by
  have hof : Measurable (ofC_sq z₀ r₀) := by unfold ofC_sq; fun_prop
  have hto : Measurable (toC_sq z₀ r₀) := (continuous_toC_sq z₀ r₀).measurable
  have h1 := congrArg (Measure.map (ofC_sq z₀ r₀)) (map_toC_sq (z₀ := z₀) hr₀)
  rw [Measure.map_map hof hto, show ofC_sq z₀ r₀ ∘ toC_sq z₀ r₀ = id from funext (ofC_toC_sq hr₀),
      Measure.map_id] at h1
  have hsmul_map : Measure.map (ofC_sq z₀ r₀) (ENNReal.ofReal ((Real.pi / r₀) ^ 2) • volume.restrict (sqIoc z₀ r₀)) =
      ENNReal.ofReal ((Real.pi / r₀) ^ 2) • Measure.map (ofC_sq z₀ r₀) (volume.restrict (sqIoc z₀ r₀)) := by
    ext s hs; simp [Measure.map_apply hof hs]
  rw [hsmul_map] at h1
  have hmul : ENNReal.ofReal ((r₀ / Real.pi) ^ 2) * ENNReal.ofReal ((Real.pi / r₀) ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [show (r₀ / Real.pi) ^ 2 * (Real.pi / r₀) ^ 2 = 1 by field_simp [hr₀.ne', Real.pi_pos.ne']]
    simp
  calc Measure.map (ofC_sq z₀ r₀) (volume.restrict (sqIoc z₀ r₀))
      = ENNReal.ofReal ((r₀ / Real.pi) ^ 2) • (ENNReal.ofReal ((Real.pi / r₀) ^ 2) •
          Measure.map (ofC_sq z₀ r₀) (volume.restrict (sqIoc z₀ r₀))) := by
        rw [smul_smul, hmul, one_smul]
    _ = ENNReal.ofReal ((r₀ / Real.pi) ^ 2) • μT2 := by rw [← h1]

private lemma aestronglyMeasurable_ofC_sq {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {g : ℝ × ℝ → ℂ} (hg : AEStronglyMeasurable g μT2) :
    AEStronglyMeasurable (fun z => g (ofC_sq z₀ r₀ z)) (volume.restrict (sqIoc z₀ r₀)) := by
  have hof : Measurable (ofC_sq z₀ r₀) := by unfold ofC_sq; fun_prop
  have hq : QuasiMeasurePreserving (ofC_sq z₀ r₀) (volume.restrict (sqIoc z₀ r₀)) μT2 :=
    ⟨hof.aemeasurable, by rw [map_ofC_sq (z₀ := z₀) hr₀]; exact Measure.smul_absolutelyContinuous⟩
  exact hg.comp_quasiMeasurePreserving hq

private lemma memLp_ofC_sq {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) {g : ℝ × ℝ → ℂ}
    (hg : MemLp g 2 μT2) : MemLp (fun z => g (ofC_sq z₀ r₀ z)) 2 (volume.restrict (sqIoc z₀ r₀)) := by
  have hof : Measurable (ofC_sq z₀ r₀) := by unfold ofC_sq; fun_prop
  have hm := aestronglyMeasurable_ofC_sq (z₀ := z₀) hr₀ hg.aestronglyMeasurable
  refine (memLp_norm_iff hm).mp ((memLp_two_iff_integrable_sq hm.norm).mpr ?_)
  have hi : Integrable (fun p => ‖g p‖ ^ 2) μT2 :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable.norm).mp hg.norm
  have hsm : Integrable (fun p => ‖g p‖ ^ 2) (Measure.map (ofC_sq z₀ r₀) (volume.restrict (sqIoc z₀ r₀))) := by
    rw [map_ofC_sq (z₀ := z₀) hr₀]; exact hi.smul_measure ENNReal.ofReal_ne_top
  exact hsm.comp_measurable hof

private lemma memLp_indicator_real {s : Set ℂ} (hs : MeasurableSet s)
    {f : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict s)) : MemLp (s.indicator f) 2 volume := by
  change eLpNorm (s.indicator f) 2 volume < ⊤
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  exact hf.eLpNorm_lt_top

private lemma fcoeff2_slice_x {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f) (hper : IsPer2 f) (k : ℤ × ℤ) :
    fcoeff2 (fun p => deriv (fun t : ℝ => f (p.1 + t, p.2)) 0) k = Complex.I * (k.1 : ℂ) * fcoeff2 f k := by
  have heq : (fun p : ℝ × ℝ => deriv (fun t : ℝ => f (p.1 + t, p.2)) 0) =
      fun p => deriv (fun x => f (x, p.2)) p.1 := funext fun p => by
    have h := deriv_comp_add_const (fun x => f (x, p.2)) p.1 (0 : ℝ)
    simpa [add_comm] using h
  rw [heq]; simpa using fcoeff2_dx hf (fun y => by simpa using (hper 0 y).1) k

private lemma fcoeff2_slice_y {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f) (hper : IsPer2 f) (k : ℤ × ℤ) :
    fcoeff2 (fun p => deriv (fun t : ℝ => f (p.1, p.2 + t)) 0) k = Complex.I * (k.2 : ℂ) * fcoeff2 f k := by
  have heq : (fun p : ℝ × ℝ => deriv (fun t : ℝ => f (p.1, p.2 + t)) 0) =
      fun p => deriv (fun y => f (p.1, y)) p.2 := funext fun p => by
    have h := deriv_comp_add_const (fun y => f (p.1, y)) p.2 (0 : ℝ)
    simpa [add_comm] using h
  rw [heq]; simpa using fcoeff2_dy hf (fun x => by simpa using (hper x 0).2) k

private lemma hasDerivAt_torus_x {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f) (p : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => f (p.1 + t, p.2)) (fderiv ℝ f p (1, 0)) 0 := by
  have hf' : HasFDerivAt f (fderiv ℝ f p) (p.1 + id 0, p.2) := by
    simpa using (hf.differentiable smTop_ne_zero p).hasFDerivAt
  have hd := hf'.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).const_add p.1).prodMk (hasDerivAt_const (0 : ℝ) p.2))
  simpa [Function.comp_def] using hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

private lemma hasDerivAt_torus_y {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f) (p : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => f (p.1, p.2 + t)) (fderiv ℝ f p (0, 1)) 0 := by
  have hf' : HasFDerivAt f (fderiv ℝ f p) (p.1, p.2 + id 0) := by
    simpa using (hf.differentiable smTop_ne_zero p).hasFDerivAt
  have hd := hf'.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add p.2))
  simpa [Function.comp_def] using hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

private lemma torus_ibp_x_of_coeff {g gx : ℝ × ℝ → ℂ} (hg : MemLp g 2 μT2) (hgx : MemLp gx 2 μT2)
    (hcoeff : ∀ k : ℤ × ℤ, fcoeff2 gx k = Complex.I * (k.1 : ℂ) * fcoeff2 g k)
    {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ smTop ψ) (hper : IsPer2 ψ) :
    ∫ p, g p * deriv (fun t : ℝ => ψ (p.1 + t, p.2)) 0 ∂μT2 = -∫ p, gx p * ψ p ∂μT2 := by
  have hψc_cd : ContDiff ℝ smTop (fun p => starRingEnd ℂ (ψ p)) := Complex.conjCLE.contDiff.comp hψ
  have hψc_per : IsPer2 (fun p => starRingEnd ℂ (ψ p)) := fun x y =>
    ⟨by dsimp only; rw [(hper x y).1], by dsimp only; rw [(hper x y).2]⟩
  have hψxc_c : Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => starRingEnd ℂ (ψ (p.1 + t, p.2))) 0) :=
    ((hψc_cd.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun p =>
      (hasDerivAt_torus_x hψc_cd p).deriv.symm
  have hderiv_c : ∀ p : ℝ × ℝ, starRingEnd ℂ (deriv (fun t : ℝ => starRingEnd ℂ (ψ (p.1 + t, p.2))) 0) =
      deriv (fun t : ℝ => ψ (p.1 + t, p.2)) 0 := fun p => by
    have hd := hasDerivAt_torus_x hψ p
    have hdc := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    rw [hd.deriv]; change starRingEnd ℂ (deriv (Complex.conjCLE ∘ fun t : ℝ => ψ (p.1 + t, p.2)) 0) = _
    rw [hdc.deriv]; simp
  have h1 := hasSum_parseval_inner hg (memLp_μT2_of_cont hψxc_c)
  have h2 := hasSum_parseval_inner hgx (memLp_μT2_of_cont hψc_cd.continuous)
  have h3 : (∑' k, fcoeff2 g k * starRingEnd ℂ (fcoeff2 (fun p => deriv (fun t : ℝ => starRingEnd ℂ (ψ (p.1 + t, p.2))) 0) k)) =
      -(∑' k, fcoeff2 gx k * starRingEnd ℂ (fcoeff2 (fun p => starRingEnd ℂ (ψ p)) k)) := by
    rw [← tsum_neg]; exact tsum_congr fun k => by
      rw [fcoeff2_slice_x hψc_cd hψc_per k, hcoeff k]
      simp only [map_mul, Complex.conj_I, map_intCast]; ring
  have h4 := congrArg ((↑(twoPi ^ 2) : ℂ) * ·) (h1.tsum_eq.symm.trans (h3.trans (congrArg Neg.neg h2.tsum_eq)))
  have hne : (↑(twoPi ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos twoPi_pos 2).ne'
  rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h4
  simpa only [hderiv_c, Complex.conj_conj] using h4

private lemma torus_ibp_y_of_coeff {g gy : ℝ × ℝ → ℂ} (hg : MemLp g 2 μT2) (hgy : MemLp gy 2 μT2)
    (hcoeff : ∀ k : ℤ × ℤ, fcoeff2 gy k = Complex.I * (k.2 : ℂ) * fcoeff2 g k)
    {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ smTop ψ) (hper : IsPer2 ψ) :
    ∫ p, g p * deriv (fun t : ℝ => ψ (p.1, p.2 + t)) 0 ∂μT2 = -∫ p, gy p * ψ p ∂μT2 := by
  have hψc_cd : ContDiff ℝ smTop (fun p => starRingEnd ℂ (ψ p)) := Complex.conjCLE.contDiff.comp hψ
  have hψc_per : IsPer2 (fun p => starRingEnd ℂ (ψ p)) := fun x y =>
    ⟨by dsimp only; rw [(hper x y).1], by dsimp only; rw [(hper x y).2]⟩
  have hψyc_c : Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => starRingEnd ℂ (ψ (p.1, p.2 + t))) 0) :=
    ((hψc_cd.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun p =>
      (hasDerivAt_torus_y hψc_cd p).deriv.symm
  have hderiv_c : ∀ p : ℝ × ℝ, starRingEnd ℂ (deriv (fun t : ℝ => starRingEnd ℂ (ψ (p.1, p.2 + t))) 0) =
      deriv (fun t : ℝ => ψ (p.1, p.2 + t)) 0 := fun p => by
    have hd := hasDerivAt_torus_y hψ p
    have hdc := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    rw [hd.deriv]; change starRingEnd ℂ (deriv (Complex.conjCLE ∘ fun t : ℝ => ψ (p.1, p.2 + t)) 0) = _
    rw [hdc.deriv]; simp
  have h1 := hasSum_parseval_inner hg (memLp_μT2_of_cont hψyc_c)
  have h2 := hasSum_parseval_inner hgy (memLp_μT2_of_cont hψc_cd.continuous)
  have h3 : (∑' k, fcoeff2 g k * starRingEnd ℂ (fcoeff2 (fun p => deriv (fun t : ℝ => starRingEnd ℂ (ψ (p.1, p.2 + t))) 0) k)) =
      -(∑' k, fcoeff2 gy k * starRingEnd ℂ (fcoeff2 (fun p => starRingEnd ℂ (ψ p)) k)) := by
    rw [← tsum_neg]; exact tsum_congr fun k => by
      rw [fcoeff2_slice_y hψc_cd hψc_per k, hcoeff k]
      simp only [map_mul, Complex.conj_I, map_intCast]; ring
  have h4 := congrArg ((↑(twoPi ^ 2) : ℂ) * ·) (h1.tsum_eq.symm.trans (h3.trans (congrArg Neg.neg h2.tsum_eq)))
  have hne : (↑(twoPi ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos twoPi_pos 2).ne'
  rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h4
  simpa only [hderiv_c, Complex.conj_conj] using h4

/-! ### Real-valuedness and periodic wrapping of compactly supported test functions -/

private lemma ae_im_eq_zero_of_hermitian {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 μT2)
    (hh : ∀ k : ℤ × ℤ, fcoeff2 f (-k) = starRingEnd ℂ (fcoeff2 f k)) :
    ∀ᵐ p ∂μT2, (f p).im = 0 := by
  have hfc_conj : ∀ k : ℤ × ℤ, fcoeff2 (fun p => starRingEnd ℂ (f p)) k = fcoeff2 f k := fun k => by
    have hce1 : ∀ (n : ℤ) (t : ℝ), starRingEnd ℂ (e1 n t) = e1 (-n) t := fun n t => by
      unfold e1; rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg]; push_cast; ring
    have hconj : ∀ p, e2 (-k) p * starRingEnd ℂ (f p) = starRingEnd ℂ (e2 k p * f p) := fun p => by
      have he : e2 (-k) p = starRingEnd ℂ (e2 k p) := by
        unfold e2; rw [map_mul, hce1, hce1]; simp only [Prod.fst_neg, Prod.snd_neg]
      rw [map_mul, he]
    have h1 : fcoeff2 (fun p => starRingEnd ℂ (f p)) k = starRingEnd ℂ (fcoeff2 f (-k)) := by
      unfold fcoeff2; simp only [neg_neg]
      rw [integral_congr_ae (Filter.Eventually.of_forall hconj), integral_conj,
        map_mul, map_inv₀, Complex.conj_ofReal]
    rw [h1, hh k, Complex.conj_conj]
  have hf_c : MemLp (fun p => starRingEnd ℂ (f p)) 2 μT2 :=
    hf.norm.mono' (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => by simp)
  have h0 := fcoeff2_eq_zero_imp_integral_sq_zero (hf.sub hf_c) fun k => by
    change fcoeff2 (fun p => f p - starRingEnd ℂ (f p)) k = 0
    rw [fcoeff2_sub (hf.integrable one_le_two) (hf_c.integrable one_le_two) k, hfc_conj k, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq (hf.sub hf_c).aestronglyMeasurable.norm).mp (hf.sub hf_c).norm)).mp h0
  exact hae.mono fun p hp => by
    have heq : f p = starRingEnd ℂ (f p) := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))
    have := congrArg Complex.im heq
    simp only [Complex.conj_im] at this; linarith

private lemma perWrap_real_deriv_eq {Ω : Set ℂ} {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hΩ_sub : Ω ⊆ Metric.ball z₀ r₀)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ smTop φ) (hcs : HasCompactSupport φ) (hts : tsupport φ ⊆ Ω) :
    let sc := r₀ / Real.pi
    let ψ := perWrap z₀ r₀ (fun z => (φ z : ℂ))
    ContDiff ℝ smTop ψ ∧ IsPer2 ψ ∧
    (∀ p, starRingEnd ℂ (ψ p) = ψ p) ∧
    (∀ p, p.1 ∈ Set.Ioc 0 twoPi → p.2 ∈ Set.Ioc 0 twoPi →
      ψ p = (φ (toC_sq z₀ r₀ p) : ℂ) ∧
      deriv (fun t : ℝ => ψ (p.1 + t, p.2)) 0 = sc * (dx φ (toC_sq z₀ r₀ p) : ℂ) ∧
      deriv (fun t : ℝ => ψ (p.1, p.2 + t)) 0 = sc * (dy φ (toC_sq z₀ r₀ p) : ℂ)) := by
  intro sc ψ
  have hsc_pos : 0 < sc := div_pos hr₀ Real.pi_pos
  obtain ⟨δ, hδ, hvan⟩ : ∃ δ > 0, ∀ z : ℂ, r₀ - δ ≤ ‖z - z₀‖ → φ z = 0 := by
    by_cases hne : (tsupport φ).Nonempty
    · obtain ⟨w, hw, hmax⟩ := hcs.isCompact.exists_isMaxOn hne
        (show Continuous (fun z : ℂ => ‖z - z₀‖) by fun_prop).continuousOn
      have hlt : ‖w - z₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hΩ_sub (hts hw)
      exact ⟨(r₀ - ‖w - z₀‖) / 2, by linarith, fun z hz =>
        image_eq_zero_of_notMem_tsupport fun hm => by
          have : ‖z - z₀‖ ≤ ‖w - z₀‖ := hmax hm
          linarith⟩
    · exact ⟨r₀ / 2, by positivity, fun z _ => image_eq_zero_of_notMem_tsupport fun hm => hne ⟨z, hm⟩⟩
  have hvan_c : ∀ z, r₀ - δ ≤ ‖z - z₀‖ → (φ z : ℂ) = 0 := fun z hz => by simp [hvan z hz]
  have hvan_r₀ : ∀ z, r₀ ≤ ‖z - z₀‖ → (φ z : ℂ) = 0 := fun z hz => hvan_c z (by linarith)
  refine ⟨contDiff_perWrap hr₀ hδ (Complex.ofRealCLM.contDiff.comp hφ) hvan_c, perWrap_isPer2 z₀ r₀ _,
    fun p => by dsimp [ψ, perWrap]; exact Complex.conj_ofReal _, fun p hp1 hp2 => ?_⟩
  refine ⟨perWrap_eq_on_Icc z₀ r₀ (Set.Ioc_subset_Icc_self hp1) (Set.Ioc_subset_Icc_self hp2) hvan_r₀, ?_⟩
  by_cases hlt : ‖toC_sq z₀ r₀ p - z₀‖ < r₀ - δ / 2
  · have hopen_p : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < twoPi ∧ 0 < q.2 ∧ q.2 < twoPi} := by
      have h1 : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
      have h2 : IsOpen {q : ℝ × ℝ | q.1 < twoPi} := isOpen_lt continuous_fst continuous_const
      have h3 : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
      have h4 : IsOpen {q : ℝ × ℝ | q.2 < twoPi} := isOpen_lt continuous_snd continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    have hp_in : 0 < p.1 ∧ p.1 < twoPi ∧ 0 < p.2 ∧ p.2 < twoPi := by
      have hx : |(toC_sq z₀ r₀ p - z₀).re| < r₀ - δ / 2 := (Complex.abs_re_le_norm _).trans_lt hlt
      have hy : |(toC_sq z₀ r₀ p - z₀).im| < r₀ - δ / 2 := (Complex.abs_im_le_norm _).trans_lt hlt
      have hxr : (toC_sq z₀ r₀ p - z₀).re = sc * (p.1 - Real.pi) := by simp [toC_sq, sc]
      have hyr : (toC_sq z₀ r₀ p - z₀).im = sc * (p.2 - Real.pi) := by simp [toC_sq, sc]
      have hπ : sc * Real.pi = r₀ := by dsimp [sc]; field_simp [Real.pi_pos.ne']
      unfold twoPi
      exact ⟨by nlinarith [(abs_lt.mp hx).1], by nlinarith [(abs_lt.mp hx).2],
             by nlinarith [(abs_lt.mp hy).1], by nlinarith [(abs_lt.mp hy).2]⟩
    have hevx : (fun t : ℝ => ψ (p.1 + t, p.2)) =ᶠ[nhds 0]
        fun t : ℝ => (φ (toC_sq z₀ r₀ p + (sc * t : ℝ)) : ℂ) := by
      have hc : ContinuousAt (fun t : ℝ => (p.1 + t, p.2)) 0 := by fun_prop
      have h0 : ∀ᶠ q : ℝ × ℝ in nhds (p.1 + 0, p.2), 0 < q.1 ∧ q.1 < twoPi ∧ 0 < q.2 ∧ q.2 < twoPi := by
        rw [add_zero]; exact hopen_p.mem_nhds hp_in
      refine (hc.tendsto.eventually h0).mono fun t ht => ?_
      change perWrap z₀ r₀ (fun z => (φ z : ℂ)) (p.1 + t, p.2) = _
      rw [perWrap_eq_on_Icc z₀ r₀ ⟨ht.1.le, ht.2.1.le⟩ ⟨ht.2.2.1.le, ht.2.2.2.le⟩ hvan_r₀]
      congr 2; unfold toC_sq; apply Complex.ext
      · simp [sc]; ring
      · simp [sc]
    have hevy : (fun t : ℝ => ψ (p.1, p.2 + t)) =ᶠ[nhds 0]
        fun t : ℝ => (φ (toC_sq z₀ r₀ p + Complex.I * (sc * t : ℝ)) : ℂ) := by
      have hc : ContinuousAt (fun t : ℝ => (p.1, p.2 + t)) 0 := by fun_prop
      have h0 : ∀ᶠ q : ℝ × ℝ in nhds (p.1, p.2 + 0), 0 < q.1 ∧ q.1 < twoPi ∧ 0 < q.2 ∧ q.2 < twoPi := by
        rw [add_zero]; exact hopen_p.mem_nhds hp_in
      refine (hc.tendsto.eventually h0).mono fun t ht => ?_
      change perWrap z₀ r₀ (fun z => (φ z : ℂ)) (p.1, p.2 + t) = _
      rw [perWrap_eq_on_Icc z₀ r₀ ⟨ht.1.le, ht.2.1.le⟩ ⟨ht.2.2.1.le, ht.2.2.2.le⟩ hvan_r₀]
      congr 2; unfold toC_sq; apply Complex.ext
      · simp [sc]
      · simp [sc]; ring
    constructor
    · rw [hevx.deriv_eq]
      have hdφ : HasDerivAt (fun s : ℝ => φ (toC_sq z₀ r₀ p + (s : ℂ))) (dx φ (toC_sq z₀ r₀ p)) (sc * 0) := by
        rw [mul_zero, dx_eq_fderiv (hφ.differentiable smTop_ne_zero (toC_sq z₀ r₀ p))]
        exact hasDerivAt_x_comp (hφ.differentiable smTop_ne_zero (toC_sq z₀ r₀ p))
      have hlin : HasDerivAt (fun t : ℝ => sc * t) sc 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul sc
      have hcomp := hdφ.comp (0 : ℝ) hlin
      have hdc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
      change deriv (Complex.ofRealCLM ∘ (fun s : ℝ => φ (toC_sq z₀ r₀ p + (s : ℂ))) ∘ HMul.hMul sc) 0 = _
      rw [hdc.deriv]; simp [Complex.ofRealCLM_apply]; ring
    · rw [hevy.deriv_eq]
      have hdφ : HasDerivAt (fun s : ℝ => φ (toC_sq z₀ r₀ p + Complex.I * (s : ℂ))) (dy φ (toC_sq z₀ r₀ p)) (sc * 0) := by
        rw [mul_zero, dy_eq_fderiv (hφ.differentiable smTop_ne_zero (toC_sq z₀ r₀ p))]
        exact hasDerivAt_y_comp (hφ.differentiable smTop_ne_zero (toC_sq z₀ r₀ p))
      have hlin : HasDerivAt (fun t : ℝ => sc * t) sc 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul sc
      have hcomp := hdφ.comp (0 : ℝ) hlin
      have hdc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
      change deriv (Complex.ofRealCLM ∘ (fun s : ℝ => φ (toC_sq z₀ r₀ p + Complex.I * (s : ℂ))) ∘ HMul.hMul sc) 0 = _
      rw [hdc.deriv]; simp [Complex.ofRealCLM_apply]; ring
  · have hgt : r₀ - δ / 2 ≤ ‖toC_sq z₀ r₀ p - z₀‖ := not_lt.mp hlt
    have hev_φ : φ =ᶠ[nhds (toC_sq z₀ r₀ p)] 0 :=
      Filter.eventually_of_mem (isOpen_lt continuous_const (show Continuous (fun z : ℂ => ‖z - z₀‖) by fun_prop) |>.mem_nhds
        (show r₀ - δ < ‖toC_sq z₀ r₀ p - z₀‖ by linarith)) fun w hw => hvan w hw.le
    let ε : ℝ := min (δ / (4 * sc)) (Real.pi / 4)
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    have hmod_close : ∀ a b : ℝ, |b - a| < ε →
        |mod2Pi b - mod2Pi a| < ε ∨ twoPi - ε < |mod2Pi b - mod2Pi a| := fun a b hab => by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, mod2Pi b - mod2Pi a = (b - a) + twoPi * (k : ℝ) :=
        ⟨⌊a / twoPi⌋ - ⌊b / twoPi⌋, by unfold mod2Pi; push_cast; ring⟩
      by_cases hk0 : k = 0
      · subst hk0; left; simpa [hk] using hab
      · right
        have habs_k : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have : twoPi ≤ |twoPi * (k : ℝ)| := by rw [abs_mul, abs_of_pos twoPi_pos]; nlinarith [twoPi_pos]
        have htri := abs_sub_abs_le_abs_sub (twoPi * (k : ℝ)) (-(b - a))
        simp only [sub_neg_eq_add, abs_neg] at htri; rw [hk, add_comm]; linarith
    have hclose_1 : ∀ a b : ℝ, a ∈ Set.Ioc 0 twoPi → |b - a| < ε →
        |mod2Pi b - a| < ε ∨ (mod2Pi b < ε ∨ twoPi - ε < mod2Pi b) := fun a b ha hab => by
      by_cases hae : a = twoPi
      · subst hae
        have hma : mod2Pi twoPi = 0 := by unfold mod2Pi; rw [div_self twoPi_pos.ne', Int.floor_one]; simp
        rcases hmod_close twoPi b hab with h1 | h2
        · right; left; rw [hma, sub_zero, abs_of_nonneg (mod2Pi_mem b).1] at h1; exact h1
        · right; right; rw [hma, sub_zero, abs_of_nonneg (mod2Pi_mem b).1] at h2; exact h2
      · have hma := mod2Pi_eq_self ha.1.le (lt_of_le_of_ne ha.2 hae)
        rcases hmod_close a b hab with h1 | h2
        · left; rwa [hma] at h1
        · right; rw [hma] at h2
          rcases lt_or_ge (mod2Pi b) a with hlt' | hge'
          · left; rw [abs_of_neg (by linarith)] at h2; linarith [ha.2]
          · right; rw [abs_of_nonneg (by linarith)] at h2; linarith [ha.1]
    have hπ : sc * Real.pi = r₀ := by dsimp [sc]; field_simp [Real.pi_pos.ne']
    have hε_δ : sc * ε ≤ δ / 4 := by
      linarith [(le_div_iff₀ (show 0 < 4 * sc by positivity)).mp (min_le_left (δ / (4 * sc)) (Real.pi / 4))]
    have hbd_val : ∀ u : ℝ, (u < ε ∨ twoPi - ε < u) → r₀ - δ / 4 ≤ sc * |u - Real.pi| := fun u hbd => by
      rcases hbd with hl | hr
      · rw [abs_of_neg (by linarith [Real.pi_pos])]; nlinarith
      · unfold twoPi at hr; rw [abs_of_pos (by linarith [Real.pi_pos])]; nlinarith
    have hψ0 : ∀ᶠ q : ℝ × ℝ in nhds p, ψ q = 0 := Filter.eventually_of_mem (Metric.ball_mem_nhds p hε_pos) fun q hq => by
      have hdx : |q.1 - p.1| < ε := (le_max_left _ _).trans_lt (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq)
      have hdy : |q.2 - p.2| < ε := (le_max_right _ _).trans_lt (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq)
      change (φ (toC_sq z₀ r₀ (mod2Pi q.1, mod2Pi q.2)) : ℂ) = 0
      refine hvan_c _ ?_
      rcases hclose_1 p.1 q.1 hp1 hdx with hc1 | hb1
      · rcases hclose_1 p.2 q.2 hp2 hdy with hc2 | hb2
        · have hre : (toC_sq z₀ r₀ (mod2Pi q.1, mod2Pi q.2) - toC_sq z₀ r₀ p).re = sc * (mod2Pi q.1 - p.1) := by simp [toC_sq, sc]; ring
          have him : (toC_sq z₀ r₀ (mod2Pi q.1, mod2Pi q.2) - toC_sq z₀ r₀ p).im = sc * (mod2Pi q.2 - p.2) := by simp [toC_sq, sc]; ring
          have hdist : ‖toC_sq z₀ r₀ (mod2Pi q.1, mod2Pi q.2) - toC_sq z₀ r₀ p‖ ≤ sc * (|mod2Pi q.1 - p.1| + |mod2Pi q.2 - p.2|) :=
            (Complex.norm_le_abs_re_add_abs_im _).trans_eq (by rw [hre, him, abs_mul, abs_mul, abs_of_pos hsc_pos]; ring)
          have htri := norm_sub_norm_le (toC_sq z₀ r₀ p - z₀) (toC_sq z₀ r₀ p - toC_sq z₀ r₀ (mod2Pi q.1, mod2Pi q.2))
          have hsub : (toC_sq z₀ r₀ p - z₀) - (toC_sq z₀ r₀ p - toC_sq z₀ r₀ (mod2Pi q.1, mod2Pi q.2)) =
              toC_sq z₀ r₀ (mod2Pi q.1, mod2Pi q.2) - z₀ := by ring
          rw [hsub, norm_sub_rev (toC_sq z₀ r₀ p) (toC_sq z₀ r₀ (mod2Pi q.1, mod2Pi q.2))] at htri; nlinarith
        · have hy : r₀ - δ / 4 ≤ |(toC_sq z₀ r₀ (mod2Pi q.1, mod2Pi q.2) - z₀).im| := by
            rw [show (toC_sq z₀ r₀ (mod2Pi q.1, mod2Pi q.2) - z₀).im = sc * (mod2Pi q.2 - Real.pi) by simp [toC_sq, sc],
                abs_mul, abs_of_pos hsc_pos]; exact hbd_val _ hb2
          linarith [Complex.abs_im_le_norm (toC_sq z₀ r₀ (mod2Pi q.1, mod2Pi q.2) - z₀)]
      · have hx : r₀ - δ / 4 ≤ |(toC_sq z₀ r₀ (mod2Pi q.1, mod2Pi q.2) - z₀).re| := by
          rw [show (toC_sq z₀ r₀ (mod2Pi q.1, mod2Pi q.2) - z₀).re = sc * (mod2Pi q.1 - Real.pi) by simp [toC_sq, sc],
              abs_mul, abs_of_pos hsc_pos]; exact hbd_val _ hb1
        linarith [Complex.abs_re_le_norm (toC_sq z₀ r₀ (mod2Pi q.1, mod2Pi q.2) - z₀)]
    constructor
    · have hcx : ContinuousAt (fun t : ℝ => (p.1 + t, p.2)) 0 := by fun_prop
      have h0 : ∀ᶠ q : ℝ × ℝ in nhds (p.1 + 0, p.2), ψ q = 0 := by simpa using hψ0
      have heq0 : (fun t : ℝ => ψ (p.1 + t, p.2)) =ᶠ[nhds 0] fun _ => (0 : ℂ) := hcx.tendsto.eventually h0
      rw [heq0.deriv_eq, deriv_const]
      simp [dx_zero_of_ev_zero hev_φ]
    · have hcy : ContinuousAt (fun t : ℝ => (p.1, p.2 + t)) 0 := by fun_prop
      have h0 : ∀ᶠ q : ℝ × ℝ in nhds (p.1, p.2 + 0), ψ q = 0 := by simpa using hψ0
      have heq0 : (fun t : ℝ => ψ (p.1, p.2 + t)) =ᶠ[nhds 0] fun _ => (0 : ℂ) := hcy.tendsto.eventually h0
      rw [heq0.deriv_eq, deriv_const]
      simp [dy_zero_of_ev_zero hev_φ]

private lemma torus_curl_div_test {Ω : Set ℂ} (hΩo : IsOpen Ω) {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hΩ_sub : Ω ⊆ Metric.ball z₀ r₀)
    {g₁ g₂ f : ℝ × ℝ → ℂ} (hg₁ : MemLp g₁ 2 μT2) (hg₂ : MemLp g₂ 2 μT2) (hf : MemLp f 2 μT2)
    (hrel : ∀ k : ℤ × ℤ, Complex.I * (k.1 : ℂ) * fcoeff2 g₁ k + Complex.I * (k.2 : ℂ) * fcoeff2 g₂ k = fcoeff2 f k)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ smTop φ) (hcs : HasCompactSupport φ) (hts : tsupport φ ⊆ Ω) :
    let sc := r₀ / Real.pi
    ∫ z in Ω, (sc * g₁ (ofC_sq z₀ r₀ z) * (dx φ z : ℂ) + sc * g₂ (ofC_sq z₀ r₀ z) * (dy φ z : ℂ) +
      f (ofC_sq z₀ r₀ z) * (φ z : ℂ)) = 0 := by
  intro sc
  obtain ⟨hψ_cd, hψ_per, hψ_real, hψ_der⟩ := perWrap_real_deriv_eq hr₀ hΩ_sub hφ hcs hts
  set ψ := perWrap z₀ r₀ (fun z => (φ z : ℂ)) with hψ_def
  have hψx_c : Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => ψ (p.1 + t, p.2)) 0) :=
    ((hψ_cd.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun p =>
      (hasDerivAt_torus_x hψ_cd p).deriv.symm
  have hψy_c : Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => ψ (p.1, p.2 + t)) 0) :=
    ((hψ_cd.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr fun p =>
      (hasDerivAt_torus_y hψ_cd p).deriv.symm
  have hψx_real : ∀ p : ℝ × ℝ, starRingEnd ℂ (deriv (fun t : ℝ => ψ (p.1 + t, p.2)) 0) = deriv (fun t : ℝ => ψ (p.1 + t, p.2)) 0 := fun p => by
    have hd := hasDerivAt_torus_x hψ_cd p
    have hdc := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    rw [show (Complex.conjCLE ∘ fun t : ℝ => ψ (p.1 + t, p.2)) = fun t : ℝ => ψ (p.1 + t, p.2) from funext fun _ => hψ_real _] at hdc
    rw [hd.deriv]; simpa [Complex.conjCLE_apply] using hdc.unique hd
  have hψy_real : ∀ p : ℝ × ℝ, starRingEnd ℂ (deriv (fun t : ℝ => ψ (p.1, p.2 + t)) 0) = deriv (fun t : ℝ => ψ (p.1, p.2 + t)) 0 := fun p => by
    have hd := hasDerivAt_torus_y hψ_cd p
    have hdc := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    rw [show (Complex.conjCLE ∘ fun t : ℝ => ψ (p.1, p.2 + t)) = fun t : ℝ => ψ (p.1, p.2 + t) from funext fun _ => hψ_real _] at hdc
    rw [hd.deriv]; simpa [Complex.conjCLE_apply] using hdc.unique hd
  have hp1 := hasSum_parseval_inner hg₁ (memLp_μT2_of_cont hψx_c)
  have hp2 := hasSum_parseval_inner hg₂ (memLp_μT2_of_cont hψy_c)
  have hp3 := hasSum_parseval_inner hf (memLp_μT2_of_cont hψ_cd.continuous)
  have hts_sum : (∑' k, fcoeff2 g₁ k * starRingEnd ℂ (fcoeff2 (fun p => deriv (fun t : ℝ => ψ (p.1 + t, p.2)) 0) k)) +
      (∑' k, fcoeff2 g₂ k * starRingEnd ℂ (fcoeff2 (fun p => deriv (fun t : ℝ => ψ (p.1, p.2 + t)) 0) k)) +
      (∑' k, fcoeff2 f k * starRingEnd ℂ (fcoeff2 ψ k)) = 0 := by
    rw [← hp1.summable.tsum_add hp2.summable, ← (hp1.summable.add hp2.summable).tsum_add hp3.summable]
    exact (tsum_congr fun k => by
      rw [fcoeff2_slice_x hψ_cd hψ_per k, fcoeff2_slice_y hψ_cd hψ_per k]
      simp only [map_mul, Complex.conj_I, map_intCast]
      linear_combination -(hrel k) * starRingEnd ℂ (fcoeff2 ψ k)).trans tsum_zero
  have hsum_T : (∫ p, g₁ p * deriv (fun t : ℝ => ψ (p.1 + t, p.2)) 0 ∂μT2) +
      (∫ p, g₂ p * deriv (fun t : ℝ => ψ (p.1, p.2 + t)) 0 ∂μT2) +
      (∫ p, f p * ψ p ∂μT2) = 0 := by
    have hne : (↑(twoPi ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos twoPi_pos 2).ne'
    have hs1 : ∑' k, fcoeff2 g₁ k * starRingEnd ℂ (fcoeff2 (fun p => deriv (fun t : ℝ => ψ (p.1 + t, p.2)) 0) k) =
        (↑(twoPi ^ 2) : ℂ)⁻¹ * ∫ p, g₁ p * deriv (fun t : ℝ => ψ (p.1 + t, p.2)) 0 ∂μT2 := by
      simpa only [hψx_real] using hp1.tsum_eq
    have hs2 : ∑' k, fcoeff2 g₂ k * starRingEnd ℂ (fcoeff2 (fun p => deriv (fun t : ℝ => ψ (p.1, p.2 + t)) 0) k) =
        (↑(twoPi ^ 2) : ℂ)⁻¹ * ∫ p, g₂ p * deriv (fun t : ℝ => ψ (p.1, p.2 + t)) 0 ∂μT2 := by
      simpa only [hψy_real] using hp2.tsum_eq
    have hs3 : ∑' k, fcoeff2 f k * starRingEnd ℂ (fcoeff2 ψ k) =
        (↑(twoPi ^ 2) : ℂ)⁻¹ * ∫ p, f p * ψ p ∂μT2 := by
      simpa only [hψ_real] using hp3.tsum_eq
    rw [hs1, hs2, hs3, ← mul_add, ← mul_add] at hts_sum
    exact (mul_eq_zero.mp hts_sum).resolve_left (inv_ne_zero hne)
  have hpull : ∀ (F : ℝ × ℝ → ℂ) (c : ℂ → ℂ),
      AEStronglyMeasurable F μT2 → (∀ z ∈ sqIoc z₀ r₀, z ∉ Ω → c z = 0) → Continuous c →
      ∫ p, F p * c (toC_sq z₀ r₀ p) ∂μT2 = (Real.pi / r₀) ^ 2 • ∫ z in Ω, F (ofC_sq z₀ r₀ z) * c z := fun F c hFm hc0 hc => by
    have hFm_sq : AEStronglyMeasurable (fun z => F (ofC_sq z₀ r₀ z)) (volume.restrict (sqIoc z₀ r₀)) :=
      aestronglyMeasurable_ofC_sq (z₀ := z₀) hr₀ hFm
    have h := integral_toC_sq_eq (z₀ := z₀) hr₀ (fun z => F (ofC_sq z₀ r₀ z) * c z)
      (hFm_sq.mul hc.aestronglyMeasurable)
    simp_rw [ofC_toC_sq hr₀] at h
    rw [h]; congr 1
    exact setIntegral_subset_of_zero (sqIoc_measurableSet z₀ r₀) hΩo.measurableSet
      (hΩ_sub.trans (ball_subset_sqIoc z₀ r₀)) fun z hs hno => by rw [hc0 z hs hno, mul_zero]
  have h1 : ∫ p, g₁ p * deriv (fun t : ℝ => ψ (p.1 + t, p.2)) 0 ∂μT2 =
      (Real.pi / r₀) ^ 2 • ∫ z in Ω, sc * g₁ (ofC_sq z₀ r₀ z) * (dx φ z : ℂ) := by
    have hcongr : ∫ p, g₁ p * deriv (fun t : ℝ => ψ (p.1 + t, p.2)) 0 ∂μT2 =
        ∫ p, ((sc : ℂ) * g₁ p) * (dx φ (toC_sq z₀ r₀ p) : ℂ) ∂μT2 :=
      integral_congr_ae (ae_mem_μT2.mono fun p hp => by
        dsimp only; rw [(hψ_der p hp.1 hp.2).2.1]; ring)
    rw [hcongr]
    exact hpull (fun p => (sc : ℂ) * g₁ p) (fun z => (dx φ z : ℂ)) (hg₁.aestronglyMeasurable.const_mul _)
      (fun z _ hn => by simp [dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hn (hts hm)) fun w hw => image_eq_zero_of_notMem_tsupport hw)])
      (Complex.continuous_ofReal.comp (contDiff_dx hφ).continuous)
  have h2 : ∫ p, g₂ p * deriv (fun t : ℝ => ψ (p.1, p.2 + t)) 0 ∂μT2 =
      (Real.pi / r₀) ^ 2 • ∫ z in Ω, sc * g₂ (ofC_sq z₀ r₀ z) * (dy φ z : ℂ) := by
    have hcongr : ∫ p, g₂ p * deriv (fun t : ℝ => ψ (p.1, p.2 + t)) 0 ∂μT2 =
        ∫ p, ((sc : ℂ) * g₂ p) * (dy φ (toC_sq z₀ r₀ p) : ℂ) ∂μT2 :=
      integral_congr_ae (ae_mem_μT2.mono fun p hp => by
        dsimp only; rw [(hψ_der p hp.1 hp.2).2.2]; ring)
    rw [hcongr]
    exact hpull (fun p => (sc : ℂ) * g₂ p) (fun z => (dy φ z : ℂ)) (hg₂.aestronglyMeasurable.const_mul _)
      (fun z _ hn => by simp [dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hn (hts hm)) fun w hw => image_eq_zero_of_notMem_tsupport hw)])
      (Complex.continuous_ofReal.comp (contDiff_dy hφ).continuous)
  have h3 : ∫ p, f p * ψ p ∂μT2 = (Real.pi / r₀) ^ 2 • ∫ z in Ω, f (ofC_sq z₀ r₀ z) * (φ z : ℂ) := by
    have hcongr : ∫ p, f p * ψ p ∂μT2 = ∫ p, f p * (φ (toC_sq z₀ r₀ p) : ℂ) ∂μT2 :=
      integral_congr_ae (ae_mem_μT2.mono fun p hp => by dsimp only; rw [(hψ_der p hp.1 hp.2).1])
    rw [hcongr]
    exact hpull f (fun z => (φ z : ℂ)) hf.aestronglyMeasurable
      (fun z _ hn => by simp [image_eq_zero_of_notMem_tsupport fun hm => hn (hts hm)])
      (Complex.continuous_ofReal.comp hφ.continuous)
  rw [h1, h2, h3, ← smul_add, ← smul_add] at hsum_T
  have hsmul0 := (smul_eq_zero.mp hsum_T).resolve_left (by positivity : (Real.pi / r₀) ^ 2 ≠ 0)
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using (measure_mono hΩ_sub).trans_lt (measure_ball_lt_top (μ := volume) (x := z₀) (r := r₀))⟩
  have hi_b : ∀ {G : ℝ × ℝ → ℂ} {c : ℂ → ℝ}, MemLp G 2 μT2 → Continuous c → HasCompactSupport c →
      IntegrableOn (fun z => G (ofC_sq z₀ r₀ z) * (c z : ℂ)) Ω := fun {G} {c} hG hc hcs_c => by
    obtain ⟨M, hM⟩ := hcs_c.isCompact.exists_bound_of_continuousOn hc.continuousOn
    exact (((memLp_ofC_sq (z₀ := z₀) hr₀ hG).mono_measure
      (Measure.restrict_mono (hΩ_sub.trans (ball_subset_sqIoc z₀ r₀)) le_rfl)).integrable one_le_two).bdd_mul
      (c := max M 0) (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        dsimp only [Function.comp_apply]; rw [Complex.norm_real]
        by_cases hm : z ∈ tsupport c
        · exact (hM z hm).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]; exact le_max_right _ _) |>.congr
      (Filter.Eventually.of_forall fun _ => by dsimp only [Function.comp_apply]; ring)
  have hj1 : IntegrableOn (fun z => (sc : ℂ) * g₁ (ofC_sq z₀ r₀ z) * (dx φ z : ℂ)) Ω :=
    ((hi_b hg₁ (contDiff_dx hφ).continuous (hasCompactSupport_dx hcs)).const_mul (sc : ℂ)).congr
      (Filter.Eventually.of_forall fun _ => by ring)
  have hj2 : IntegrableOn (fun z => (sc : ℂ) * g₂ (ofC_sq z₀ r₀ z) * (dy φ z : ℂ)) Ω :=
    ((hi_b hg₂ (contDiff_dy hφ).continuous (hasCompactSupport_dy hcs)).const_mul (sc : ℂ)).congr
      (Filter.Eventually.of_forall fun _ => by ring)
  have hj3 : IntegrableOn (fun z => f (ofC_sq z₀ r₀ z) * (φ z : ℂ)) Ω := hi_b hf hφ.continuous hcs
  have hj12 : IntegrableOn (fun z => (sc : ℂ) * g₁ (ofC_sq z₀ r₀ z) * (dx φ z : ℂ) +
      (sc : ℂ) * g₂ (ofC_sq z₀ r₀ z) * (dy φ z : ℂ)) Ω := hj1.add hj2
  rw [← integral_add hj1 hj2, ← integral_add hj12 hj3] at hsmul0
  exact hsmul0

private lemma hasWeakGrad_of_torus_coeff {Ω : Set ℂ} (hΩo : IsOpen Ω)
    {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hΩ_sub : Ω ⊆ Metric.ball z₀ r₀)
    {g gx gy : ℝ × ℝ → ℂ} (hg : MemLp g 2 μT2) (hgx : MemLp gx 2 μT2) (hgy : MemLp gy 2 μT2)
    (hcx : ∀ k : ℤ × ℤ, fcoeff2 gx k = Complex.I * (k.1 : ℂ) * fcoeff2 g k)
    (hcy : ∀ k : ℤ × ℤ, fcoeff2 gy k = Complex.I * (k.2 : ℂ) * fcoeff2 g k) :
    let sc := r₀ / Real.pi
    HasWeakGrad Ω (fun z => g (ofC_sq z₀ r₀ z))
      (fun z => (sc⁻¹ : ℂ) * gx (ofC_sq z₀ r₀ z))
      (fun z => (sc⁻¹ : ℂ) * gy (ofC_sq z₀ r₀ z)) := by
  intro sc
  have hsc_pos : 0 < sc := div_pos hr₀ Real.pi_pos
  have hsc_c : (sc : ℂ) ≠ 0 := by exact_mod_cast hsc_pos.ne'
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using (measure_mono hΩ_sub).trans_lt (measure_ball_lt_top (μ := volume) (x := z₀) (r := r₀))⟩
  have hi_b : ∀ {G : ℝ × ℝ → ℂ} {c : ℂ → ℝ}, MemLp G 2 μT2 → Continuous c → HasCompactSupport c →
      IntegrableOn (fun z => G (ofC_sq z₀ r₀ z) * (c z : ℂ)) Ω := fun {G} {c} hG hc hcs_c => by
    obtain ⟨M, hM⟩ := hcs_c.isCompact.exists_bound_of_continuousOn hc.continuousOn
    exact (((memLp_ofC_sq (z₀ := z₀) hr₀ hG).mono_measure
      (Measure.restrict_mono (hΩ_sub.trans (ball_subset_sqIoc z₀ r₀)) le_rfl)).integrable one_le_two).bdd_mul
      (c := max M 0) (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        dsimp only [Function.comp_apply]; rw [Complex.norm_real]
        by_cases hm : z ∈ tsupport c
        · exact (hM z hm).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]; exact le_max_right _ _) |>.congr
      (Filter.Eventually.of_forall fun _ => by dsimp only [Function.comp_apply]; ring)
  constructor
  · intro φ hφ hcs hts
    have h := torus_curl_div_test hΩo hr₀ hΩ_sub hg (memLp_const (0 : ℂ)) hgx
      (fun k => by rw [hcx k]; simp [fcoeff2]) hφ hcs hts
    have h1 : IntegrableOn (fun z => (sc : ℂ) * g (ofC_sq z₀ r₀ z) * (dx φ z : ℂ)) Ω :=
      ((hi_b hg (contDiff_dx hφ).continuous (hasCompactSupport_dx hcs)).const_mul (sc : ℂ)).congr
        (Filter.Eventually.of_forall fun _ => by ring)
    have h2 : IntegrableOn (fun z => gx (ofC_sq z₀ r₀ z) * (φ z : ℂ)) Ω := hi_b hgx hφ.continuous hcs
    simp only [mul_zero, zero_mul, add_zero] at h
    rw [integral_add h1 h2] at h
    have hs1 : ∫ z in Ω, (sc : ℂ) * g (ofC_sq z₀ r₀ z) * (dx φ z : ℂ) =
        (sc : ℂ) * ∫ z in Ω, g (ofC_sq z₀ r₀ z) * (dx φ z : ℂ) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hΩo.measurableSet fun _ _ => by ring
    have hs2 : ∫ z in Ω, (sc⁻¹ : ℂ) * gx (ofC_sq z₀ r₀ z) * (φ z : ℂ) =
        (sc⁻¹ : ℂ) * ∫ z in Ω, gx (ofC_sq z₀ r₀ z) * (φ z : ℂ) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hΩo.measurableSet fun _ _ => by ring
    rw [hs1] at h; dsimp only; rw [hs2]
    have := congrArg ((sc : ℂ)⁻¹ * ·) h
    field_simp [hsc_c] at this ⊢; linear_combination this
  · intro φ hφ hcs hts
    have h := torus_curl_div_test hΩo hr₀ hΩ_sub (memLp_const (0 : ℂ)) hg hgy
      (fun k => by rw [hcy k]; simp [fcoeff2]) hφ hcs hts
    have h1 : IntegrableOn (fun z => (sc : ℂ) * g (ofC_sq z₀ r₀ z) * (dy φ z : ℂ)) Ω :=
      ((hi_b hg (contDiff_dy hφ).continuous (hasCompactSupport_dy hcs)).const_mul (sc : ℂ)).congr
        (Filter.Eventually.of_forall fun _ => by ring)
    have h2 : IntegrableOn (fun z => gy (ofC_sq z₀ r₀ z) * (φ z : ℂ)) Ω := hi_b hgy hφ.continuous hcs
    simp only [mul_zero, zero_mul, zero_add] at h
    rw [integral_add h1 h2] at h
    have hs1 : ∫ z in Ω, (sc : ℂ) * g (ofC_sq z₀ r₀ z) * (dy φ z : ℂ) =
        (sc : ℂ) * ∫ z in Ω, g (ofC_sq z₀ r₀ z) * (dy φ z : ℂ) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hΩo.measurableSet fun _ _ => by ring
    have hs2 : ∫ z in Ω, (sc⁻¹ : ℂ) * gy (ofC_sq z₀ r₀ z) * (φ z : ℂ) =
        (sc⁻¹ : ℂ) * ∫ z in Ω, gy (ofC_sq z₀ r₀ z) * (φ z : ℂ) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hΩo.measurableSet fun _ _ => by ring
    rw [hs1] at h; dsimp only; rw [hs2]
    have := congrArg ((sc : ℂ)⁻¹ * ·) h
    field_simp [hsc_c] at this ⊢; linear_combination this

/-! ### Main Biot–Savart theorem on a bounded open domain `Ω ⊆ ball z₀ R` -/

lemma biot_savart_domain {Ω : Set ℂ} (hΩo : IsOpen Ω) {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hΩ_sub : Ω ⊆ Metric.ball z₀ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℂ → ℝ), MemLp B 2 (volume.restrict Ω) →
      let r₀ := R + 2
      let sc := r₀ / Real.pi
      ∃ (u A₁ A₂ : Lp ℂ 2 μT2),
        InHs 2 (fcoeff2 u) ∧ InHs 1 (fcoeff2 A₁) ∧ InHs 1 (fcoeff2 A₂) ∧
        (∑' k : ℤ × ℤ, wt k * (‖fcoeff2 A₁ k‖ ^ 2 + ‖fcoeff2 A₂ k‖ ^ 2)) ≤
          C * ∫ z in Ω, B z ^ 2 ∧
        (∀ᵐ p ∂μT2, (u p).im = 0 ∧ (A₁ p).im = 0 ∧ (A₂ p).im = 0) ∧
        (∀ k : ℤ × ℤ, fcoeff2 A₁ k = Complex.I * (k.2 : ℂ) * fcoeff2 u k) ∧
        (∀ k : ℤ × ℤ, fcoeff2 A₂ k = -(Complex.I * (k.1 : ℂ) * fcoeff2 u k)) ∧
        (let u_r : ℂ → ℝ := fun z => sc ^ 2 * (u (ofC_sq z₀ r₀ z)).re
         let A₁_r : ℂ → ℝ := fun z => sc * (A₁ (ofC_sq z₀ r₀ z)).re
         let A₂_r : ℂ → ℝ := fun z => sc * (A₂ (ofC_sq z₀ r₀ z)).re
         MemLp u_r 2 (volume.restrict Ω) ∧
         MemLp A₁_r 2 (volume.restrict Ω) ∧
         MemLp A₂_r 2 (volume.restrict Ω) ∧
         HasWeakGrad Ω (fun z => (u_r z : ℂ)) (fun z => (-A₂_r z : ℂ)) (fun z => (A₁_r z : ℂ)) ∧
         (∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
           ∫ z in Ω, ((-A₂_r z) * dx φ z + A₁_r z * dy φ z - B z * φ z) = 0) ∧
         (∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
           ∫ z in Ω, (A₁_r z * dx φ z + A₂_r z * dy φ z) = 0)) := by
  let r₀ : ℝ := R + 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  have hR_le : R ≤ r₀ := by dsimp [r₀]; linarith
  have hΩ_r₀ : Ω ⊆ Metric.ball z₀ r₀ := hΩ_sub.trans (Metric.ball_subset_ball hR_le)
  have hΩ_sq : Ω ⊆ sqIoc z₀ r₀ := hΩ_r₀.trans (ball_subset_sqIoc z₀ r₀)
  let sc : ℝ := r₀ / Real.pi
  have hsc_pos : 0 < sc := div_pos hr₀ Real.pi_pos
  have hsc_c : (sc : ℂ) ≠ 0 := by exact_mod_cast hsc_pos.ne'
  let D_aux : Set ℂ := Metric.ball (z₀ + ((R + 1 : ℝ) : ℂ)) (1 / 2)
  have hD_sub_sq : D_aux ⊆ sqIoc z₀ r₀ := fun w hw => by
    have hd : ‖w - (z₀ + ((R + 1 : ℝ) : ℂ))‖ < 1 / 2 := by simpa [D_aux, Metric.mem_ball, dist_eq_norm] using hw
    have hx := (Complex.abs_re_le_norm _).trans_lt hd
    have hy := (Complex.abs_im_le_norm _).trans_lt hd
    have hre : (w - z₀).re = (w - (z₀ + ((R + 1 : ℝ) : ℂ))).re + (R + 1) := by simp; ring
    have him : (w - z₀).im = (w - (z₀ + ((R + 1 : ℝ) : ℂ))).im := by simp
    have hre_w : w.re - z₀.re = (w - z₀).re := by simp
    have him_w : w.im - z₀.im = (w - z₀).im := by simp
    exact ⟨by dsimp [r₀]; linarith [(abs_lt.mp hx).1, hR], by dsimp [r₀]; linarith [(abs_lt.mp hx).2],
           by dsimp [r₀]; linarith [(abs_lt.mp hy).1, hR], by dsimp [r₀]; linarith [(abs_lt.mp hy).2, hR]⟩
  have hD_disj : Disjoint Ω D_aux := Set.disjoint_left.mpr fun w hwΩ hwD => by
    have h1 : ‖w - z₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hΩ_sub hwΩ
    have h2 : ‖w - (z₀ + ((R + 1 : ℝ) : ℂ))‖ < 1 / 2 := by simpa [D_aux, Metric.mem_ball, dist_eq_norm] using hwD
    have hre1 : (w - z₀).re < R := (le_abs_self _).trans_lt ((Complex.abs_re_le_norm _).trans_lt h1)
    have hre2 : -1 / 2 < (w - (z₀ + ((R + 1 : ℝ) : ℂ))).re := by linarith [(abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h2)).1]
    have hre_eq : (w - z₀).re = (w - (z₀ + ((R + 1 : ℝ) : ℂ))).re + (R + 1) := by simp; ring
    linarith
  have hD_lt_top : volume D_aux < ⊤ :=
    measure_ball_lt_top (μ := volume) (x := z₀ + ((R + 1 : ℝ) : ℂ)) (r := 1 / 2)
  have hD_vol_pos : 0 < volume.real D_aux :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' hD_lt_top.ne
  have hΩ_vol_lt : volume Ω < ⊤ := (measure_mono hΩ_sub).trans_lt (measure_ball_lt_top (μ := volume) (x := z₀) (r := R))
  have hΩ_vol_nn : 0 ≤ volume.real Ω := ENNReal.toReal_nonneg
  let C_ext : ℝ := 1 + volume.real Ω / volume.real D_aux
  let C : ℝ := 2 * (Real.pi / r₀) ^ 2 * (twoPi ^ 2)⁻¹ * C_ext
  refine ⟨C, by dsimp [C, C_ext]; positivity, fun B hB => ?_⟩
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_vol_lt⟩
  have : IsFiniteMeasure (volume.restrict D_aux) := ⟨by simpa using hD_lt_top⟩
  let c₀ : ℝ := (∫ z in Ω, B z) / volume.real D_aux
  let B_ext : ℂ → ℝ := fun z => Ω.indicator B z - D_aux.indicator (fun _ => c₀) z
  have hBext_l2 : MemLp B_ext 2 (volume.restrict (sqIoc z₀ r₀)) :=
    ((memLp_indicator_real hΩo.measurableSet hB).sub
      (memLp_indicator_real Metric.isOpen_ball.measurableSet (memLp_const c₀))).restrict (sqIoc z₀ r₀)
  let f : ℝ × ℝ → ℂ := fun p => (B_ext (toC_sq z₀ r₀ p) : ℂ)
  have hf_l2 : MemLp f 2 μT2 :=
    memLp_toC_sq (z₀ := z₀) hr₀
      (hBext_l2.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hBext_l2.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => by rw [Complex.norm_real]))
  obtain ⟨u₀, A₁₀, A₂₀, hu_fc, hA1_fc, hA2_fc, hu_H2, hA1_H1, hA2_H1, hH1_bd⟩ := biot_savart_fourier hf_l2
  let u : Lp ℂ 2 μT2 := -u₀
  let A₁ : Lp ℂ 2 μT2 := -A₁₀
  let A₂ : Lp ℂ 2 μT2 := -A₂₀
  have hfc_neg : ∀ (g : Lp ℂ 2 μT2) (k : ℤ × ℤ), fcoeff2 ((-g : Lp ℂ 2 μT2) : ℝ × ℝ → ℂ) k = -fcoeff2 g k := fun g k => by
    have h1 := congrFun (fcoeff2_congr_ae (Lp.coeFn_neg g)) k
    rw [h1]; unfold fcoeff2
    rw [show (∫ p, e2 (-k) p * ((-g : ℝ × ℝ → ℂ) p) ∂μT2) = -∫ p, e2 (-k) p * g p ∂μT2 by
      rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall fun p => by dsimp only [Pi.neg_apply]; ring)]
    ring
  have hf_herm : ∀ k : ℤ × ℤ, fcoeff2 f (-k) = starRingEnd ℂ (fcoeff2 f k) := fun k => by
    have hce1 : ∀ (n : ℤ) (t : ℝ), starRingEnd ℂ (e1 n t) = e1 (-n) t := fun n t => by
      unfold e1; rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg]; push_cast; ring
    have hconj : ∀ p, e2 (- -k) p * f p = starRingEnd ℂ (e2 (-k) p * f p) := fun p => by
      have he : e2 (- -k) p = starRingEnd ℂ (e2 (-k) p) := by
        unfold e2; rw [map_mul, hce1, hce1]; simp only [Prod.fst_neg, Prod.snd_neg, neg_neg]
      rw [map_mul, he]; dsimp [f]; rw [Complex.conj_ofReal]
    unfold fcoeff2
    rw [integral_congr_ae (Filter.Eventually.of_forall hconj), integral_conj,
      map_mul, map_inv₀, Complex.conj_ofReal]
  have huh : ∀ k : ℤ × ℤ, fcoeff2 u (-k) = starRingEnd ℂ (fcoeff2 u k) := fun k => by
    rw [hfc_neg u₀ (-k), hfc_neg u₀ k, hu_fc (-k), hu_fc k]
    by_cases hk : k = (0, 0)
    · subst hk; simp
    · have hnk : -k ≠ (0, 0) := fun h => hk (Prod.ext (by have := congrArg Prod.fst h; simp at this; exact this)
        (by have := congrArg Prod.snd h; simp at this; exact this))
      rw [ite_eq_right hnk, ite_eq_right hk, hf_herm k]
      simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_sq, map_neg, map_mul, map_inv₀, Complex.conj_ofReal]
  have hu_im : ∀ᵐ p ∂μT2, (u p).im = 0 := ae_im_eq_zero_of_hermitian (Lp.memLp u) huh
  have hA1_im : ∀ᵐ p ∂μT2, (A₁ p).im = 0 := ae_im_eq_zero_of_hermitian (Lp.memLp A₁) fun k => by
    rw [hfc_neg A₁₀ (-k), hfc_neg A₁₀ k, hA1_fc (-k), hA1_fc k]
    have hu_h' : -fcoeff2 u₀ (-k) = starRingEnd ℂ (-fcoeff2 u₀ k) := by
      rw [← hfc_neg u₀ (-k), ← hfc_neg u₀ k]; exact huh k
    have hu_h'' : fcoeff2 u₀ (-k) = starRingEnd ℂ (fcoeff2 u₀ k) := by
      simpa only [map_neg, neg_inj] using hu_h'
    rw [hu_h'']
    simp only [Prod.snd_neg, Int.cast_neg, map_neg, map_mul, Complex.conj_I, map_intCast]; ring
  have hA2_im : ∀ᵐ p ∂μT2, (A₂ p).im = 0 := ae_im_eq_zero_of_hermitian (Lp.memLp A₂) fun k => by
    rw [hfc_neg A₂₀ (-k), hfc_neg A₂₀ k, hA2_fc (-k), hA2_fc k]
    have hu_h' : -fcoeff2 u₀ (-k) = starRingEnd ℂ (-fcoeff2 u₀ k) := by
      rw [← hfc_neg u₀ (-k), ← hfc_neg u₀ k]; exact huh k
    have hu_h'' : fcoeff2 u₀ (-k) = starRingEnd ℂ (fcoeff2 u₀ k) := by
      simpa only [map_neg, neg_inj] using hu_h'
    rw [hu_h'']
    simp only [Prod.fst_neg, Int.cast_neg, map_neg, map_mul, Complex.conj_I, map_intCast]; ring
  have hA1_m : ∀ k : ℤ × ℤ, fcoeff2 A₁ k = Complex.I * (k.2 : ℂ) * fcoeff2 u k := fun k => by
    rw [hfc_neg A₁₀ k, hA1_fc k, hfc_neg u₀ k]; ring
  have hA2_m : ∀ k : ℤ × ℤ, fcoeff2 A₂ k = -(Complex.I * (k.1 : ℂ) * fcoeff2 u k) := fun k => by
    rw [hfc_neg A₂₀ k, hA2_fc k, hfc_neg u₀ k]; ring
  have hBext_sq : ∫ z in sqIoc z₀ r₀, B_ext z ^ 2 ≤ C_ext * ∫ z in Ω, B z ^ 2 := by
    have hcs : (∫ z in Ω, B z) ^ 2 ≤ volume.real Ω * ∫ z in Ω, B z ^ 2 := by
      have h1 : |∫ z in Ω, B z| ≤ Real.sqrt (volume.real Ω) * Real.sqrt (∫ z in Ω, B z ^ 2) := by
        have hle := norm_integral_le_integral_norm B (μ := volume.restrict Ω)
        have hhold := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) (μ := volume.restrict Ω)
          (by constructor <;> norm_num) (memLp_const (1 : ℝ)) hB
        have h1_rhs : (∫ z in Ω, ‖(1 : ℝ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (volume.real Ω) := by
          simp [integral_const, smul_eq_mul, Real.sqrt_eq_rpow]
        have h2_rhs : (∫ z in Ω, ‖B z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z in Ω, B z ^ 2) := by
          rw [show (fun z => ‖B z‖ ^ (2 : ℝ)) = fun z => B z ^ 2 from funext fun z => by
            rw [Real.rpow_two, Real.norm_eq_abs, sq_abs], Real.sqrt_eq_rpow]
        rw [h1_rhs, h2_rhs] at hhold
        have hle' : |∫ z in Ω, B z| ≤ ∫ z in Ω, |B z| := by simpa [Real.norm_eq_abs] using hle
        exact hle'.trans (by simpa [one_mul, Real.norm_eq_abs] using hhold)
      calc (∫ z in Ω, B z) ^ 2 = |∫ z in Ω, B z| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (volume.real Ω) * Real.sqrt (∫ z in Ω, B z ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = volume.real Ω * ∫ z in Ω, B z ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hΩ_vol_nn, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    have hpt_sq : ∀ z, B_ext z ^ 2 = Ω.indicator (fun w => B w ^ 2) z + D_aux.indicator (fun _ => c₀ ^ 2) z := fun z => by
      dsimp [B_ext]
      by_cases h1 : z ∈ Ω
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (Set.disjoint_left.mp hD_disj h1),
          Set.indicator_of_mem h1, Set.indicator_of_notMem (Set.disjoint_left.mp hD_disj h1)]; ring
      · by_cases h2 : z ∈ D_aux
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
            Set.indicator_of_notMem h1, Set.indicator_of_mem h2]; ring
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]; ring
    simp_rw [hpt_sq]
    have hi1 : IntegrableOn (Ω.indicator (fun w => B w ^ 2)) (sqIoc z₀ r₀) :=
      ((integrable_indicator_iff hΩo.measurableSet).mpr ((memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mp hB)).integrableOn
    have hi2 : IntegrableOn (D_aux.indicator (fun _ => c₀ ^ 2)) (sqIoc z₀ r₀) :=
      ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (integrable_const (c₀ ^ 2))).integrableOn
    rw [integral_add hi1 hi2,
      setIntegral_indicator hΩo.measurableSet, Set.inter_eq_right.mpr hΩ_sq,
      setIntegral_indicator Metric.isOpen_ball.measurableSet, Set.inter_eq_right.mpr hD_sub_sq,
      setIntegral_const, smul_eq_mul]
    have hc0_le : volume.real D_aux * c₀ ^ 2 ≤ (volume.real Ω / volume.real D_aux) * ∫ z in Ω, B z ^ 2 := by
      dsimp [c₀]; rw [div_pow]
      have heq : volume.real D_aux * ((∫ z in Ω, B z) ^ 2 / volume.real D_aux ^ 2) =
          (∫ z in Ω, B z) ^ 2 / volume.real D_aux := by field_simp [hD_vol_pos.ne']
      rw [heq]; calc (∫ z in Ω, B z) ^ 2 / volume.real D_aux
          ≤ (volume.real Ω * ∫ z in Ω, B z ^ 2) / volume.real D_aux :=
            div_le_div_of_nonneg_right hcs hD_vol_pos.le
        _ = (volume.real Ω / volume.real D_aux) * ∫ z in Ω, B z ^ 2 := by ring
    dsimp [C_ext]; linarith
  have hwt_bd : (∑' k : ℤ × ℤ, wt k * (‖fcoeff2 A₁ k‖ ^ 2 + ‖fcoeff2 A₂ k‖ ^ 2)) ≤ C * ∫ z in Ω, B z ^ 2 := by
    have hparse := (hasSum_sq_fcoeff2 hf_l2).tsum_eq
    have hnorm_f : ∫ p, ‖f p‖ ^ 2 ∂μT2 = (Real.pi / r₀) ^ 2 * ∫ z in sqIoc z₀ r₀, B_ext z ^ 2 := by
      have h := integral_toC_sq_eq (z₀ := z₀) hr₀ (fun z => B_ext z ^ 2)
        ((memLp_two_iff_integrable_sq hBext_l2.aestronglyMeasurable).mp hBext_l2).aestronglyMeasurable
      rw [show (∫ p, ‖f p‖ ^ 2 ∂μT2) = ∫ p, B_ext (toC_sq z₀ r₀ p) ^ 2 ∂μT2 from
        integral_congr_ae (Filter.Eventually.of_forall fun p => by dsimp [f]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]), h]
      exact smul_eq_mul _ _
    have hfc_eq : (∑' k : ℤ × ℤ, wt k * (‖fcoeff2 A₁ k‖ ^ 2 + ‖fcoeff2 A₂ k‖ ^ 2)) =
        ∑' k : ℤ × ℤ, wt k * (‖fcoeff2 A₁₀ k‖ ^ 2 + ‖fcoeff2 A₂₀ k‖ ^ 2) :=
      tsum_congr fun k => by rw [hfc_neg A₁₀ k, hfc_neg A₂₀ k, norm_neg, norm_neg]
    rw [hfc_eq]
    calc ∑' k : ℤ × ℤ, wt k * (‖fcoeff2 A₁₀ k‖ ^ 2 + ‖fcoeff2 A₂₀ k‖ ^ 2)
        ≤ 2 * ∑' k : ℤ × ℤ, ‖fcoeff2 f k‖ ^ 2 := hH1_bd
      _ = 2 * ((twoPi ^ 2)⁻¹ * ∫ p, ‖f p‖ ^ 2 ∂μT2) := by rw [hparse]
      _ = 2 * ((twoPi ^ 2)⁻¹ * ((Real.pi / r₀) ^ 2 * ∫ z in sqIoc z₀ r₀, B_ext z ^ 2)) := by rw [hnorm_f]
      _ ≤ 2 * ((twoPi ^ 2)⁻¹ * ((Real.pi / r₀) ^ 2 * (C_ext * ∫ z in Ω, B z ^ 2))) := by gcongr
      _ = C * ∫ z in Ω, B z ^ 2 := by dsimp [C]; ring
  have hmem_Ω : ∀ (g : Lp ℂ 2 μT2) (sc' : ℝ),
      MemLp (fun z => sc' * (g (ofC_sq z₀ r₀ z)).re) 2 (volume.restrict Ω) := fun g sc' => by
    have h1 := memLp_ofC_sq (z₀ := z₀) hr₀ (Lp.memLp g)
    have h2 : MemLp (fun z => (g (ofC_sq z₀ r₀ z)).re) 2 (volume.restrict (sqIoc z₀ r₀)) :=
      h1.norm.mono' (Complex.continuous_re.comp_aestronglyMeasurable h1.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm _)
    exact (h2.const_mul sc').mono_measure (Measure.restrict_mono hΩ_sq le_rfl)
  have hae_real_Ω : ∀ (g : Lp ℂ 2 μT2), (∀ᵐ p ∂μT2, (g p).im = 0) →
      (fun z => ((g (ofC_sq z₀ r₀ z)).re : ℂ)) =ᵐ[volume.restrict Ω] fun z => g (ofC_sq z₀ r₀ z) := fun g him =>
    (ae_restrict_of_ae_restrict_of_subset hΩ_sub
      (ae_ofC_eq_of_ae_toC (z₀ := z₀) hr₀ hR_le
        (g := fun p => g p - ((g p).re : ℂ)) (u := fun _ => 0)
        (him.mono fun p hp _ => by apply Complex.ext <;> simp [hp]))).mono fun z hz => (sub_eq_zero.mp hz).symm
  have hu_re := hae_real_Ω u hu_im
  have hA1_re := hae_real_Ω A₁ hA1_im
  have hA2_re := hae_real_Ω A₂ hA2_im
  have hnegA2_Ω : (fun z => (-A₂ : Lp ℂ 2 μT2) (ofC_sq z₀ r₀ z)) =ᵐ[volume.restrict Ω]
      fun z => -(A₂ (ofC_sq z₀ r₀ z)) :=
    ae_restrict_of_ae_restrict_of_subset hΩ_sub
      (ae_ofC_eq_of_ae_toC (z₀ := z₀) hr₀ hR_le
        (g := fun p => (-A₂ : Lp ℂ 2 μT2) p + A₂ p) (u := fun _ => 0)
        ((Lp.coeFn_neg A₂).mono fun p hp _ => by dsimp only [Pi.neg_apply] at hp; rw [hp, neg_add_cancel])
      |>.mono fun z hz => eq_neg_of_add_eq_zero_left hz)
  have hwg_u' := hasWeakGrad_of_torus_coeff hΩo hr₀ hΩ_r₀
    (Lp.memLp u) (Lp.memLp (-A₂)) (Lp.memLp A₁)
    (fun k => by rw [hfc_neg A₂ k, hA2_m k]; ring)
    (fun k => by rw [hA1_m k])
  have hwg_real : HasWeakGrad Ω
      (fun z => ((sc ^ 2 * (u (ofC_sq z₀ r₀ z)).re : ℝ) : ℂ))
      (fun z => ((-(sc * (A₂ (ofC_sq z₀ r₀ z)).re) : ℝ) : ℂ))
      (fun z => ((sc * (A₁ (ofC_sq z₀ r₀ z)).re : ℝ) : ℂ)) := by
    constructor
    · intro φ hφ hcs hts
      have hsc_m := congrArg ((sc ^ 2 : ℂ) * ·) (hwg_u'.1 φ hφ hcs hts)
      rw [← integral_const_mul, mul_neg, ← integral_const_mul] at hsc_m
      have hL : ∫ z in Ω, ((sc ^ 2 * (u (ofC_sq z₀ r₀ z)).re : ℝ) : ℂ) * (dx φ z : ℂ) =
          ∫ z in Ω, (sc ^ 2 : ℂ) * (u (ofC_sq z₀ r₀ z) * (dx φ z : ℂ)) :=
        integral_congr_ae (hu_re.mono fun z hz => by
          have hz' : ((u (ofC_sq z₀ r₀ z)).re : ℂ) = u (ofC_sq z₀ r₀ z) := hz
          push_cast; rw [hz']; ring)
      have hR : ∫ z in Ω, ((-(sc * (A₂ (ofC_sq z₀ r₀ z)).re) : ℝ) : ℂ) * (φ z : ℂ) =
          ∫ z in Ω, (sc ^ 2 : ℂ) * ((sc⁻¹ : ℂ) * (-A₂ : Lp ℂ 2 μT2) (ofC_sq z₀ r₀ z) * (φ z : ℂ)) :=
        integral_congr_ae (by
          filter_upwards [hA2_re, hnegA2_Ω] with z hz hn
          have hz' : ((A₂ (ofC_sq z₀ r₀ z)).re : ℂ) = A₂ (ofC_sq z₀ r₀ z) := hz
          rw [hn]; push_cast; rw [hz']; field_simp [hsc_c])
      exact hL.trans (hsc_m.trans (congrArg Neg.neg hR.symm))
    · intro φ hφ hcs hts
      have hsc_m := congrArg ((sc ^ 2 : ℂ) * ·) (hwg_u'.2 φ hφ hcs hts)
      rw [← integral_const_mul, mul_neg, ← integral_const_mul] at hsc_m
      have hL : ∫ z in Ω, ((sc ^ 2 * (u (ofC_sq z₀ r₀ z)).re : ℝ) : ℂ) * (dy φ z : ℂ) =
          ∫ z in Ω, (sc ^ 2 : ℂ) * (u (ofC_sq z₀ r₀ z) * (dy φ z : ℂ)) :=
        integral_congr_ae (hu_re.mono fun z hz => by
          have hz' : ((u (ofC_sq z₀ r₀ z)).re : ℂ) = u (ofC_sq z₀ r₀ z) := hz
          push_cast; rw [hz']; ring)
      have hR : ∫ z in Ω, ((sc * (A₁ (ofC_sq z₀ r₀ z)).re : ℝ) : ℂ) * (φ z : ℂ) =
          ∫ z in Ω, (sc ^ 2 : ℂ) * ((sc⁻¹ : ℂ) * A₁ (ofC_sq z₀ r₀ z) * (φ z : ℂ)) :=
        integral_congr_ae (hA1_re.mono fun z hz => by
          have hz' : ((A₁ (ofC_sq z₀ r₀ z)).re : ℂ) = A₁ (ofC_sq z₀ r₀ z) := hz
          push_cast; rw [hz']; field_simp [hsc_c])
      exact hL.trans (hsc_m.trans (congrArg Neg.neg hR.symm))
  have hi_rm : ∀ {v : ℂ → ℝ} {c : ℂ → ℝ}, MemLp v 2 (volume.restrict Ω) → Continuous c → HasCompactSupport c →
      IntegrableOn (fun z => v z * c z) Ω := fun {v} {c} hv hc' hcs' => by
    obtain ⟨M, hM⟩ := hcs'.isCompact.exists_bound_of_continuousOn hc'.continuousOn
    exact ((hv.integrable one_le_two).bdd_mul (c := max M 0) hc'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        by_cases hm : z ∈ tsupport c
        · exact (hM z hm).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]; exact le_max_right _ _)).congr
      (Filter.Eventually.of_forall fun _ => by ring)
  refine ⟨u, A₁, A₂, ?_, ?_, ?_, hwt_bd, ?_, hA1_m, hA2_m,
    hmem_Ω u (sc ^ 2), hmem_Ω A₁ sc, hmem_Ω A₂ sc, hwg_real, ?_, ?_⟩
  · have : fcoeff2 u = fun k => -fcoeff2 u₀ k := funext (hfc_neg u₀)
    rw [this]; exact inHs_neg_fun hu_H2
  · have : fcoeff2 A₁ = fun k => -fcoeff2 A₁₀ k := funext (hfc_neg A₁₀)
    rw [this]; exact inHs_neg_fun hA1_H1
  · have : fcoeff2 A₂ = fun k => -fcoeff2 A₂₀ k := funext (hfc_neg A₂₀)
    rw [this]; exact inHs_neg_fun hA2_H1
  · filter_upwards [hu_im, hA1_im, hA2_im] with p h1 h2 h3; exact ⟨h1, h2, h3⟩
  · intro φ hφ hcs hts
    have hfc0 : fcoeff2 f (0, 0) = 0 := by
      unfold fcoeff2
      have he0 : ∀ p, e2 (-(0, 0)) p = 1 := fun p => by simp [e2, e1]
      simp_rw [he0, one_mul]
      have h := integral_toC_sq_eq (z₀ := z₀) hr₀ (fun z => (B_ext z : ℂ))
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hBext_l2.aestronglyMeasurable)
      rw [show (∫ p, f p ∂μT2) = (Real.pi / r₀) ^ 2 • ∫ z in sqIoc z₀ r₀, (B_ext z : ℂ) from h]
      have hzero_r : ∫ z in sqIoc z₀ r₀, B_ext z = 0 := by
        have hi1 : IntegrableOn (Ω.indicator B) (sqIoc z₀ r₀) :=
          ((integrable_indicator_iff hΩo.measurableSet).mpr (hB.integrable one_le_two)).integrableOn
        have hi2 : IntegrableOn (D_aux.indicator (fun _ => c₀)) (sqIoc z₀ r₀) :=
          ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (integrable_const c₀)).integrableOn
        dsimp [B_ext]
        rw [integral_sub hi1 hi2,
          setIntegral_indicator hΩo.measurableSet, Set.inter_eq_right.mpr hΩ_sq,
          setIntegral_indicator Metric.isOpen_ball.measurableSet, Set.inter_eq_right.mpr hD_sub_sq,
          setIntegral_const, smul_eq_mul]
        dsimp [c₀]; field_simp [hD_vol_pos.ne']; ring
      have hzero_c : ∫ z in sqIoc z₀ r₀, (B_ext z : ℂ) = 0 := by
        have hBext_int : IntegrableOn B_ext (sqIoc z₀ r₀) :=
          (((integrable_indicator_iff hΩo.measurableSet).mpr (hB.integrable one_le_two)).sub
            ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (integrable_const c₀))).integrableOn
        change ∫ z in sqIoc z₀ r₀, Complex.ofRealCLM (B_ext z) = 0
        rw [Complex.ofRealCLM.integral_comp_comm hBext_int]
        simp [Complex.ofRealCLM_apply, hzero_r]
      simp [hzero_c]
    have hc := torus_curl_div_test hΩo hr₀ hΩ_r₀ (Lp.memLp (-A₂)) (Lp.memLp A₁) hf_l2.neg
      (fun k => by
        have hfn : fcoeff2 (-f) k = -fcoeff2 f k := by
          unfold fcoeff2
          rw [show (∫ p, e2 (-k) p * (-f) p ∂μT2) = -∫ p, e2 (-k) p * f p ∂μT2 by
            rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall fun p => by dsimp only [Pi.neg_apply]; ring)]
          ring
        rw [hfc_neg A₂ k, hA2_m k, hA1_m k, hfn]
        by_cases hk : k = (0, 0)
        · subst hk; simp [hfc0]
        · have hc_val : fcoeff2 u k = ((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2)⁻¹ * fcoeff2 f k := by
            rw [hfc_neg u₀ k, hu_fc k, ite_eq_right hk]; push_cast; ring
          have hne : ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 : ℝ) ≠ 0 := by
            intro hz; apply hk
            have hk1 : (k.1 : ℝ) = 0 := by nlinarith
            have hk2 : (k.2 : ℝ) = 0 := by nlinarith
            exact Prod.ext (by exact_mod_cast hk1) (by exact_mod_cast hk2)
          have hne_c : ((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hne
          rw [hc_val]
          have h1 : Complex.I * (k.1 : ℂ) * - -(Complex.I * (k.1 : ℂ) * (((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2)⁻¹ * fcoeff2 f k)) +
              Complex.I * (k.2 : ℂ) * (Complex.I * (k.2 : ℂ) * (((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2)⁻¹ * fcoeff2 f k)) =
              Complex.I ^ 2 * (((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2) * ((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2)⁻¹) * fcoeff2 f k := by ring
          rw [h1, Complex.I_sq, mul_inv_cancel₀ hne_c, mul_one, neg_one_mul])
      hφ hcs hts
    have hB_eq : ∀ z ∈ Ω, f (ofC_sq z₀ r₀ z) = (B z : ℂ) := fun z hz => by
      dsimp [f, B_ext]; rw [toC_ofC_sq hr₀, Set.indicator_of_mem hz, Set.indicator_of_notMem (Set.disjoint_left.mp hD_disj hz)]; simp
    have hrew : ∫ z in Ω, ((-(sc * (A₂ (ofC_sq z₀ r₀ z)).re) * dx φ z +
        sc * (A₁ (ofC_sq z₀ r₀ z)).re * dy φ z - B z * φ z : ℝ) : ℂ) = 0 := by
      have hc' : ∫ z in Ω, ((sc : ℂ) * (-A₂ : Lp ℂ 2 μT2) (ofC_sq z₀ r₀ z) * (dx φ z : ℂ) +
          (sc : ℂ) * A₁ (ofC_sq z₀ r₀ z) * (dy φ z : ℂ) + (-f) (ofC_sq z₀ r₀ z) * (φ z : ℂ)) = 0 := hc
      rw [← hc']; refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩo.measurableSet, hA1_re, hA2_re, hnegA2_Ω] with z hzΩ h1 h2 hn
      have h1' : ((A₁ (ofC_sq z₀ r₀ z)).re : ℂ) = A₁ (ofC_sq z₀ r₀ z) := h1
      have h2' : ((A₂ (ofC_sq z₀ r₀ z)).re : ℂ) = A₂ (ofC_sq z₀ r₀ z) := h2
      have hfn' : (-f) (ofC_sq z₀ r₀ z) = -(B z : ℂ) := by dsimp only [Pi.neg_apply]; rw [hB_eq z hzΩ]
      rw [hn, hfn']; push_cast; rw [h1', h2']; ring
    have hint_r : IntegrableOn (fun z => -(sc * (A₂ (ofC_sq z₀ r₀ z)).re) * dx φ z +
        sc * (A₁ (ofC_sq z₀ r₀ z)).re * dy φ z - B z * φ z) Ω :=
      (((hi_rm ((hmem_Ω A₂ sc).neg) (contDiff_dx hφ).continuous (hasCompactSupport_dx hcs)).add
        (hi_rm (hmem_Ω A₁ sc) (contDiff_dy hφ).continuous (hasCompactSupport_dy hcs))).sub
        (hi_rm hB hφ.continuous hcs)).congr (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply])
    change ∫ z in Ω, Complex.ofRealCLM (-(sc * (A₂ (ofC_sq z₀ r₀ z)).re) * dx φ z +
        sc * (A₁ (ofC_sq z₀ r₀ z)).re * dy φ z - B z * φ z) = 0 at hrew
    rw [Complex.ofRealCLM.integral_comp_comm hint_r] at hrew
    have hres := congrArg Complex.re hrew
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.zero_re] at hres
    exact hres
  · intro φ hφ hcs hts
    have hc := torus_curl_div_test hΩo hr₀ hΩ_r₀ (Lp.memLp A₁) (Lp.memLp A₂) (memLp_const (0 : ℂ))
      (fun k => by rw [hA1_m k, hA2_m k]; simp [fcoeff2]; ring)
      hφ hcs hts
    have hrew : ∫ z in Ω, ((sc * (A₁ (ofC_sq z₀ r₀ z)).re * dx φ z +
        sc * (A₂ (ofC_sq z₀ r₀ z)).re * dy φ z : ℝ) : ℂ) = 0 := by
      have hc' : ∫ z in Ω, ((sc : ℂ) * A₁ (ofC_sq z₀ r₀ z) * (dx φ z : ℂ) +
          (sc : ℂ) * A₂ (ofC_sq z₀ r₀ z) * (dy φ z : ℂ) + 0 * (φ z : ℂ)) = 0 := hc
      rw [← hc']; refine integral_congr_ae ?_
      filter_upwards [hA1_re, hA2_re] with z h1 h2
      have h1' : ((A₁ (ofC_sq z₀ r₀ z)).re : ℂ) = A₁ (ofC_sq z₀ r₀ z) := h1
      have h2' : ((A₂ (ofC_sq z₀ r₀ z)).re : ℂ) = A₂ (ofC_sq z₀ r₀ z) := h2
      push_cast; rw [h1', h2']; ring
    have hint_r : IntegrableOn (fun z => sc * (A₁ (ofC_sq z₀ r₀ z)).re * dx φ z +
        sc * (A₂ (ofC_sq z₀ r₀ z)).re * dy φ z) Ω :=
      ((hi_rm (hmem_Ω A₁ sc) (contDiff_dx hφ).continuous (hasCompactSupport_dx hcs)).add
        (hi_rm (hmem_Ω A₂ sc) (contDiff_dy hφ).continuous (hasCompactSupport_dy hcs))).congr
        (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply])
    change ∫ z in Ω, Complex.ofRealCLM (sc * (A₁ (ofC_sq z₀ r₀ z)).re * dx φ z +
        sc * (A₂ (ofC_sq z₀ r₀ z)).re * dy φ z) = 0 at hrew
    rw [Complex.ofRealCLM.integral_comp_comm hint_r] at hrew
    have hres := congrArg Complex.re hrew
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.zero_re] at hres
    exact hres

/-- If `B` is `C^∞` on `Ω`, the Biot–Savart vector potential admits a `C^∞` representative
    `(A₁_sm, A₂_sm)` on `Ω` with pointwise `curl A = B` and `div A = 0`. -/
lemma biot_savart_smooth_on {Ω : Set ℂ} (hΩo : IsOpen Ω)
    {B u_r A₁_r A₂_r : ℂ → ℝ} (hB_cd : ContDiffOn ℝ smTop B Ω)
    (hu_l2 : MemLp u_r 2 (volume.restrict Ω))
    (hA₁_l2 : MemLp A₁_r 2 (volume.restrict Ω))
    (hA₂_l2 : MemLp A₂_r 2 (volume.restrict Ω))
    (hwg : HasWeakGrad Ω (fun z => (u_r z : ℂ)) (fun z => (-A₂_r z : ℂ)) (fun z => (A₁_r z : ℂ)))
    (hcurl : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z in Ω, ((-A₂_r z) * dx φ z + A₁_r z * dy φ z - B z * φ z) = 0) :
    ∃ A₁_sm A₂_sm : ℂ → ℝ,
      ContDiffOn ℝ smTop A₁_sm Ω ∧ ContDiffOn ℝ smTop A₂_sm Ω ∧
      A₁_sm =ᵐ[volume.restrict Ω] A₁_r ∧ A₂_sm =ᵐ[volume.restrict Ω] A₂_r ∧
      (∀ z ∈ Ω, dx A₂_sm z - dy A₁_sm z = B z ∧ dx A₁_sm z + dy A₂_sm z = 0) := by
  have hball_sol : ∀ w ∈ Ω, ∃ ρ > 0, Metric.ball w ρ ⊆ Ω ∧
      ∃ g_sm : ℂ → ℝ, ContDiff ℝ smTop g_sm ∧
        g_sm =ᵐ[volume.restrict (Metric.ball w (ρ / 2))] u_r ∧
        dx g_sm =ᵐ[volume.restrict (Metric.ball w (ρ / 2))] (fun z => -A₂_r z) ∧
        dy g_sm =ᵐ[volume.restrict (Metric.ball w (ρ / 2))] A₁_r ∧
        (∀ z ∈ Metric.ball w (ρ / 2), dx (dx g_sm) z + dy (dy g_sm) z = -B z) := fun w hw => by
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hΩo w hw
    have hwg_b : HasWeakGrad (Metric.ball w ρ) (fun z => (u_r z : ℂ)) (fun z => (-A₂_r z : ℂ)) (fun z => (A₁_r z : ℂ)) :=
      ⟨fun φ hφ hcs hts => by
        have h1 := hwg.1 φ hφ hcs (hts.trans hρ_sub)
        rwa [setIntegral_subset_of_zero hΩo.measurableSet Metric.isOpen_ball.measurableSet hρ_sub
              (fun z _ hn => by simp [dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hn (hts hm)) fun v hv => image_eq_zero_of_notMem_tsupport hv)]),
            setIntegral_subset_of_zero hΩo.measurableSet Metric.isOpen_ball.measurableSet hρ_sub
              (fun z _ hn => by simp [image_eq_zero_of_notMem_tsupport fun hm => hn (hts hm)])] at h1,
       fun φ hφ hcs hts => by
        have h1 := hwg.2 φ hφ hcs (hts.trans hρ_sub)
        rwa [setIntegral_subset_of_zero hΩo.measurableSet Metric.isOpen_ball.measurableSet hρ_sub
              (fun z _ hn => by simp [dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hn (hts hm)) fun v hv => image_eq_zero_of_notMem_tsupport hv)]),
            setIntegral_subset_of_zero hΩo.measurableSet Metric.isOpen_ball.measurableSet hρ_sub
              (fun z _ hn => by simp [image_eq_zero_of_notMem_tsupport fun hm => hn (hts hm)])] at h1⟩
    obtain ⟨g_sm, hg_cd, hg_ae, hdx_ae, hdy_ae, hpt⟩ := linear_elliptic_smooth hρ
      (w := fun _ => (1 : ℝ)) (c := fun _ => (0 : ℝ)) (g := fun z => -B z)
      (Y := u_r) (Yx := fun z => -A₂_r z) (Yy := A₁_r)
      contDiffOn_const contDiffOn_const (hB_cd.neg.mono hρ_sub) (fun _ _ => one_pos)
      (hu_l2.mono_measure (Measure.restrict_mono hρ_sub le_rfl))
      ((hA₂_l2.neg).mono_measure (Measure.restrict_mono hρ_sub le_rfl))
      (hA₁_l2.mono_measure (Measure.restrict_mono hρ_sub le_rfl))
      hwg_b
      (fun φ hφ hcs hts => by
        have h1 := hcurl φ hφ hcs (hts.trans hρ_sub)
        rw [setIntegral_subset_of_zero hΩo.measurableSet Metric.isOpen_ball.measurableSet hρ_sub
          (fun z _ hn => by
            rw [image_eq_zero_of_notMem_tsupport fun hm => hn (hts hm),
                dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hn (hts hm)) fun v hv => image_eq_zero_of_notMem_tsupport hv),
                dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hn (hts hm)) fun v hv => image_eq_zero_of_notMem_tsupport hv)]; ring)] at h1
        simpa [one_mul, zero_mul, sub_eq_add_neg] using h1)
    exact ⟨ρ, hρ, hρ_sub, g_sm, hg_cd, hg_ae, hdx_ae, hdy_ae, fun z hz => by simpa [one_mul, zero_mul] using hpt z hz⟩
  obtain ⟨u_sm, hu_cd, hu_ae⟩ := glue_smooth_of_local hΩo fun w hw => by
    obtain ⟨ρ, hρ, hρ_sub, g_sm, hg_cd, hg_ae, _, _, _⟩ := hball_sol w hw
    exact ⟨ρ / 2, by positivity, (Metric.ball_subset_ball (by linarith)).trans hρ_sub, g_sm, hg_cd.contDiffOn, hg_ae⟩
  let A₁_sm : ℂ → ℝ := dy u_sm
  let A₂_sm : ℂ → ℝ := fun z => -dx u_sm z
  have hdx_cd : ContDiffOn ℝ smTop (dx u_sm) Ω := fun z hz =>
    ((((hu_cd.contDiffAt (hΩo.mem_nhds hz)).fderiv_right (m := smTop)
      (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).clm_apply contDiffAt_const).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩo.mem_nhds hz) fun u hu =>
        dx_eq_fderiv ((hu_cd.differentiableOn smTop_ne_zero).differentiableAt (hΩo.mem_nhds hu)))).contDiffWithinAt
  have hdy_cd : ContDiffOn ℝ smTop (dy u_sm) Ω := fun z hz =>
    ((((hu_cd.contDiffAt (hΩo.mem_nhds hz)).fderiv_right (m := smTop)
      (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).clm_apply contDiffAt_const).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩo.mem_nhds hz) fun u hu =>
        dy_eq_fderiv ((hu_cd.differentiableOn smTop_ne_zero).differentiableAt (hΩo.mem_nhds hu)))).contDiffWithinAt
  have hlocal_all : ∀ w ∈ Ω, ∃ r > 0, Metric.ball w r ⊆ Ω ∧
      A₁_sm =ᵐ[volume.restrict (Metric.ball w r)] A₁_r ∧
      A₂_sm =ᵐ[volume.restrict (Metric.ball w r)] A₂_r ∧
      (∀ z ∈ Metric.ball w r, dx A₂_sm z - dy A₁_sm z = B z ∧ dx A₁_sm z + dy A₂_sm z = 0) := fun w hw => by
    obtain ⟨ρ, hρ, hρ_sub, g_sm, hg_cd, hg_ae, hdx_ae, hdy_ae, hpt⟩ := hball_sol w hw
    have hsub_half : Metric.ball w (ρ / 2) ⊆ Ω := (Metric.ball_subset_ball (by linarith)).trans hρ_sub
    have heq_on : ∀ z ∈ Metric.ball w (ρ / 2), u_sm z = g_sm z := by
      have hae : u_sm =ᵐ[volume.restrict (Metric.ball w (ρ / 2))] g_sm := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_half hu_ae, hg_ae] with z h1 h2
        exact h1.trans h2.symm
      exact Measure.eqOn_open_of_ae_eq hae
        Metric.isOpen_ball (hu_cd.continuousOn.mono hsub_half) hg_cd.continuous.continuousOn
    have hdx_eq : ∀ z ∈ Metric.ball w (ρ / 2), dx u_sm z = dx g_sm z := fun z hz => by
      have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
      have h0 : ∀ᶠ v : ℂ in nhds (z + (0 : ℝ)), u_sm v = g_sm v := by
        rw [Complex.ofReal_zero, add_zero]; exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) heq_on
      exact Filter.EventuallyEq.deriv_eq (hc.tendsto.eventually h0)
    have hdy_eq : ∀ z ∈ Metric.ball w (ρ / 2), dy u_sm z = dy g_sm z := fun z hz => by
      have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
      have h0 : ∀ᶠ v : ℂ in nhds (z + Complex.I * (0 : ℝ)), u_sm v = g_sm v := by
        rw [Complex.ofReal_zero, mul_zero, add_zero]; exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) heq_on
      exact Filter.EventuallyEq.deriv_eq (hc.tendsto.eventually h0)
    refine ⟨ρ / 2, by positivity, hsub_half, ?_, ?_, fun z hz => ?_⟩
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hdy_ae] with z hz hy
      dsimp [A₁_sm]; rw [hdy_eq z hz, hy]
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hdx_ae] with z hz hx
      dsimp [A₂_sm]; rw [hdx_eq z hz, hx, neg_neg]
    · have hdx2_eq : dx A₂_sm z = -dx (dx g_sm) z := by
        have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
        have h0 : ∀ᶠ v : ℂ in nhds (z + (0 : ℝ)), A₂_sm v = -dx g_sm v := by
          rw [Complex.ofReal_zero, add_zero]
          exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun v hv => by dsimp [A₂_sm]; rw [hdx_eq v hv]
        change deriv (fun t : ℝ => A₂_sm (z + (t : ℂ))) 0 = -deriv (fun t : ℝ => dx g_sm (z + (t : ℂ))) 0
        have heq0 : (fun t : ℝ => A₂_sm (z + (t : ℂ))) =ᶠ[nhds 0] fun t : ℝ => -dx g_sm (z + (t : ℂ)) :=
          hc.tendsto.eventually h0
        rw [heq0.deriv_eq, deriv.fun_neg]
      have hdy1_eq : dy A₁_sm z = dy (dy g_sm) z := by
        have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
        have h0 : ∀ᶠ v : ℂ in nhds (z + Complex.I * (0 : ℝ)), A₁_sm v = dy g_sm v := by
          rw [Complex.ofReal_zero, mul_zero, add_zero]
          exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hdy_eq
        exact Filter.EventuallyEq.deriv_eq (hc.tendsto.eventually h0)
      have hdx1_eq : dx A₁_sm z = dx (dy g_sm) z := by
        have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
        have h0 : ∀ᶠ v : ℂ in nhds (z + (0 : ℝ)), A₁_sm v = dy g_sm v := by
          rw [Complex.ofReal_zero, add_zero]
          exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hdy_eq
        exact Filter.EventuallyEq.deriv_eq (hc.tendsto.eventually h0)
      have hdy2_eq : dy A₂_sm z = -dy (dx g_sm) z := by
        have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 := by fun_prop
        have h0 : ∀ᶠ v : ℂ in nhds (z + Complex.I * (0 : ℝ)), A₂_sm v = -dx g_sm v := by
          rw [Complex.ofReal_zero, mul_zero, add_zero]
          exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun v hv => by dsimp [A₂_sm]; rw [hdx_eq v hv]
        change deriv (fun t : ℝ => A₂_sm (z + Complex.I * (t : ℂ))) 0 = -deriv (fun t : ℝ => dx g_sm (z + Complex.I * (t : ℂ))) 0
        have heq0 : (fun t : ℝ => A₂_sm (z + Complex.I * (t : ℂ))) =ᶠ[nhds 0] fun t : ℝ => -dx g_sm (z + Complex.I * (t : ℂ)) :=
          hc.tendsto.eventually h0
        rw [heq0.deriv_eq, deriv.fun_neg]
      have hcl : dx (dy g_sm) z = dy (dx g_sm) z := by
        have hsym2 := (hg_cd.of_le two_le_smTop).contDiffAt (x := z) |>.isSymmSndFDerivAt (by norm_num)
        have h1 : dx (dy g_sm) z = fderiv ℝ (fderiv ℝ g_sm) z 1 Complex.I := by
          rw [dx_eq_fderiv ((contDiff_dy hg_cd).differentiable smTop_ne_zero z)]
          have hev : dy g_sm = fun v => fderiv ℝ g_sm v Complex.I := funext fun v => dy_eq_fderiv (hg_cd.differentiable smTop_ne_zero v)
          rw [hev]
          have hdf := ((hg_cd.contDiffAt (x := z)).fderiv_right (m := smTop)
            (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).differentiableAt smTop_ne_zero
          have hc := ((ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp z hdf.hasFDerivAt).fderiv
          change fderiv ℝ (fun v => fderiv ℝ g_sm v Complex.I) z = _ at hc
          rw [hc]; rfl
        have h2 : dy (dx g_sm) z = fderiv ℝ (fderiv ℝ g_sm) z Complex.I 1 := by
          rw [dy_eq_fderiv ((contDiff_dx hg_cd).differentiable smTop_ne_zero z)]
          have hev : dx g_sm = fun v => fderiv ℝ g_sm v 1 := funext fun v => dx_eq_fderiv (hg_cd.differentiable smTop_ne_zero v)
          rw [hev]
          have hdf := ((hg_cd.contDiffAt (x := z)).fderiv_right (m := smTop)
            (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).differentiableAt smTop_ne_zero
          have hc := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp z hdf.hasFDerivAt).fderiv
          change fderiv ℝ (fun v => fderiv ℝ g_sm v 1) z = _ at hc
          rw [hc]; rfl
        rw [h1, h2]; exact hsym2.eq 1 Complex.I
      exact ⟨by rw [hdx2_eq, hdy1_eq]; linarith [hpt z hz], by rw [hdx1_eq, hdy2_eq, hcl]; ring⟩
  choose ρw hρw_pos hρw_sub hA1_b hA2_b hpt_b using fun w : Ω => hlocal_all w.1 w.2
  have hcov : Ω = ⋃ w : Ω, Metric.ball w.1 (ρw w) :=
    Set.Subset.antisymm (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hρw_pos ⟨z, hz⟩)⟩)
      (Set.iUnion_subset fun w => hρw_sub w)
  obtain ⟨T, hT_ct, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun w : Ω => Metric.ball w.1 (ρw w)) (fun _ => Metric.isOpen_ball)
  refine ⟨A₁_sm, A₂_sm, hdy_cd, hdx_cd.neg, ?_, ?_, fun z hz => hpt_b ⟨z, hz⟩ z (Metric.mem_ball_self (hρw_pos ⟨z, hz⟩))⟩
  · change ∀ᵐ z ∂volume.restrict Ω, A₁_sm z = A₁_r z
    rw [ae_iff, Measure.restrict_apply' hΩo.measurableSet]
    have hsub : {z | ¬ A₁_sm z = A₁_r z} ∩ Ω ⊆
        ⋃ w ∈ T, ({z | ¬ A₁_sm z = A₁_r z} ∩ Metric.ball w.1 (ρw w)) := fun z ⟨hne, hzΩ⟩ => by
      obtain ⟨w, hwT, hzw⟩ := Set.mem_iUnion₂.mp (by rw [hT_cov, ← hcov]; exact hzΩ)
      exact Set.mem_iUnion₂.mpr ⟨w, hwT, hne, hzw⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff hT_ct).mpr fun w _ => ?_)
    have h : ∀ᵐ z ∂volume.restrict (Metric.ball w.1 (ρw w)), A₁_sm z = A₁_r z := hA1_b w
    rwa [ae_iff, Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at h
  · change ∀ᵐ z ∂volume.restrict Ω, A₂_sm z = A₂_r z
    rw [ae_iff, Measure.restrict_apply' hΩo.measurableSet]
    have hsub : {z | ¬ A₂_sm z = A₂_r z} ∩ Ω ⊆
        ⋃ w ∈ T, ({z | ¬ A₂_sm z = A₂_r z} ∩ Metric.ball w.1 (ρw w)) := fun z ⟨hne, hzΩ⟩ => by
      obtain ⟨w, hwT, hzw⟩ := Set.mem_iUnion₂.mp (by rw [hT_cov, ← hcov]; exact hzΩ)
      exact Set.mem_iUnion₂.mpr ⟨w, hwT, hne, hzw⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff hT_ct).mpr fun w _ => ?_)
    have h : ∀ᵐ z ∂volume.restrict (Metric.ball w.1 (ρw w)), A₂_sm z = A₂_r z := hA2_b w
    rwa [ae_iff, Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at h

end IntReg
end GeoFreeBdy
