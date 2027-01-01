import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllFTC

noncomputable section
namespace GSQ
open MeasureTheory Set

abbrev EllVar := ℂ × ℂ × ℝ

def ellLift (v : ℂ) : EllVar := (v, ellDir v, ‖v‖ * Real.log ‖v‖)

def ellBox : Set EllVar :=
  Metric.closedBall (0 : ℂ) 100 ×ˢ Metric.sphere (0 : ℂ) 1 ×ˢ
    ((fun r : ℝ => r * Real.log r) '' Icc (0 : ℝ) 100)

def ellMass : Measure EllVar := Measure.map ellLift (volume.restrict ellDisk)

lemma ellLift_measurable : Measurable ellLift := by
  unfold ellLift ellDir
  fun_prop

lemma ellBox_compact : IsCompact ellBox :=
  (isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod
    (isCompact_Icc.image Real.continuous_mul_log))

lemma ellLift_mem {v : ℂ} (hv : v ∈ ellDisk) : ellLift v ∈ ellBox := by
  have hv0 : v ≠ 0 := by
    have h : v.re < 0 := hv.1
    rintro rfl
    simp at h
  have hb : v ∈ Metric.closedBall (0 : ℂ) 100 := hv.2
  exact ⟨hb, mem_sphere_zero_iff_norm.mpr (ellDir_unit hv0),
    ⟨‖v‖,⟨norm_nonneg _,mem_closedBall_zero_iff.mp hb⟩,rfl⟩⟩

lemma ellMass_restrict : ellMass.restrict ellBox = ellMass := by
  unfold ellMass
  have h : ellDisk ⊆ ellLift ⁻¹' ellBox := fun _ hv => ellLift_mem hv
  rw [Measure.restrict_map ellLift_measurable ellBox_compact.measurableSet,
    Measure.restrict_restrict' ellDisk_measurable, inter_eq_self_of_subset_right h]

lemma ellMass_ne_top : ellMass ellBox ≠ ⊤ := by
  rw [ellMass, Measure.map_apply ellLift_measurable ellBox_compact.measurableSet,
    Measure.restrict_apply (ellLift_measurable ellBox_compact.measurableSet)]
  exact (lt_of_le_of_lt (measure_mono inter_subset_right) (lt_top_iff_ne_top.mpr ellDisk_finite)).ne

lemma ellBox_int {g : EllVar → ℝ} (hg : ContinuousOn g ellBox) :
    IntegrableOn g ellBox ellMass :=
  hg.integrableOn_of_subset_isCompact ellBox_compact ellBox_compact.measurableSet
    Subset.rfl ellMass_ne_top

lemma ellLift_int {g : EllVar → ℝ} (hg : ContinuousOn g ellBox) :
    IntegrableOn (fun v => g (ellLift v)) ellDisk := by
  have h := ellBox_int hg
  rw [IntegrableOn, ellMass_restrict] at h
  exact (integrable_map_measure h.aestronglyMeasurable ellLift_measurable.aemeasurable).mp h

lemma ellLift_integral {g : EllVar → ℝ} (hg : ContinuousOn g ellBox) :
    (∫ v in ellDisk, g (ellLift v)) = ∫ z in ellBox, g z ∂ellMass := by
  have h := ellBox_int hg
  rw [IntegrableOn, ellMass_restrict] at h
  rw [ellMass_restrict]
  exact (integral_map ellLift_measurable.aemeasurable h.aestronglyMeasurable).symm

lemma ellLift_log {v : ℂ} (hv : v ≠ 0) :
    (ellLift v).2.2 * (ellLift v).2.1.re = v.re * Real.log ‖v‖ := by
  have h := congrArg Complex.re (ellDir_mul hv)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  change ‖v‖ * Real.log ‖v‖ * (ellDir v).re = _
  rw [mul_right_comm, h]

end GSQ
