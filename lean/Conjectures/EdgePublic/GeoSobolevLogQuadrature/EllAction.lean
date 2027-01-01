import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllLinear

noncomputable section
namespace GSQ
open MeasureTheory

def ellG (z : ℂ) : ℝ := Real.smoothTransition (2 - ‖z‖ ^ 2)

def ellWeight (η : ℂ) (W : ℝ) (y p : ℂ) : ℝ :=
  ellG (ellB η (p - y) / W)

def ellRot (η y p : ℂ) : ℂ := y + ellU η (p - y)

def ellMap (η : ℂ) (W : ℝ) (y : ℂ) (l : ℝ) (p : ℂ) : ℂ :=
  if l < ellWeight η W y p then ellRot η y p else p

def ellRev (η : ℂ) (W : ℝ) (y : ℂ) (l : ℝ) (p : ℂ) : ℂ :=
  if l < ellWeight η W y p then y - ellU η (p - y) else p

lemma ellG_nonneg (z : ℂ) : 0 ≤ ellG z := Real.smoothTransition.nonneg _

lemma ellG_le (z : ℂ) : ellG z ≤ 1 := Real.smoothTransition.le_one _

lemma ellG_neg (z : ℂ) : ellG (-z) = ellG z := by simp [ellG]

lemma ellG_zero {z : ℂ} (hz : 2 ≤ ‖z‖ ^ 2) : ellG z = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz)

lemma ellG_one {z : ℂ} (hz : ‖z‖ ≤ 1) : ellG z = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg z])

lemma ellG_continuous : Continuous ellG := by
  unfold ellG
  exact Real.smoothTransition.continuous.comp (by fun_prop)

lemma ellWeight_continuous (η : ℂ) (W : ℝ) :
    Continuous (fun z : ℂ × ℂ => ellWeight η W z.1 z.2) := by
  unfold ellWeight
  apply ellG_continuous.comp
  have := (ellB η).continuous_of_finiteDimensional
  fun_prop

lemma ellRot_continuous (η y : ℂ) : Continuous (ellRot η y) := by
  unfold ellRot
  have := (ellU η).continuous_of_finiteDimensional
  fun_prop

lemma ellRot_preserving {η : ℂ} (he : ‖η‖ < 1) (y : ℂ) :
    MeasurePreserving (ellRot η y) volume volume :=
  (measurePreserving_add_left volume y).comp
    ((ellU_preserving he).comp (measurePreserving_sub_right volume y))

lemma ellWeight_rot {η : ℂ} (he : ‖η‖ < 1) (W : ℝ) (y p : ℂ) :
    ellWeight η W y (ellRot η y p) = ellWeight η W y p := by
  simp only [ellWeight, ellRot, add_sub_cancel_left, ellBU he, ellG, norm_div, norm_mul,
    Complex.norm_I, one_mul]

lemma ellWeight_revRot {η : ℂ} (he : ‖η‖ < 1) (W : ℝ) (y p : ℂ) :
    ellWeight η W y (y - ellU η (p - y)) = ellWeight η W y p := by
  simp only [ellWeight, sub_right_comm y (ellU η (p - y)) y, sub_self, zero_sub,
    map_neg, ellBU he, ellG, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul]

lemma ellRev_map {η : ℂ} (he : ‖η‖ < 1) (W : ℝ) (y : ℂ) (l : ℝ) (p : ℂ) :
    ellRev η W y l (ellMap η W y l p) = p := by
  unfold ellMap ellRev
  split_ifs with h
  · simp only [ellRot, add_sub_cancel_left, ellU_sq he]
    abel
  · grind [ellWeight_rot]
  · grind

lemma ellMap_rev {η : ℂ} (he : ‖η‖ < 1) (W : ℝ) (y : ℂ) (l : ℝ) (p : ℂ) :
    ellMap η W y l (ellRev η W y l p) = p := by
  unfold ellMap ellRev
  by_cases h : l < ellWeight η W y p
  · rw [ite_eq_left h, ellWeight_revRot he, ite_eq_left h, ellRot, sub_right_comm y _ y,
      sub_self, zero_sub, map_neg, ellU_sq he]
    abel
  · rw [ite_eq_right h, ite_eq_right h]

lemma ellMap_bijective {η : ℂ} (he : ‖η‖ < 1) (W : ℝ) (y : ℂ) (l : ℝ) :
    Function.Bijective (ellMap η W y l) :=
  ⟨Function.LeftInverse.injective (ellRev_map he W y l),
    Function.RightInverse.surjective (ellMap_rev he W y l)⟩

lemma ellRegion_measurable (η : ℂ) (W : ℝ) (y : ℂ) (l : ℝ) :
    MeasurableSet {p : ℂ | l < ellWeight η W y p} :=
  measurableSet_lt measurable_const
    ((ellWeight_continuous η W).comp (continuous_const.prodMk continuous_id)).measurable

lemma ellMap_measurable (η : ℂ) (W : ℝ) (y : ℂ) (l : ℝ) :
    Measurable (ellMap η W y l) :=
  Measurable.ite (ellRegion_measurable η W y l) (ellRot_continuous η y).measurable
    measurable_id

lemma ellRev_measurable (η : ℂ) (W : ℝ) (y : ℂ) (l : ℝ) :
    Measurable (ellRev η W y l) := by
  refine Measurable.ite (ellRegion_measurable η W y l) ?_ measurable_id
  have := (ellU η).continuous_of_finiteDimensional
  exact (show Continuous (fun p => y - ellU η (p - y)) by fun_prop).measurable

lemma ellMap_preserving {η : ℂ} (he : ‖η‖ < 1) (W : ℝ) (y : ℂ) (l : ℝ) :
    MeasurePreserving (ellMap η W y l) volume volume := by
  let D := {p : ℂ | l < ellWeight η W y p}
  have hD : MeasurableSet D := ellRegion_measurable η W y l
  have hm := ellMap_measurable η W y l
  refine ⟨hm, ?_⟩
  ext s hs
  have h1 : (ellMap η W y l ⁻¹' s) ∩ D = ellRot η y ⁻¹' (s ∩ D) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, D, Set.mem_ofPred_eq, ellWeight_rot he,
      ellMap]
    split <;> simp_all only [and_true, and_false]
  have h2 : (ellMap η W y l ⁻¹' s) \ D = s \ D := by
    ext p
    simp only [Set.mem_sdiff, Set.mem_preimage, D, Set.mem_ofPred_eq, ellMap]
    split <;> simp_all only [not_true_eq_false, and_false]
  rw [Measure.map_apply hm hs, ← measure_inter_add_sdiff (ellMap η W y l ⁻¹' s) hD, h1, h2,
    (ellRot_preserving he y).measure_preimage (hs.inter hD).nullMeasurableSet,
    measure_inter_add_sdiff _ hD]

end GSQ
