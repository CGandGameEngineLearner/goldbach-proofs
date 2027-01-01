import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllTotal

noncomputable section
namespace GSQ
open MeasureTheory Set

def ellMeasure : Measure (ℂ × ℝ) :=
  (volume : Measure ℂ).prod ((volume : Measure ℝ).restrict (Icc 0 1))

def ellTest (η : ℂ) (W T : ℝ) (f : ℂ → ℝ) (p q : ℂ) (z : ℂ × ℝ) : ℝ :=
  f (ellA η z.1 / T) * ellDelta η W (ellA η z.1) z.2 p q

lemma ellMap_meas {ι : Type*} [MeasurableSpace ι] (η : ℂ) (W : ℝ)
    {y p : ι → ℂ} {l : ι → ℝ} (hy : Measurable y) (hp : Measurable p) (hl : Measurable l) :
    Measurable (fun z => ellMap η W (y z) (l z) (p z)) := by
  have h := (ellWeight_continuous η W).measurable.comp (hy.prodMk hp)
  have hU := (ellU η).continuous_of_finiteDimensional.measurable
  exact Measurable.ite (measurableSet_lt hl h) (hy.add (hU.comp (hp.sub hy))) hp

lemma ellTest_meas {ι : Type*} [MeasurableSpace ι] (η : ℂ) (W T : ℝ)
    {f : ℂ → ℝ} (hf : Continuous f) {p q : ι → ℂ} {z : ι → ℂ × ℝ}
    (hp : Measurable p) (hq : Measurable q) (hz : Measurable z) :
    Measurable (fun x => ellTest η W T f (p x) (q x) (z x)) := by
  have hA := (ellA η).continuous_of_finiteDimensional.measurable.comp hz.fst
  have h1 := ellMap_meas η W hA hp hz.snd
  have h2 := ellMap_meas η W hA hq hz.snd
  exact (hf.measurable.comp (hA.div_const _)).mul
    ((hp.sub hq).norm.log.sub (h1.sub h2).norm.log)

lemma ellTest_abs_eq (η : ℂ) (W T : ℝ) (f : ℂ → ℝ) (p q z : ℂ) :
    (∫ l in Icc (0 : ℝ) 1, ‖ellTest η W T f p q (z,l)‖) =
      |f (ellA η z/T)| * ellAbsLayer η W (ellA η z) p q := by
  simp only [ellTest, Real.norm_eq_abs, abs_mul, integral_const_mul, ellDelta_abs_integral]

lemma ellTest_int {η : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (p q : ℂ) (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    Integrable (ellTest η W T f p q) ellMeasure := by
  have hm : Measurable (ellTest η W T f p q) :=
    ellTest_meas η W T hf measurable_const measurable_const measurable_id
  rw [ellMeasure, integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall (fun z => ?_), ?_⟩
  · exact (ellDelta_integrable η W (ellA η z) p q).const_mul (f (ellA η z / T))
  · simp only [ellTest_abs_eq]
    exact (ellInt_layer he hW p q T hf.abs).2

lemma ellTest_integral {η : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (p q : ℂ) (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    (W ^ 2)⁻¹ * (∫ z, ellTest η W T f p q z ∂ellMeasure) =
      (ellPair η W T f p q + ellPair η W T f q p) / 2 := by
  have hi := ellTest_int he hW p q T hf
  rw [ellMeasure, integral_prod _ hi]
  simp only [ellTest, integral_const_mul]
  exact ellAvg_delta he hW p q T hf

lemma ellTest_norm_integral {η : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (p q : ℂ) (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    (W ^ 2)⁻¹ * (∫ z, ‖ellTest η W T f p q z‖ ∂ellMeasure) =
      ellAvg η W T (fun u => |f u|) (fun y => ellAbsLayer η W y p q) := by
  have hi := (ellTest_int he hW p q T hf).norm
  rw [ellMeasure, integral_prod _ hi]
  simp only [ellTest_abs_eq, ellAvg]

end GSQ
