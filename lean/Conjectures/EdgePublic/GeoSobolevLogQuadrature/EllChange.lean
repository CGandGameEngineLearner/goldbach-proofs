import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllCross

noncomputable section
namespace GSQ
open MeasureTheory

lemma ellTranslate_int_iff (f : ℂ → ℝ) (c : ℂ) :
    Integrable (fun z => f (c+z)) ↔ Integrable f :=
  (measurePreserving_add_left volume c).integrable_comp_emb
    (MeasurableEquiv.addLeft c).measurableEmbedding

lemma ellUnit_int_iff (f : ℂ → ℝ) {o : ℂ} (ho : ‖o‖ = 1) :
    Integrable (fun z => f (o*z)) ↔ Integrable f :=
  MeasureTheory.integrable_comp (rotation ⟨o, show o ∈ Metric.sphere (0 : ℂ) 1 by simpa using ho⟩) f

lemma ellUnit_integral (f : ℂ → ℝ) {o : ℂ} (ho : ‖o‖ = 1) :
    (∫ z : ℂ, f (o*z)) = ∫ z : ℂ, f z :=
  MeasureTheory.integral_comp (rotation ⟨o, show o ∈ Metric.sphere (0 : ℂ) 1 by simpa using ho⟩) f

lemma ellCtr_int_iff (η p : ℂ) {W : ℝ} (hW : 0 < W) (f : ℂ → ℝ) :
    Integrable (fun v => f (ellCtr η W p v)) ↔ Integrable f := by
  simp only [ellCtr, ← Complex.real_smul]
  exact (integrable_comp_smul_iff volume (fun x => f (ellB η p+x)) hW.ne').trans
    (ellTranslate_int_iff f (ellB η p))

lemma ellCtr_integral (η p : ℂ) {W : ℝ} (hW : 0 < W) (f : ℂ → ℝ) :
    (∫ v : ℂ, f (ellCtr η W p v)) = (W^2)⁻¹ * ∫ z : ℂ, f z := by
  have hh := Measure.integral_comp_smul_of_nonneg volume (fun z => f (ellB η p+z)) W (hR := hW.le)
  rw [Complex.finrank_real_complex, smul_eq_mul, integral_add_left_eq_self] at hh
  simpa only [ellCtr, Complex.real_smul] using hh

lemma ellArg_int_iff {η h : ℂ} (he : ‖η‖ < 1) (hh : h ≠ 0) (a : ℝ) (f : ℂ → ℝ) :
    Integrable (fun v => f (ellArg η h a v)) ↔ Integrable f := by
  simp only [ellArg, add_comm _ (ellC * (ellShift η h a : ℂ))]
  exact (ellTranslate_int_iff (fun v => f (ellO η h * v)) _).trans
    (ellUnit_int_iff f (ellO_unit he hh))

lemma ellArg_integral {η h : ℂ} (he : ‖η‖ < 1) (hh : h ≠ 0) (a : ℝ) (f : ℂ → ℝ) :
    (∫ v : ℂ, f (ellArg η h a v)) = ∫ v : ℂ, f v := by
  simp only [ellArg, add_comm _ (ellC * (ellShift η h a : ℂ))]
  exact (integral_add_left_eq_self (fun v => f (ellO η h * v)) _).trans
    (ellUnit_integral f (ellO_unit he hh))

def ellEval (η u : ℂ) (ω : ℝ) (f : ℂ → ℝ) (v : ℂ) : ℝ :=
  f (u + ω * ellA η v)

def ellAvg (η : ℂ) (W T : ℝ) (f H : ℂ → ℝ) : ℝ :=
  (W ^ 2)⁻¹ * ∫ z : ℂ, f (ellA η z / T) * H (ellA η z)

def ellInt (η : ℂ) (T : ℝ) (f H : ℂ → ℝ) : Prop :=
  Integrable (fun z : ℂ => f (ellA η z / T) * H (ellA η z))

lemma ellPoint_div (η : ℂ) (W T : ℝ) (p v : ℂ) :
    ellPoint η W p v / T = p/T + ((W/T : ℝ) : ℂ) * ellA η v := by
  rw [ellPoint, Complex.ofReal_div]
  ring

lemma ellAvg_point {η : ℂ} {W : ℝ} (he : ‖η‖ < 1) (hW : 0 < W)
    (p : ℂ) (T : ℝ) (f H : ℂ → ℝ) :
    ellAvg η W T f H =
    ∫ v : ℂ, ellEval η (p/T) (W/T) f v * H (ellPoint η W p v) := by
  unfold ellAvg ellEval
  rw [← ellCtr_integral η p hW]
  simp only [ellA_ctr he, ellPoint_div]

lemma ellInt_point {η : ℂ} {W : ℝ} (he : ‖η‖ < 1) (hW : 0 < W)
    (p : ℂ) (T : ℝ) (f H : ℂ → ℝ) :
    ellInt η T f H ↔
      Integrable (fun v : ℂ => ellEval η (p/T) (W/T) f v * H (ellPoint η W p v)) := by
  unfold ellInt ellEval
  rw [← ellCtr_int_iff η p hW]
  simp only [ellA_ctr he, ellPoint_div]

lemma ellAvg_weight {η : ℂ} {W : ℝ} (he : ‖η‖ < 1) (hW : 0 < W)
    (p : ℂ) (T : ℝ) (f : ℂ → ℝ) :
    ellAvg η W T f (fun y => ellWeight η W y p) =
      ∫ v : ℂ, ellEval η (p/T) (W/T) f v * ellG v := by
  rw [ellAvg_point he hW p]
  simp only [ellWeight_point he hW]

def ellCrossBody (η h u : ℂ) (ω a : ℝ) (f : ℂ → ℝ) (F : ℝ → ℝ) (v : ℂ) : ℝ :=
  ellEval η u ω f (ellArg η h a v) * (ellGap (ellShift η h a) v * F (ellXform η h a v))

lemma ellCross_body {η h : ℂ} {W t : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (ht : 0 < t) (p : ℂ) (T : ℝ) (f : ℂ → ℝ) (F : ℝ → ℝ) :
    let H := fun y => ellOnly η W y p (p+t*h) * F (ellX η y p (p+t*h))
    let G := fun v => ellEval η (p/T) (W/T) f v * H (ellPoint η W p v)
    (fun v => G (ellArg η h (t/W) v)) =
      ellHalf.indicator (ellCrossBody η h (p/T) (W/T) (t/W) f F) := by
  intro H G
  ext v
  dsimp only [G, H]
  rw [ellCross_arg he hh hW ht]
  by_cases hv : v ∈ ellHalf
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, ellCrossBody]
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, mul_zero]

lemma ellAvg_cross {η h : ℂ} {W t : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (ht : 0 < t) (p : ℂ) (T : ℝ) (f : ℂ → ℝ) (F : ℝ → ℝ) :
    ellAvg η W T f (fun y => ellOnly η W y p (p+t*h) * F (ellX η y p (p+t*h))) =
      ∫ v in ellHalf, ellCrossBody η h (p/T) (W/T) (t/W) f F v := by
  rw [ellAvg_point he hW p, ← ellArg_integral he hh (t/W),
    ellCross_body he hh hW ht p T f F, integral_indicator ellHalf_measurable]

lemma ellInt_cross {η h : ℂ} {W t : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (ht : 0 < t) (p : ℂ) (T : ℝ) (f : ℂ → ℝ) (F : ℝ → ℝ) :
    ellInt η T f (fun y => ellOnly η W y p (p+t*h) * F (ellX η y p (p+t*h))) ↔
      IntegrableOn (ellCrossBody η h (p/T) (W/T) (t/W) f F) ellHalf := by
  rw [ellInt_point he hW p, ← ellArg_int_iff he hh (t/W),
    ellCross_body he hh hW ht p T f F, integrable_indicator_iff ellHalf_measurable]

end GSQ
