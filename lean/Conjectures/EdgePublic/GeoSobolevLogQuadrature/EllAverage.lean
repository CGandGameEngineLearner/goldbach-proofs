import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllNormal

noncomputable section
namespace GSQ
open MeasureTheory Set

lemma ellCross_j {η h : ℂ} {a : ℝ} (hs : |ellShift η h a| ≤ 64)
    (u : ℂ) (w : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    IntegrableOn (ellCrossBody η h u w a f (fun _ => 1)) ellHalf ∧
      (∫ v in ellHalf, ellCrossBody η h u w a f (fun _ => 1) v) =
      a * ellJMean η h u w a f := by
  have hc := ((ellProfile_cont η h u w a hf).mul (ellJ_cont η h a)).continuousOn
    (s := ellBox)
  have hrep (v : ℂ) (_ : v ∈ ellDisk) :
      ellCrossBody η h u w a f (fun _ => 1) v =
      a * (ellProfile η h u w a f (ellLift v) * ellJ η h a (ellLift v)) := by
    rw [ellCrossBody, mul_one, ellLift_J, mul_left_comm]
    rfl
  obtain ⟨hi, hv⟩ := ellCross_int_eq hs u w f (fun _ => 1) (continuousOn_const.mul hc) hrep
  simp only [Pi.mul_apply] at hv
  rw [integral_const_mul] at hv
  exact ⟨hi,hv⟩

lemma ellCross_d {η h : ℂ} {a : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hs : |ellShift η h a| ≤ 64) (u : ℂ) (w : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    IntegrableOn (ellCrossBody η h u w a f id) ellHalf ∧
      (∫ v in ellHalf, ellCrossBody η h u w a f id v) =
      a * Real.log a * ellJMean η h u w a f + a * ellDMean η h u w a f := by
  have hc := (ellProfile_cont η h u w a hf).continuousOn (s := ellBox)
  have hj := hc.mul (ellJ_cont η h a).continuousOn
  have hd := hc.mul (ellD_cont he hh a)
  have hrep (v : ℂ) (hv : v ∈ ellDisk) :
      ellCrossBody η h u w a f id v =
        a * Real.log a * (ellProfile η h u w a f (ellLift v) * ellJ η h a (ellLift v)) +
        a * (ellProfile η h u w a f (ellLift v) * ellD η h a (ellLift v)) := by
    rw [ellCrossBody, id_eq, ellLift_D η h a (ellHalf_ne hv.1)]
    change ellProfile η h u w a f (ellLift v) * _ = _
    ring
  obtain ⟨hi,hv⟩ := ellCross_int_eq hs u w f id
    ((continuousOn_const.mul hj).add (continuousOn_const.mul hd)) hrep
  simp only [Pi.add_apply, Pi.mul_apply] at hv
  rw [integral_add _ _, integral_const_mul, integral_const_mul] at hv
  · exact ⟨hi,hv⟩
  · exact (ellBox_int hj).const_mul (a * Real.log a)
  · exact (ellBox_int hd).const_mul a

lemma ellCross_abs {η h : ℂ} {a : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0) (ha : 0 < a)
    (hs : |ellShift η h a| ≤ 64) (u : ℂ) (w : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    IntegrableOn (ellCrossBody η h u w a f abs) ellHalf ∧
      (∫ v in ellHalf, ellCrossBody η h u w a f abs v) =
      ellCoef η h u w a f (fun z => |a * Real.log a * ellJ η h a z + a * ellD η h a z|) := by
  have hc := (ellProfile_cont η h u w a hf).continuousOn (s := ellBox)
  have hj := (ellJ_cont η h a).continuousOn (s := ellBox)
  have hd := ellD_cont he hh a
  have hrep (v : ℂ) (hv : v ∈ ellDisk) :
      ellCrossBody η h u w a f abs v =
        ellProfile η h u w a f (ellLift v) *
          |a * Real.log a * ellJ η h a (ellLift v) + a * ellD η h a (ellLift v)| := by
    have hv' : v.re < 0 := hv.1
    rw [ellCrossBody, ← ellLift_D η h a (ellHalf_ne hv.1), abs_mul,
      abs_of_nonneg (ellGap_nonneg (ellShift_pos he hh ha).le hv'.le)]
    rfl
  exact ellCross_int_eq hs u w f abs
    (hc.mul ((continuousOn_const.mul hj).add (continuousOn_const.mul hd)).abs) hrep

lemma ellOnly_mean {η h : ℂ} {W t : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (ht : 0 < t) (hs : |ellShift η h (t/W)| ≤ 64)
    (p : ℂ) (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    ellInt η T f (fun y => ellOnly η W y p (p+t*h)) ∧
      ellAvg η W T f (fun y => ellOnly η W y p (p+t*h)) =
      t/W * ellJMean η h (p/T) (W/T) (t/W) f := by
  have hx := ellCross_j hs (p/T) (W/T) hf
  have h1 := (ellInt_cross he hh hW ht p T f (fun _ => 1)).mpr hx.1
  have h2 := (ellAvg_cross he hh hW ht p T f (fun _ => 1)).trans hx.2
  simpa only [mul_one] using And.intro h1 h2

def ellCrossTerm (η : ℂ) (W : ℝ) (p q y : ℂ) : ℝ :=
  ellOnly η W y p q * ellX η y p q

lemma ellCross_mean {η h : ℂ} {W t : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (ht : 0 < t) (hs : |ellShift η h (t/W)| ≤ 64)
    (p : ℂ) (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    ellInt η T f (ellCrossTerm η W p (p+t*h)) ∧
      ellAvg η W T f (ellCrossTerm η W p (p+t*h)) =
      (t/W) * Real.log (t/W) * ellJMean η h (p/T) (W/T) (t/W) f +
      (t/W) * ellDMean η h (p/T) (W/T) (t/W) f := by
  have hx := ellCross_d he hh hs (p/T) (W/T) hf
  exact ⟨(ellInt_cross he hh hW ht p T f id).mpr hx.1,
    (ellAvg_cross he hh hW ht p T f id).trans hx.2⟩

end GSQ
