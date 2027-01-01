import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllAverage

noncomputable section
namespace GSQ
open MeasureTheory Set

def ellBall : Set ℂ := Metric.closedBall (0 : ℂ) (3/2)

def ellMassG : ℝ := ∫ v in ellBall, ellG v

def ellMain (η u : ℂ) (w : ℝ) (f : ℂ → ℝ) : ℝ :=
  ∫ v in ellBall, ellEval η u w f v * ellG v

def ellPair (η : ℂ) (W T : ℝ) (f : ℂ → ℝ) (p q : ℂ) : ℝ :=
  ellAvg η W T f (fun y => ellBoth η W y p q) * ellL η (q-p) +
    2 * ellAvg η W T f (ellCrossTerm η W p q)

def ellNear (η h u : ℂ) (w a : ℝ) (f : ℂ → ℝ) : ℝ :=
  (ellMain η u w f - a * ellJMean η h u w a f) * ellL η h +
  2 * (a * Real.log a * ellJMean η h u w a f + a * ellDMean η h u w a f)

lemma ellBall_compact : IsCompact ellBall := isCompact_closedBall _ _

lemma ellG_outside {v : ℂ} (hv : v ∉ ellBall) : ellG v = 0 := by
  by_contra h
  exact hv (mem_closedBall_zero_iff.mpr (ellG_norm_lt h).le)

lemma ellG_support : Function.support ellG ⊆ ellBall :=
  fun _ hv => mem_closedBall_zero_iff.mpr (ellG_norm_lt hv).le

lemma ellMassG_pos : 0 < ellMassG := by
  have hi := (integrableOn_iff_integrable_of_support_subset ellG_support).mp
    (ellG_continuous.continuousOn.integrableOn_compact ellBall_compact (μ := volume))
  rw [ellMassG, setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ h => ellG_outside h)]
  exact integral_pos_of_integrable_nonneg_ne_zero ellG_continuous hi ellG_nonneg
    (show ellG 0 ≠ 0 by rw [ellG_one (by simp)]; norm_num)

lemma ellEval_cont (η u : ℂ) (w : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    Continuous (ellEval η u w f) := by
  have := (ellA η).continuous_of_finiteDimensional
  unfold ellEval
  fun_prop

lemma ellInt_weight {η : ℂ} {W : ℝ} (he : ‖η‖ < 1) (hW : 0 < W)
    (p : ℂ) (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    ellInt η T f (fun y => ellWeight η W y p) := by
  rw [ellInt_point he hW p]
  simp only [ellWeight_point he hW]
  refine (integrableOn_iff_integrable_of_support_subset (s := ellBall) ?_).mp
    (((ellEval_cont η (p/T) (W/T) hf).mul ellG_continuous).continuousOn.integrableOn_compact
      ellBall_compact)
  intro v hv
  exact ellG_support (right_ne_zero_of_mul hv)

lemma ellInt_add {η : ℂ} {T : ℝ} {f g k : ℂ → ℝ}
    (hg : ellInt η T f g) (hk : ellInt η T f k) :
    ellInt η T f (fun y => g y + k y) := by
  simp only [ellInt, mul_add]
  exact Integrable.fun_add hg hk

lemma ellInt_sub {η : ℂ} {T : ℝ} {f g k : ℂ → ℝ}
    (hg : ellInt η T f g) (hk : ellInt η T f k) :
    ellInt η T f (fun y => g y - k y) := by
  simp only [ellInt, mul_sub]
  exact Integrable.sub hg hk

lemma ellInt_mul_const {η : ℂ} {T : ℝ} {f g : ℂ → ℝ}
    (hg : ellInt η T f g) (c : ℝ) :
    ellInt η T f (fun y => g y * c) := by
  simp only [ellInt, ← mul_assoc]
  exact Integrable.mul_const hg c

lemma ellAvg_add {η : ℂ} (W : ℝ) {T : ℝ} {f g k : ℂ → ℝ}
    (hg : ellInt η T f g) (hk : ellInt η T f k) :
    ellAvg η W T f (fun y => g y + k y) = ellAvg η W T f g + ellAvg η W T f k := by
  simp only [ellAvg, mul_add]
  rw [integral_add hg hk, mul_add]

lemma ellAvg_sub {η : ℂ} (W : ℝ) {T : ℝ} {f g k : ℂ → ℝ}
    (hg : ellInt η T f g) (hk : ellInt η T f k) :
    ellAvg η W T f (fun y => g y - k y) = ellAvg η W T f g - ellAvg η W T f k := by
  simp only [ellAvg, mul_sub]
  rw [integral_sub hg hk, mul_sub]

lemma ellAvg_mul_const (η : ℂ) (W T : ℝ) (f g : ℂ → ℝ) (c : ℝ) :
    ellAvg η W T f (fun y => g y * c) = ellAvg η W T f g * c := by
  simp only [ellAvg, ← mul_assoc, integral_mul_const]

lemma ellBoth_mean {η h : ℂ} {W t : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (ht : 0 < t) (hs : |ellShift η h (t/W)| ≤ 64)
    (p : ℂ) (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    ellInt η T f (fun y => ellBoth η W y p (p+t*h)) ∧
    ellAvg η W T f (fun y => ellBoth η W y p (p+t*h)) =
      ellMain η (p/T) (W/T) f - t/W * ellJMean η h (p/T) (W/T) (t/W) f := by
  obtain ⟨hi,ha⟩ := ellOnly_mean he hh hW ht hs p T hf
  have hw := ellInt_weight he hW p T hf
  simp only [ellBoth_sub_only]
  refine ⟨ellInt_sub hw hi, ?_⟩
  rw [ellAvg_sub W hw hi, ha, ellAvg_weight he hW, ellMain,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro v hv
  rw [ellG_outside hv, mul_zero]

lemma ellPair_near {η h : ℂ} {W t : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (ht : 0 < t) (hs : |ellShift η h (t/W)| ≤ 64)
    (p : ℂ) (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    ellPair η W T f p (p+t*h) = ellNear η h (p/T) (W/T) (t/W) f := by
  rw [ellPair, (ellBoth_mean he hh hW ht hs p T hf).2, (ellCross_mean he hh hW ht hs p T hf).2, add_sub_cancel_left,
    ellL_scale ht he hh, ellNear]

end GSQ
