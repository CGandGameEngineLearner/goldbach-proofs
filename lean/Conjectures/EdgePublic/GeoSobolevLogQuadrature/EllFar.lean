import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllPair

noncomputable section
namespace GSQ
open MeasureTheory Set

def ellKick (η v : ℂ) : ℂ := ellA η ((1-Complex.I)*v)

def ellTail (η : ℂ) (W : ℝ) (e v : ℂ) : ℝ :=
  Real.log ‖e‖ - Real.log ‖e - W * ellKick η v‖

def ellFar (η : ℂ) (W T : ℝ) (f : ℂ → ℝ) (p q : ℂ) (F : ℝ → ℝ) : ℝ :=
  ∫ v in ellBall, ellEval η (p/T) (W/T) f v * (ellG v * F (ellTail η W (q-p) v))

lemma ellKick_le {η v : ℂ} (he : ‖η‖ ≤ 1/4) (hv : v ∈ ellBall) : ‖ellKick η v‖ ≤ 4 := by
  have h := norm_sub_le (1 : ℂ) Complex.I
  rw [norm_one, Complex.norm_I] at h
  have h0 := mem_closedBall_zero_iff.mp hv
  refine (ellA_norm_le he _).trans ?_
  rw [norm_mul]
  nlinarith [norm_nonneg v, norm_nonneg (1-Complex.I)]

lemma ellTail_ne {η v e : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (he' : 5*W ≤ ‖e‖) (hv : v ∈ ellBall) : e - W * ellKick η v ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW] at he'
  nlinarith [ellKick_le he hv]

lemma ellTail_cont {η e : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (he' : 5*W ≤ ‖e‖) :
    ContinuousOn (ellTail η W e) ellBall := by
  have := (ellA η).continuous_of_finiteDimensional
  apply continuousOn_const.sub
  refine ContinuousOn.log ?_ (fun _ hv => norm_ne_zero_iff.mpr (ellTail_ne he hW he' hv))
  unfold ellKick
  fun_prop

lemma ellFar_arg {η : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    {p q : ℂ} (hq : 5*W ≤ ‖q-p‖) (v : ℂ) (F : ℝ → ℝ) :
    let y := ellPoint η W p v
    ellOnly η W y p q * F (ellX η y p q) = ellG v * F (ellTail η W (q-p) v) := by
  intro y
  dsimp only [y]
  have he' : ‖η‖ < 1 := by linarith
  rw [ellOnly_weight he hW (by linarith : 4*W ≤ ‖q-p‖), ellWeight_point he' hW, ellX,
    ellRot_point he', norm_sub_rev (p + W * ellA η ((1-Complex.I)*v)) q, ← sub_sub, ellTail,
    ellKick]

lemma ellFar_cross {η : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    {p q : ℂ} (hq : 5*W ≤ ‖q-p‖) (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f)
    {F : ℝ → ℝ} (hF : Continuous F) :
    ellInt η T f (fun y => ellOnly η W y p q * F (ellX η y p q)) ∧
    ellAvg η W T f (fun y => ellOnly η W y p q * F (ellX η y p q)) = ellFar η W T f p q F := by
  have he' : ‖η‖ < 1 := by linarith
  have hcon := (ellEval_cont η (p/T) (W/T) hf).continuousOn.mul
    (ellG_continuous.continuousOn.mul (hF.comp_continuousOn (ellTail_cont he hW hq)))
  rw [ellInt_point he' hW p, ellAvg_point he' hW p]
  simp only [ellFar_arg he hW hq]
  constructor
  · refine (integrableOn_iff_integrable_of_support_subset (s := ellBall) ?_).mp
      (hcon.integrableOn_compact ellBall_compact)
    intro v hv
    by_contra hn
    apply hv
    simp only [ellG_outside hn, zero_mul, mul_zero]
  · symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    rw [ellG_outside hv, zero_mul, mul_zero]

lemma ellBoth_zero {η : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    {p q : ℂ} (hq : 4*W ≤ ‖q-p‖) (y : ℂ) : ellBoth η W y p q = 0 := by
  rw [ellBoth_sub_only, ellOnly_weight he hW hq, sub_self]

lemma ellPair_far {η : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    {p q : ℂ} (hq : 5*W ≤ ‖q-p‖) (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    ellPair η W T f p q = 2 * ellFar η W T f p q id := by
  have hX : ellAvg η W T f (ellCrossTerm η W p q) = ellFar η W T f p q id :=
    (ellFar_cross he hW hq T hf continuous_id).2
  rw [ellPair, hX]
  simp [ellBoth_zero he hW (by linarith : 4*W ≤ ‖q-p‖), ellAvg]

end GSQ
