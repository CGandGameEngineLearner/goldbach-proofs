import Conjectures.EdgePublic.TothConditionedGraphPathLimit.TVCylinder

noncomputable section
open TothPTL MeasureTheory GPath ProbabilityTheory
open scoped Classical
namespace GPathTV

variable {d r : ℕ}

def bridge (s : Scene d r) (R : RWData d) (j : J r) : Kernel s.I.Ω (Raw d r) :=
  ⟨rho s R j,Measure.measurable_of_measurable_coe _ (rho_meas s R j)⟩

instance bridge_markov (s : Scene d r) (R : RWData d) (j : J r) :
    IsMarkovKernel (bridge s R j) := ⟨rho_prob s R j⟩

def liftRaw (s : Scene d r) (j : J r) (z : s.I.Ω × Raw d r) : J r × Raw d r :=
  (j,z.2)

lemma lift_meas (s : Scene d r) (j : J r) : Measurable (liftRaw s j) :=
  measurable_const.prodMk measurable_snd

def ref (s : Scene d r) (R : RWData d) :=
  TothJBE.refMeasure s.I.μ (s.w R) (rho s R) (rho_meas s R)

lemma ref_finite (hd : 3 ≤ d) (s : Scene d r) (hv : s.Valid) (R : RWData d) :
    IsFiniteMeasure (ref s R) :=
  TothJBE.isFiniteMeasure_refMeasure s.I.μ (s.w R) (weight_nonneg s R)
    (weight_summable hd s hv R) (rho s R) (rho_prob s R) (rho_meas s R)

lemma ref_eq (s : Scene d r) (R : RWData d) :
    ref s R = Measure.sum fun j : J r =>
      ENNReal.ofReal (s.w R j) • (s.I.μ ⊗ₘ bridge s R j).map (liftRaw s j) := by
  ext B hB
  unfold ref TothJBE.refMeasure
  rw [Measure.ofMeasurable_apply _ hB,Measure.sum_apply _ hB]
  refine tsum_congr fun j => ?_
  rw [smul_apply,smul_eq_mul,Measure.map_apply (lift_meas s j) hB,
    Measure.compProd_apply (lift_meas s j hB)]
  rfl

lemma ref_int (hd : 3 ≤ d) (s : Scene d r) (hv : s.Valid) (R : RWData d)
    {F : J r → U d r → ℝ} (hF : ∀ j, Test (F j)) :
    (∫ z, test s F z ∂ref s R) =
      ∑' j, s.w R j * ∫ ω, s.value R j (F j) ω ∂s.I.μ := by
  have hfin := ref_finite hd s hv R
  have hi : Integrable (test s F) (ref s R) :=
    Integrable.of_bound (test_meas s hF).aestronglyMeasurable 1
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact (hF _).2.1 _)
  rw [ref_eq] at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr fun j => ?_
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (weight_nonneg s R j),
    integral_map (lift_meas s j).aemeasurable (test_meas s hF).aestronglyMeasurable]
  have hj : Integrable (fun z => test s F (liftRaw s j z)) (s.I.μ ⊗ₘ bridge s R j) :=
    Integrable.of_bound ((test_meas s hF).comp (lift_meas s j)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact (hF _).2.1 _)
  rw [Measure.integral_compProd hj]
  exact congrArg (fun v => s.w R j * v) (integral_rho s hv R hF j)

end GPathTV
end
