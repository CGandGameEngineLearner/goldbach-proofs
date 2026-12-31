import Conjectures.EdgePublic.TothConditionedGraphPathLimit.ProductWeak

noncomputable section
namespace GPath.PSteps

open MeasureTheory Filter Topology GPathBridge GPathBridge.RW TothPTL
open GPathHeat hiding Paths
open scoped Classical

variable {d r : ℕ}

lemma view_map {Ω : Type} [MeasurableSpace Ω] (μ : Fin r → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] {f : U d r → ℝ} (hf : Test f)
    (c : Fin r → ℝ) (σ : ℚ → ℚ) (P : Fin r → ProbabilityMeasure (Paths d))
    (p : Fin r → Ω → Paths d) (hp : ∀ i, Measurable (p i))
    (hP : ∀ i, (P i : Measure (Paths d)) = (μ i).map (p i)) :
    view f c σ P = ∫ w, f (read c σ (fun i => p i (w i))) ∂Measure.pi μ := by
  have hm : Measurable (fun w : Fin r → Ω => fun i => p i (w i)) :=
    measurable_pi_iff.mpr fun i => (hp i).comp (measurable_pi_apply i)
  rw [view,ProbabilityMeasure.toMeasure_pi,funext hP,← Measure.pi_map_pi (f:=p)
    (fun i => (hp i).aemeasurable)]
  exact integral_map_of_stronglyMeasurable hm
    (hf.1.comp (read_meas c σ)).stronglyMeasurable

def far (m : ℕ) (η : ℝ) : Set (Paths d) :=
  {p | ∃ q : Q, ∃ k, η < |p q.val k - p (snap 1 m q.val) k|}

lemma far_open (m : ℕ) (η : ℝ) : IsOpen (far (d:=d) m η) := by
  unfold far
  simp only [Set.ofPred_exists]
  exact isOpen_iUnion fun q => isOpen_iUnion fun i =>
    isOpen_lt continuous_const (by fun_prop)

lemma far_limit {σ : ℕ} {η : ℝ} (hη : 0 < η)
    {P : ProbabilityMeasure (Paths d)} {Pn : ℕ → ProbabilityMeasure (Paths d)}
    (hP : Tendsto Pn atTop (𝓝 P))
    (h : ∀ᶠ i in atTop, (Pn i : Measure (Paths d)).real (far σ η) ≤ η) :
    (P : Measure (Paths d)).real (far σ η) ≤ η := by
  have he : ∀ᶠ i in atTop, (Pn i : Measure (Paths d)) (far σ η) ≤ ENNReal.ofReal η := by
    filter_upwards [h] with i hi
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le).2 hi
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le).1
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP (far_open σ η)).trans ?_
  simpa using (liminf_le_liminf he)

lemma pin_far (R : RWData d) (b : ℝ) (z : Lat d) (m : ℕ) (η : ℝ) :
    (pinned R b z : Measure (Paths d)).real (far m η) =
    (Multi.cond R b z).real (Multi.bad R b (fun q => (q.val:ℝ)*b) m η) := by
  rw [measureReal_def, pinned, ProbabilityMeasure.map_apply' _
    (meas_clamped_path R.hN_meas _ _).aemeasurable (far_open m η).measurableSet]
  refine congrArg (fun E => (Multi.cond R b z).real E) ?_
  ext ξ
  simp only [Set.mem_preimage,far, Multi.bad, Multi.missed, Set.mem_ofPred_eq,
    clamped, Multi.clip_Q, Multi.coord, path]

def limitRows (κ : Measure (W d)) [IsProbabilityMeasure κ] (z : Fin r → Y d) (j : J r)
    (i : Fin r) := driftLaw κ (vel z j i)

lemma expected_eq {κ : Measure (W d)} [IsProbabilityMeasure κ] (z : Fin r → Y d)
    (j : J r) {f : U d r → ℝ} (hf : Test f) :
    expected (Multi.joint r κ) z j f = view f (amp j) id (limitRows κ z j) := by
  let p := fun i => fun w : W d => clamped 1 (drift (vel z j i) w)
  have hm (i) : Measurable (p i) := measurable_pi_iff.mpr fun _ => drift_meas _ _
  have htest : Measurable (fun w : U d r =>
      f (fun i t k => (t.val:ℝ)*z i k + Real.sqrt ((j i:ℝ)+1)*w i t k)) := by
    exact hf.1.comp (show Measurable (fun w : U d r => fun i (t : Q) k =>
      (t.val:ℝ)*z i k + Real.sqrt ((j i:ℝ)+1)*w i t k) by fun_prop)
  rw [view_map (fun _ => κ) hf (amp j) id _ p hm (fun _ => rfl), expected,
    Multi.joint, integral_map_of_stronglyMeasurable Multi.take_meas htest.stronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun w => congrArg f ?_)
  funext i t k
  have he : (⟨min 1 (max 0 (t.val / (1:ℕ))), le_min zero_le_one (le_max_left _ _),
      min_le_left _ _⟩ : Q) = t := by
    apply Subtype.ext
    simp only [Nat.cast_one, div_one, max_eq_right t.property.1, min_eq_right t.property.2]
  simp only [read,p,id_eq,clamped,Multi.clip_Q,drift,rescale,he,vel,amp,Multi.take]
  simp only [Nat.cast_one,Real.sqrt_one,one_mul]
  field_simp

lemma expected_bound {κ : Measure (W d)} [IsProbabilityMeasure κ] (z : Fin r → Y d)
    (j : J r) {f : U d r → ℝ} (hf : Test f)
    {m : ℕ} {η C : ℝ} (he : 0 < η) (hc : 0 < C) (hC : ∀ i, |amp j i| ≤ C)
    (hp : ∀ i, (limitRows κ z j i : Measure (Paths d)).real (far m η) ≤ η) :
    |expected (Multi.joint r κ) z j f - view f (amp j) (snap 1 m) (limitRows κ z j)| ≤
      C*η + (r:ℝ)*η*2 := by
  rw [expected_eq z j hf]
  refine close_test (fun i => (limitRows κ z j i : Measure (Paths d))) hf
    (read_meas (amp j) id) (read_meas (amp j) (snap 1 m))
    (B:=fun _ => far m η) (fun _ => (far_open _ _).measurableSet) (by positivity) hp ?_
  filter_upwards with w i hi t k
  simp only [read,id_eq,← mul_sub,abs_mul]
  exact mul_le_mul (hC i) (le_of_not_gt (fun h => hi ⟨t,k,h⟩)) (abs_nonneg _) hc.le

end GPath.PSteps
end
