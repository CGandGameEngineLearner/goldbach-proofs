import Conjectures.EdgePublic.TothConditionedGraphPathLimit.ProductScale
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.ProductLaw

noncomputable section
namespace GPath.PSteps

open MeasureTheory Filter Topology GPathBridge
open scoped Classical

variable {d r : ℕ}

def read (c : Fin r → ℝ) (σ : ℚ → ℚ) (p : Fin r → Paths d) : U d r :=
  fun i q k => c i * p i (σ q.val) k

def view (f : U d r → ℝ) (c : Fin r → ℝ) (σ : ℚ → ℚ)
    (μ : Fin r → ProbabilityMeasure (Paths d)) :=
  ∫ p, f (read c σ p) ∂(ProbabilityMeasure.pi (α:=fun _ => Paths d) μ : Measure (Fin r → Paths d))

lemma read_meas (c : Fin r → ℝ) (σ : ℚ → ℚ) :
    Measurable (read (d:=d) c σ) := by unfold read; fun_prop

lemma view_limit {f : U d r → ℝ} (hf : Test f)
    {c : ℕ → Fin r → ℝ} {a : Fin r → ℝ} (hc : Tendsto c atTop (𝓝 a))
    {P : ℕ → Fin r → ProbabilityMeasure (Paths d)} {L : Fin r → ProbabilityMeasure (Paths d)}
    (hp : ∀ i, Tendsto (fun n => P n i) atTop (𝓝 (L i)))
    {σ : ℚ → ℚ} (hs : (Set.range σ).Finite) :
    Tendsto (fun n => view f (c n) σ (P n)) atTop (𝓝 (view f a σ L)) := by
  let g : (Fin r → ℝ) × (Fin r → Paths d) → ℝ := fun w => f (read w.1 σ w.2)
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun w => Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hh : 0 < ε/2 := half_pos hε
    have h : ∀ᶠ v : (Fin r → ℝ) × (Fin r → Paths d) in 𝓝 w,
        ∀ i, ∀ t ∈ Set.range σ, ∀ k, |v.1 i * v.2 i t k - w.1 i * w.2 i t k| < ε/2 := by
      refine eventually_all.mpr fun i => (eventually_all_finite hs).mpr fun t _ =>
        eventually_all.mpr fun k => ?_
      have cont : Continuous (fun v : (Fin r → ℝ) × (Fin r → Paths d) =>
        v.1 i * v.2 i t k) := by fun_prop
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (cont.tendsto w) _ hh
    filter_upwards [h] with v hv
    rw [Real.dist_eq]
    exact (hf.2.2 (read v.1 σ v.2) (read w.1 σ w.2) _ hh.le
      (fun i t k => (hv i _ (Set.mem_range_self t.val) k).le)).trans_lt (half_lt_self hε)
  have hc' : Tendsto (fun n => diracProba (c n)) atTop (𝓝 (diracProba a)) :=
    continuous_diracProba.continuousAt.tendsto.comp hc
  let mul := fun μ : Fin r → ProbabilityMeasure (Paths d) =>
    ProbabilityMeasure.pi (α:=fun _ => Paths d) μ
  have hp' : Tendsto (fun n => mul (P n)) atTop (𝓝 (mul L)) :=
    (ProbabilityMeasure.continuous_pi (α:=fun _ : Fin r => Paths d)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hp)
  have hprod : Tendsto (fun n => (diracProba (c n)).prod (mul (P n))) atTop
      (𝓝 ((diracProba a).prod (mul L))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hc'.prodMk_nhds hp')
  let test := BoundedContinuousFunction.ofNormedAddCommGroup g hg 1
    (fun z => by rw [Real.norm_eq_abs]; exact hf.2.1 _)
  have eq (x : Fin r → ℝ) (μ : Fin r → ProbabilityMeasure (Paths d)) :
      (∫ z, test z ∂((diracProba x).prod (mul μ) : Measure ((Fin r → ℝ) × (Fin r → Paths d)))) =
        view f x σ μ := by
    rw [show ((diracProba x).prod (mul μ) : Measure ((Fin r → ℝ) × (Fin r → Paths d))) =
      (mul μ : Measure (Fin r → Paths d)).map (Prod.mk x) from Measure.dirac_prod x,
      integral_map_of_stronglyMeasurable measurable_prodMk_left test.continuous.stronglyMeasurable]
    rfl
  simpa only [eq] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod test

lemma close_test {Ω : Type} [MeasurableSpace Ω] (μ : Fin r → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] {f : U d r → ℝ} (hf : Test f)
    {x y : (Fin r → Ω) → U d r} (hX : Measurable x) (hY : Measurable y)
    {B : Fin r → Set Ω} (hB : ∀ i, MeasurableSet (B i)) {a η : ℝ} (ha : 0 ≤ a)
    (hη : ∀ i, (μ i).real (B i) ≤ η)
    (h : ∀ᵐ w ∂Measure.pi μ, ∀ i, w i ∉ B i → ∀ t k, |x w i t k - y w i t k| ≤ a) :
    |(∫ w, f (x w) ∂Measure.pi μ) - (∫ w, f (y w) ∂Measure.pi μ)| ≤
      a + (r:ℝ)*η*2 := by
  let D : Set (Fin r → Ω) := ⋃ i, Function.eval i ⁻¹' B i
  have hD : MeasurableSet D := MeasurableSet.iUnion fun i => measurable_pi_apply i (hB i)
  have hd : (Measure.pi μ).real D ≤ (r:ℝ)*η := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have ht (i : Fin r) : (Measure.pi μ).real (Function.eval i ⁻¹' B i) ≤ η := by
      rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply i) (hB i),
        (measurePreserving_eval μ i).map_eq]
      exact hη i
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ht i)
  have integr {u : (Fin r → Ω) → U d r} (hu : Measurable u) :
      Integrable (fun w => f (u w)) (Measure.pi μ) :=
    Integrable.of_bound (hf.1.comp hu).aestronglyMeasurable 1
      (ae_of_all _ fun w => by simpa using hf.2.1 (u w))
  have hG := (integrable_const (μ:=Measure.pi μ) (2:ℝ)).indicator hD
  rw [← integral_sub (integr hX) (integr hY), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae ((integr hX).sub (integr hY)).norm
      ((integrable_const a).add hG) ?_).trans ?_)
  · filter_upwards [h] with w hw
    simp only [Real.norm_eq_abs,Pi.add_apply]
    by_cases hmem : w ∈ D
    · rw [Set.indicator_of_mem hmem]
      exact (abs_sub _ _).trans (by linarith [hf.2.1 (x w),hf.2.1 (y w)])
    rw [Set.indicator_of_notMem hmem, add_zero]
    exact hf.2.2 _ _ a ha (fun i => hw i (fun hi => hmem (Set.mem_iUnion.mpr ⟨i,hi⟩)))
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hG,integral_const,probReal_univ, one_smul,
      integral_indicator_const _ hD, smul_eq_mul]
    linarith

end GPath.PSteps
end
