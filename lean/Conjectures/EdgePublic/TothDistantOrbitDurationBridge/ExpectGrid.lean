import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.ExpectBase

noncomputable section
namespace DistantBridge.Grid

open MeasureTheory Filter Topology
open scoped Classical

variable {d : ℕ}

def far (σ : ℚ → ℚ) (η : ℝ) : Set (Paths d) :=
  {p | ∃ q : ℚ, ∃ i, η < |p q i - p (σ q) i|}

lemma far_open (σ : ℚ → ℚ) (η : ℝ) : IsOpen (far (d:=d) σ η) := by
  unfold far
  simp only [Set.ofPred_exists]
  exact isOpen_iUnion fun q => isOpen_iUnion fun i =>
    isOpen_lt continuous_const (by fun_prop)

lemma transfer {σ : ℚ → ℚ} {η : ℝ} (hη : 0 < η)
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

def observe (F : ℝ → W d → ℝ) (σ : ℚ → ℚ) (z : ℝ × Paths d) : ℝ :=
  eval F z.1 (z.2 ∘ σ)

lemma continuous_observe (F : ℝ → W d → ℝ)
    (hl : ∀ s t p q (u : ℝ), 0 ≤ u → (∀ i a k, |p i a k-q i a k| ≤ u) →
      |F s p-F t q| ≤ |s-t|+u)
    {σ : ℚ → ℚ} (hs : (Set.range σ).Finite) :
    Continuous (observe F σ) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : 0 < ε/2 := half_pos hε
  have ev : ∀ᶠ q : ℝ × Paths d in 𝓝 p, ∀ a ∈ Set.range σ, ∀ i,
      |Real.sqrt q.1 * q.2 a i - Real.sqrt p.1 * p.2 a i| < ε/2 := by
    refine (eventually_all_finite hs).2 fun a _ => eventually_all.mpr fun i => ?_
    have hc : Continuous (fun q : ℝ × Paths d => Real.sqrt q.1 * q.2 a i) := by fun_prop
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hc.tendsto p) _ hh
  have htime : ∀ᶠ q : ℝ × Paths d in 𝓝 p, |q.1-p.1| < ε/2 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (continuous_fst.tendsto p) _ hh
  filter_upwards [ev, htime] with q hq hqt
  rw [Real.dist_eq]
  unfold observe eval
  refine (hl q.1 p.1 _ _ (ε/2) hh.le ?_).trans_lt ?_
  · exact fun _ a i => (hq _ (Set.mem_range_self a.val) i).le
  linarith

lemma grid_tendsto (F : ℝ → W d → ℝ) (hf : ∀ t p, |F t p| ≤ 1)
    (hl : ∀ s t p q (u : ℝ), 0 ≤ u → (∀ i a k, |p i a k-q i a k| ≤ u) →
      |F s p-F t q| ≤ |s-t|+u)
    {σ : ℚ → ℚ} (hs : (Set.range σ).Finite)
    {t : ℕ → ℝ} {x : ℝ} (ht : Tendsto t atTop (𝓝 x))
    {P : ℕ → ProbabilityMeasure (Paths d)} {Q : ProbabilityMeasure (Paths d)}
    (hw : Tendsto P atTop (𝓝 Q)) :
    Tendsto (fun n => ∫ p, eval F (t n) (p ∘ σ) ∂(P n : Measure (Paths d))) atTop
      (𝓝 (∫ p, eval F x (p ∘ σ) ∂(Q : Measure (Paths d)))) := by
  have hδ : Tendsto (fun n => diracProba (t n)) atTop (𝓝 (diracProba x)) :=
    continuous_diracProba.continuousAt.tendsto.comp ht
  have hprod : Tendsto (fun n => (diracProba (t n)).prod (P n)) atTop
      (𝓝 ((diracProba x).prod Q)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hδ.prodMk_nhds hw)
  let test : BoundedContinuousFunction (ℝ × Paths d) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (observe F σ) (continuous_observe F hl hs)
      1 (fun z => by rw [Real.norm_eq_abs]; exact hf _ _)
  have eq (y : ℝ) (ν : ProbabilityMeasure (Paths d)) :
      (∫ z, test z ∂((diracProba y).prod ν : Measure (ℝ × Paths d))) =
        ∫ p, eval F y (p ∘ σ) ∂(ν : Measure (Paths d)) := by
    have hdir : ((diracProba y).prod ν : Measure (ℝ × Paths d)) =
        (ν : Measure (Paths d)).map (Prod.mk y) := Measure.dirac_prod y
    rw [hdir, integral_map_of_stronglyMeasurable measurable_prodMk_left
      test.continuous.stronglyMeasurable]
    rfl
  simpa only [eq] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod test

end DistantBridge.Grid
end
