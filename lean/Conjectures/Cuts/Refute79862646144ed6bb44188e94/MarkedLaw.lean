import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Separation.PerfectlyNormal
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weak limits of marked subprobabilities

The base space is Polish and the space of marks is compact and metrizable.
A common finite upper bound on the base marginals gives tightness and
persists in weak limits. It also controls the error of approximating an
integrable continuous-function-valued test by bounded continuous tests.
The measures here retain their original masses throughout.
-/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Peres.MarkedLaw

variable {B K : Type*} [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace K] [PolishSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {π : Measure B} [IsFiniteMeasure π]
  {ν : ℕ → FiniteMeasure (B × K)} {μ : FiniteMeasure (B × K)}

section Compactness

/-- The mass and the normalized law give countably generated neighbourhoods
away from zero. At zero, controlling the mass suffices. -/
private theorem finiteMeasure_firstCountable (E : Type*) [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] : FirstCountableTopology (FiniteMeasure E) := by
  constructor
  intro ρ
  by_cases hρ : ρ = 0
  · subst ρ
    have hz : 𝓝 (0 : FiniteMeasure E) = comap FiniteMeasure.mass (𝓝 0) := by
      refine eq_of_forall_le_iff fun F => ?_
      rw [← tendsto_iff_comap]
      constructor
      · intro h
        exact (FiniteMeasure.continuous_mass.tendsto 0).mono_left h
      · intro h
        exact (tendsto_id'.mp (FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (μs := id) h))
    rw [hz]
    infer_instance
  have : Nonempty E := by
    by_contra h
    apply hρ
    apply ρ.mass_zero_iff.mp
    rw [FiniteMeasure.mass, univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)]
    simp [FiniteMeasure.coeFn_def]
  have he : 𝓝 ρ = comap FiniteMeasure.normalize (𝓝 ρ.normalize) ⊓
      comap FiniteMeasure.mass (𝓝 ρ.mass) := by
    refine eq_of_forall_le_iff fun F => ?_
    rw [le_inf_iff, ← tendsto_iff_comap, ← tendsto_iff_comap]
    exact (tendsto_id').symm.trans <|
      (FiniteMeasure.tendsto_normalize_iff_tendsto (F := F) (μs := id) hρ).symm
  rw [he]
  infer_instance

/-- Prokhorov compactness for the unnormalized measures. The compact sets
are cylinders, with the entire mark space in the second coordinate. -/
theorem weak_subsequence
    (hdom : ∀ n, (ν n : Measure (B × K)).map Prod.fst ≤ π) :
    ∃ μ : FiniteMeasure (B × K), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (ν ∘ φ) atTop (𝓝 μ) := by
  have := finiteMeasure_firstCountable (B × K)
  obtain ⟨u, -, hu, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  have hbase (j : ℕ) : ∃ A : Set B, IsCompact A ∧ π Aᶜ ≤ u j := by
    obtain ⟨A, hA, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := π)) (u j) (ENNReal.coe_pos.mpr (hu j))
    exact ⟨A, hA, h π (mem_singleton π)⟩
  choose A hA hsmall using hbase
  have hc := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
    (π univ).toNNReal ht (fun j => (hA j).prod (isCompact_univ (X := K))) (.inl inferInstance)
  have hin (n : ℕ) : (ν n).mass ≤ (π univ).toNNReal ∧
      ∀ j, (ν n) (A j ×ˢ (univ : Set K))ᶜ ≤ u j := by
    constructor
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass,
        ENNReal.coe_toNNReal (measure_ne_top π _)]
      have h := Measure.le_iff'.mp (hdom n) univ
      rwa [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
    · intro j
      rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      have h := (Measure.le_iff'.mp (hdom n) (A j)ᶜ).trans (hsmall j)
      rw [Measure.map_apply measurable_fst (hA j).isClosed.measurableSet.compl] at h
      refine le_trans (measure_mono ?_) h
      exact fun x hx hmem => hx ⟨hmem, mem_univ _⟩
  obtain ⟨μ, -, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := ν) hin
  exact ⟨μ, φ, hφ, hlim⟩

omit [CompactSpace K]

/-- The weak limit still has base marginal dominated by the reference law. -/
theorem dominated_limit
    (hdom : ∀ n, (ν n : Measure (B × K)).map Prod.fst ≤ π)
    (hlim : Tendsto ν atTop (𝓝 μ)) : (μ : Measure (B × K)).map Prod.fst ≤ π := by
  have hm := FiniteMeasure.tendsto_map_of_tendsto_of_continuous ν μ hlim continuous_fst
  refine Measure.le_iff'.mpr fun s => ?_
  rw [s.measure_eq_iInf_isOpen π]
  refine le_iInf₂ fun U hsub => le_iInf fun hU => (measure_mono hsub).trans ?_
  have hbound : ∀ᶠ n in atTop, (ν n).map Prod.fst U ≤ (π U).toNNReal := by
    refine Eventually.of_forall fun n => ?_
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ENNReal.coe_toNNReal (measure_ne_top π _)]
    exact Measure.le_iff'.mp (hdom n) U
  have h := ENNReal.coe_le_coe.mpr (FiniteMeasure.apply_le_of_tendsto_of_isOpen hm hU hbound)
  rwa [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, FiniteMeasure.toMeasure_map,
    ENNReal.coe_toNNReal (measure_ne_top π _)] at h

/-- A closed event retains the original sequence's lower limit of masses. -/
theorem liminf_closed_le {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (ν ∘ φ) atTop (𝓝 μ)) {F : Set (B × K)} (hF : IsClosed F) :
    liminf (fun n => (ν n : Measure (B × K)) F) atTop ≤ (μ : Measure (B × K)) F := by
  let m := fun n => (ν n : Measure (B × K)) F
  calc
    liminf m atTop ≤ liminf (m ∘ φ) atTop := by
      rw [liminf_comp]
      exact liminf_le_liminf_of_le hφ.tendsto_atTop
    _ ≤ limsup (m ∘ φ) atTop := liminf_le_limsup
    _ ≤ (μ : Measure (B × K)) F :=
      FiniteMeasure.limsup_measure_closed_le_of_tendsto hlim hF

end Compactness

section Tests

variable {η : Measure (B × K)} {f g : B → C(K, ℝ)}

section UniformBounds

omit [TopologicalSpace B] [PolishSpace B] [BorelSpace B] [IsFiniteMeasure π]

/-- Evaluating a Bochner integrable test at the sampled mark is integrable.
The mark is allowed to depend on the entire base sample. -/
theorem integrable_eval (hdom : η.map Prod.fst ≤ π) (hf : Integrable f π) :
    Integrable (fun z : B × K => f z.1 z.2) η := by
  have hfm := (hf.mono_measure hdom).comp_measurable measurable_fst
  refine hfm.mono ?_ (ae_of_all η fun z => (f z.1).norm_coe_le_norm z.2)
  have hpair := hfm.aestronglyMeasurable.prodMk
    (measurable_snd.aestronglyMeasurable (μ := η))
  exact (continuous_eval (F := C(K, ℝ))).comp_aestronglyMeasurable hpair

/-- The same base integral bounds every dominated marked law. -/
theorem norm_integral_eval_le (hdom : η.map Prod.fst ≤ π) (hf : Integrable f π) :
    ‖∫ z, f z.1 z.2 ∂η‖ ≤ ∫ x, ‖f x‖ ∂π := by
  have hfm := hf.norm.mono_measure hdom
  calc
    ‖∫ z, f z.1 z.2 ∂η‖ ≤ ∫ z, ‖f z.1 z.2‖ ∂η := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖f z.1‖ ∂η :=
      integral_mono (integrable_eval hdom hf).norm (hfm.comp_measurable measurable_fst)
        (fun z => (f z.1).norm_coe_le_norm z.2)
    _ = ∫ x, ‖f x‖ ∂η.map Prod.fst :=
      (integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable).symm
    _ ≤ ∫ x, ‖f x‖ ∂π :=
      integral_mono_measure hdom (ae_of_all π fun _ => norm_nonneg _) hf.norm

/-- Uniform control of the approximation error in the sup norm on the marks. -/
theorem dist_integral_eval_le (hdom : η.map Prod.fst ≤ π)
    (hf : Integrable f π) (hg : Integrable g π) :
    dist (∫ z, f z.1 z.2 ∂η) (∫ z, g z.1 z.2 ∂η) ≤ ∫ x, ‖f x - g x‖ ∂π := by
  rw [dist_eq_norm, ← integral_sub (integrable_eval hdom hf) (integrable_eval hdom hg)]
  simpa only [Pi.sub_apply, ContinuousMap.sub_apply] using norm_integral_eval_le hdom (hf.sub hg)

end UniformBounds

/-- A bounded continuous map into continuous functions on the compact mark
space evaluates to a bounded continuous function on the product. -/
def boundedEval (g : B →ᵇ C(K, ℝ)) : (B × K) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => g z.1 z.2)
    ((g.continuous.comp continuous_fst).eval continuous_snd) ‖g‖
    (fun z => ((g z.1).norm_coe_le_norm z.2).trans (g.norm_coe_le_norm z.1))

/-- Weak convergence extends to all integrable continuous-function-valued
tests. The approximants need only be chosen once for each error tolerance. -/
theorem tendsto_integral_eval
    (hdom : ∀ n, (ν n : Measure (B × K)).map Prod.fst ≤ π)
    (hlim : Tendsto ν atTop (𝓝 μ)) (hf : Integrable f π) :
    Tendsto (fun n => ∫ z, f z.1 z.2 ∂(ν n : Measure (B × K))) atTop
      (𝓝 (∫ z, f z.1 z.2 ∂(μ : Measure (B × K)))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε / 3 := div_pos hε zero_lt_three
  obtain ⟨g, hg, hgi⟩ := hf.exists_boundedContinuous_integral_sub_le hε'
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim (boundedEval g)
  filter_upwards [Metric.tendsto_nhds.mp ht _ hε'] with n hn
  refine lt_of_le_of_lt (dist_triangle4_right _ _
    (∫ z, g z.1 z.2 ∂(ν n : Measure (B × K))) (∫ z, g z.1 z.2 ∂(μ : Measure (B × K)))) ?_
  have hn' := (dist_integral_eval_le (hdom n) hf hgi).trans hg
  have hμ := (dist_integral_eval_le (dominated_limit hdom hlim) hf hgi).trans hg
  have he := add_lt_add_of_le_of_lt (add_le_add hn' hμ) hn
  exact he.trans_eq (add_thirds ε)

/-- Pointwise measurability in the base, continuity in the mark and an
integrable envelope suffice. This version takes an ordinary curried function. -/
theorem tendsto_integral_of_carathéodory
    (hdom : ∀ n, (ν n : Measure (B × K)).map Prod.fst ≤ π)
    (hlim : Tendsto ν atTop (𝓝 μ)) {F : B → K → ℝ}
    (hm : ∀ k, Measurable (fun x => F x k)) (hc : ∀ x, Continuous (F x))
    {b : B → ℝ} (hb : Integrable b π) (hbound : ∀ᵐ x ∂π, ∀ k, |F x k| ≤ b x) :
    Tendsto (fun n => ∫ z, F z.1 z.2 ∂(ν n : Measure (B × K))) atTop
      (𝓝 (∫ z, F z.1 z.2 ∂(μ : Measure (B × K)))) := by
  let f : B → C(K, ℝ) := fun x => ⟨F x, hc x⟩
  have hmf : Measurable f := ContinuousMap.measurable_iff_eval.mpr hm
  refine tendsto_integral_eval (f := f) hdom hlim (hb.mono hmf.aestronglyMeasurable ?_)
  filter_upwards [hbound] with x hx
  exact ((f x).norm_le (norm_nonneg (b x))).mpr fun k =>
    (hx k).trans (le_abs_self _)

end Tests

/-- Compactness, the closed-event lower bound and extension of the test
class, all for one subsequence independent of the choice of test. -/
theorem exists_marked_limit
    (hdom : ∀ n, (ν n : Measure (B × K)).map Prod.fst ≤ π)
    {F : Set (B × K)} (hF : IsClosed F)
    (hpos : 0 < liminf (fun n => (ν n : Measure (B × K)) F) atTop) :
    ∃ μ : FiniteMeasure (B × K), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (ν ∘ φ) atTop (𝓝 μ) ∧ (μ : Measure (B × K)).map Prod.fst ≤ π ∧
      0 < (μ : Measure (B × K)) F ∧
      ∀ f : B → C(K, ℝ), Integrable f π →
        Tendsto (fun n => ∫ z, f z.1 z.2 ∂(ν (φ n) : Measure (B × K))) atTop
          (𝓝 (∫ z, f z.1 z.2 ∂(μ : Measure (B × K)))) := by
  obtain ⟨μ, φ, hφ, ht⟩ := weak_subsequence hdom
  have hdom' : ∀ n, ((ν ∘ φ) n : Measure (B × K)).map Prod.fst ≤ π := fun n => hdom (φ n)
  exact ⟨μ, φ, hφ, ht, dominated_limit hdom' ht,
    hpos.trans_le (liminf_closed_le hφ ht hF), fun _ hf => tendsto_integral_eval hdom' ht hf⟩

section Graph

omit [TopologicalSpace B] [PolishSpace B] [BorelSpace B] [TopologicalSpace K] [PolishSpace K]
  [CompactSpace K] [BorelSpace K]

/-- The joint law of the base sample and its mark on a selected base event. -/
def graph (π : Measure B) [IsFiniteMeasure π] (A : Set B) (X : B → K) :
    FiniteMeasure (B × K) :=
  ⟨(π.restrict A).map (fun x => (x, X x)), inferInstance⟩

variable {A : Set B} {X : B → K}

/-- Taking a graph after restriction does not increase the base marginal. -/
theorem graph_dominated (hX : Measurable X) :
    (graph π A X : Measure (B × K)).map Prod.fst ≤ π := by
  change ((π.restrict A).map (fun x => (x, X x))).map Prod.fst ≤ π
  have hm : Measurable (fun x => (x, X x)) := measurable_id.prodMk hX
  rw [Measure.map_map measurable_fst hm]
  change (π.restrict A).map id ≤ π
  rw [Measure.map_id]
  exact Measure.restrict_le_self

/-- Probability of a mark event before normalization. -/
theorem graph_mark_event (hX : Measurable X) {F : Set K} (hF : MeasurableSet F) :
    (graph π A X : Measure (B × K)) (Prod.snd ⁻¹' F) = π (A ∩ X ⁻¹' F) := by
  change (π.restrict A).map (fun x => (x, X x)) (Prod.snd ⁻¹' F) = _
  have hm : Measurable (fun x => (x, X x)) := measurable_id.prodMk hX
  rw [Measure.map_apply hm (hF.preimage measurable_snd),
    Measure.restrict_apply ((hF.preimage measurable_snd).preimage hm),
    inter_comm]
  rfl

end Graph

section GraphLimit

variable {A : ℕ → Set B} {X : ℕ → B → K}

/-- A positive lower limit for the localized selection event gives a
single weakly convergent subsequence and positive mass in the closed region. -/
theorem exists_graph_limit (hX : ∀ n, Measurable (X n)) {F : Set K} (hF : IsClosed F)
    (hpos : 0 < liminf (fun n => π (A n ∩ X n ⁻¹' F)) atTop) :
    ∃ μ : FiniteMeasure (B × K), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => graph π (A (φ n)) (X (φ n))) atTop (𝓝 μ) ∧
      (μ : Measure (B × K)).map Prod.fst ≤ π ∧ 0 < (μ : Measure (B × K)) (Prod.snd ⁻¹' F) := by
  let ν := fun n => graph π (A n) (X n)
  have hdom : ∀ n, (ν n : Measure (B × K)).map Prod.fst ≤ π :=
    fun n => graph_dominated (hX n)
  have hf : 0 < liminf (fun n => (ν n : Measure (B × K)) (Prod.snd ⁻¹' F)) atTop := by
    simpa only [ν, graph_mark_event (hX _) hF.measurableSet] using hpos
  obtain ⟨μ, φ, hφ, ht, hd, hp, -⟩ :=
    exists_marked_limit hdom (hF.preimage continuous_snd) hf
  exact ⟨μ, φ, hφ, ht, hd, hp⟩

omit [TopologicalSpace B] [PolishSpace B] [BorelSpace B] in
/-- Evaluation on a graph law is the original base integral with a selection
indicator. -/
theorem graph_integral_eval {E : Set B} {Y : B → K}
    (hE : MeasurableSet E) (hY : Measurable Y) {f : B → C(K, ℝ)} (hf : Integrable f π) :
    (∫ z, f z.1 z.2 ∂(graph π E Y : Measure (B × K))) =
      ∫ x, E.indicator (fun y => f y (Y y)) x ∂π := by
  rw [integral_indicator hE]
  exact integral_map (μ := π.restrict E) (measurable_id'.prodMk hY).aemeasurable
    (integrable_eval (graph_dominated (A := E) hY) hf).aestronglyMeasurable

omit [TopologicalSpace B] [PolishSpace B] [BorelSpace B] in
/-- A sample-dependent onset of vanishing suffices. The integrable envelope
is the norm of the test in the space of continuous mark functions. -/
theorem graph_integral_tendsto_zero (hA : ∀ n, MeasurableSet (A n))
    (hX : ∀ n, Measurable (X n)) {f : B → C(K, ℝ)} (hf : Integrable f π)
    (hzero : ∀ᵐ x ∂π, ∀ᶠ n in atTop, x ∈ A n → f x (X n x) = 0) :
    Tendsto (fun n => ∫ z, f z.1 z.2 ∂(graph π (A n) (X n) : Measure (B × K)))
      atTop (𝓝 0) := by
  let G := fun n => (A n).indicator (fun x => f x (X n x))
  have hmeas (n : ℕ) : AEStronglyMeasurable (G n) π := by
    have hp := hf.aestronglyMeasurable.prodMk (hX n).aestronglyMeasurable
    exact ((continuous_eval (F := C(K, ℝ))).comp_aestronglyMeasurable hp).indicator (hA n)
  have hbound (n : ℕ) : ∀ᵐ x ∂π, ‖G n x‖ ≤ ‖f x‖ :=
    ae_of_all π fun x => (norm_indicator_le_norm_self (s := A n) (fun y => f y (X n y)) x).trans
      ((f x).norm_coe_le_norm (X n x))
  have hlim : ∀ᵐ x ∂π, Tendsto (fun n => G n x) atTop (𝓝 0) := by
    filter_upwards [hzero] with x hx
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hx] with n hn
    by_cases h : x ∈ A n
    · exact (indicator_of_mem h _).trans (hn h)
    · exact indicator_of_notMem h _
  have ht := tendsto_integral_of_dominated_convergence (f := fun _ => 0)
    (fun x => ‖f x‖) hmeas hf.norm hbound hlim
  rw [integral_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => (graph_integral_eval (hA n) (hX n) hf).symm)

variable {φ : ℕ → ℕ}

/-- A nonnegative test which eventually vanishes on each selected sample
also vanishes almost everywhere for every weak subsequential limit. -/
theorem ae_graph_test_zero (hA : ∀ n, MeasurableSet (A n))
    (hX : ∀ n, Measurable (X n)) (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => graph π (A (φ n)) (X (φ n))) atTop (𝓝 μ))
    {f : B → C(K, ℝ)} (hf : Integrable f π) (hnonneg : ∀ x k, 0 ≤ f x k)
    (hzero : ∀ᵐ x ∂π, ∀ᶠ n in atTop, x ∈ A n → f x (X n x) = 0) :
    ∀ᵐ z ∂(μ : Measure (B × K)), f z.1 z.2 = 0 := by
  have hd : ∀ n, (graph π (A (φ n)) (X (φ n)) : Measure (B × K)).map Prod.fst ≤ π :=
    fun n => graph_dominated (hX (φ n))
  have ht := tendsto_integral_eval hd hlim hf
  have ht' := (graph_integral_tendsto_zero hA hX hf hzero).comp hφ.tendsto_atTop
  have hz : (∫ z, f z.1 z.2 ∂(μ : Measure (B × K))) = 0 := tendsto_nhds_unique ht ht'
  have hi := integrable_eval (dominated_limit hd hlim) hf
  have hn : 0 ≤ (fun z : B × K => f z.1 z.2) := fun z => hnonneg z.1 z.2
  have hae := (integral_eq_zero_iff_of_nonneg hn hi).mp hz
  exact hae

/-- Transfer an exclusion on a measurable base event and an open set of
marks. The base event need not be open or have null boundary. -/
theorem ae_eventual_exclusion (hA : ∀ n, MeasurableSet (A n))
    (hX : ∀ n, Measurable (X n)) (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => graph π (A (φ n)) (X (φ n))) atTop (𝓝 μ))
    {S : Set B} (hS : MeasurableSet S) {U : Set K} (hU : IsOpen U)
    (hex : ∀ᵐ x ∂π, x ∈ S → ∀ᶠ n in atTop, x ∈ A n → X n x ∉ U) :
    ∀ᵐ z ∂(μ : Measure (B × K)), z.1 ∈ S → z.2 ∉ U := by
  obtain ⟨g, hg, hb⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp
    (inferInstance : PerfectlyNormalSpace K) Uᶜ hU.isClosed_compl
  have hg0 (k : K) : g k = 0 ↔ k ∉ U := by
    change g k = 0 ↔ k ∈ Uᶜ
    rw [hg]
    exact Iff.rfl
  let f : B → C(K, ℝ) := S.indicator (fun _ => g)
  have hi : Integrable f π := (integrable_const g).indicator hS
  have hn (x : B) (k : K) : 0 ≤ f x k := by
    by_cases hx : x ∈ S
    · rw [show f x = g from indicator_of_mem hx _]
      exact (hb k).1
    · rw [show f x = 0 from indicator_of_notMem hx _, ContinuousMap.zero_apply]
  have hz : ∀ᵐ x ∂π, ∀ᶠ n in atTop, x ∈ A n → f x (X n x) = 0 := by
    filter_upwards [hex] with x hx
    by_cases h : x ∈ S
    · rw [show f x = g from indicator_of_mem h _]
      exact (hx h).mono fun n hn hmem => (hg0 _).mpr (hn hmem)
    · rw [show f x = 0 from indicator_of_notMem h _]
      exact Eventually.of_forall fun _ _ => rfl
  filter_upwards [ae_graph_test_zero hA hX hφ hlim hi hn hz] with z hz
  intro h
  rw [show f z.1 = g from indicator_of_mem h _] at hz
  exact (hg0 _).mp hz

/-- All countably many fixed centers can be handled on a common set of full
limit measure, even though the onsets depend on the center and sample. -/
theorem ae_countable_exclusions (hA : ∀ n, MeasurableSet (A n))
    (hX : ∀ n, Measurable (X n)) (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => graph π (A (φ n)) (X (φ n))) atTop (𝓝 μ))
    {ι : Type*} [Countable ι] {S : ι → Set B} {U : ι → Set K}
    (hS : ∀ i, MeasurableSet (S i)) (hU : ∀ i, IsOpen (U i))
    (hex : ∀ i, ∀ᵐ x ∂π, x ∈ S i → ∀ᶠ n in atTop, x ∈ A n → X n x ∉ U i) :
    ∀ᵐ z ∂(μ : Measure (B × K)), ∀ i, z.1 ∈ S i → z.2 ∉ U i :=
  ae_all_iff.mpr fun i => ae_eventual_exclusion hA hX hφ hlim (hS i) (hU i) (hex i)

end GraphLimit

end Peres.MarkedLaw
end

