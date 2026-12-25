import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Martingale.Convergence

/-!
# Projections on the increasing spatial filtration

The transverse signed measures live on the individual raw σ-fields. Their densities
are taken with respect to the corresponding restrictions of the marked measure.
Consistency is only needed on coarse events. The resulting martingale has a finite
almost sure limit without any uniform integrability assumption.

* `variation_le_of_setIntegral_limit` and `tendsto_integral_test_of_setIntegral`
  use only eventwise convergence and the uniform first moment bound.
* `TransverseData.history_ratio` identifies the density on a fixed history.
* `tendsto_integral_sq_slope` gives the mean-square estimate for bounded slopes.
* `LabelObservation.slopeLimit_eq_pullback` identifies the limit under the
  unlabelled law once a countable determining family can be recovered.
* `DiskTest.poincare`, `ExteriorTests.of_dirichlet` and
  `LabelObservation.slopeLimit_eq_of_separation` prove this recovery from
  the disk Dirichlet representations and observed centers.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology ProbabilityTheory

namespace Peres

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Data supplied by the rotation and absolute continuity arguments at every level. -/
structure TransverseData (μ : Measure Ω) (ℱ : Filtration ℕ m0) where
  signed : ∀ j, @SignedMeasure Ω (ℱ j)
  ac : ∀ j, signed j ≪ᵥ (μ.trim (ℱ.le j)).toENNRealVectorMeasure
  consistent : ∀ i j, i ≤ j → ∀ s, MeasurableSet[ℱ i] s → signed i s = signed j s
  bounded : (⨆ j, @SignedMeasure.totalVariation Ω (ℱ j) (signed j) Set.univ) < ∞

namespace TransverseData

variable {μ : Measure Ω} {ℱ : Filtration ℕ m0} (D : TransverseData μ ℱ)

/-- The transverse projection at level `j`. -/
def density (j : ℕ) : Ω → ℝ :=
  (D.signed j).rnDeriv (μ.trim (ℱ.le j))

theorem adapted : StronglyAdapted ℱ D.density :=
  fun j => ((D.signed j).measurable_rnDeriv (μ.trim (ℱ.le j))).stronglyMeasurable

theorem integrable_trim (j : ℕ) : Integrable (D.density j) (μ.trim (ℱ.le j)) :=
  (D.signed j).integrable_rnDeriv _

theorem integrable (j : ℕ) : Integrable (D.density j) μ :=
  integrable_of_integrable_trim (ℱ.le j) (D.integrable_trim j)

variable [IsFiniteMeasure μ]

theorem withDensity_eq (j : ℕ) : (μ.trim (ℱ.le j)).withDensityᵥ (D.density j) = D.signed j :=
  (D.signed j).withDensityᵥ_rnDeriv_eq _ (D.ac j)

/-- The RN formula expressed under the full marked measure. -/
theorem setIntegral_eq (j : ℕ) {s : Set Ω} (hs : MeasurableSet[ℱ j] s) :
    ∫ ω in s, D.density j ω ∂μ = D.signed j s := by
  rw [setIntegral_trim (ℱ.le j) (D.adapted j) hs,
    ← withDensityᵥ_apply (D.integrable_trim j) hs, D.withDensity_eq]

theorem martingale : Martingale D.density ℱ μ := by
  refine martingale_of_setIntegral_eq_succ D.adapted D.integrable ?_
  intro i s hs
  have hij := Nat.le_succ i
  rw [D.setIntegral_eq i hs, D.setIntegral_eq (i + 1) (ℱ.mono hij _ hs)]
  exact D.consistent i (i + 1) hij s hs

/-- No loss in passing from total variation on the raw σ-field to the ambient L¹ norm. -/
theorem norm_eq_variation (j : ℕ) :
    eLpNorm (D.density j) 1 μ =
      @SignedMeasure.totalVariation Ω (ℱ j) (D.signed j) Set.univ := by
  rw [← eLpNorm_trim (ℱ.le j) (D.adapted j),
    eLpNorm_one_eq_lintegral_eNorm (D.integrable_trim j).aestronglyMeasurable,
    SignedMeasure.totalVariation_eq_variation, ← D.withDensity_eq j,
    Measure.variation_withDensityᵥ (D.integrable_trim j), withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

theorem bounded_L1 : (⨆ j, eLpNorm (D.density j) 1 μ) < ∞ := by
  simp_rw [D.norm_eq_variation]
  exact D.bounded

/-- A real-valued version of the almost sure transverse limit. -/
def limit : Ω → ℝ := ℱ.limitProcess D.density μ

theorem ae_tendsto :
    ∀ᵐ ω ∂μ, Tendsto (fun j => D.density j ω) atTop (𝓝 (D.limit ω)) :=
  D.martingale.submartingale.ae_tendsto_limitProcess D.bounded_L1

theorem integrable_limit : Integrable D.limit μ :=
  memLp_one_iff_integrable.mp (D.martingale.submartingale.memLp_limitProcess D.bounded_L1)

end TransverseData

/-! ## From eventwise limits to bounded raw tests -/

/-- The sign test supplied by a Hahn decomposition recovers the variation exactly. -/
private theorem exists_variation_split (σ : SignedMeasure Ω) :
    ∃ s : Set Ω, MeasurableSet s ∧
      σ.totalVariation Set.univ = ENNReal.ofReal (σ s - σ sᶜ) := by
  obtain ⟨s, hs, hpos, hneg, h₁, h₂⟩ := σ.toJordanDecomposition_spec
  have he : σ.totalVariation.real Set.univ = σ s - σ sᶜ := by
    rw [SignedMeasure.totalVariation, measureReal_add_apply, h₁, h₂,
      σ.toMeasureOfZeroLE_real_apply hpos hs MeasurableSet.univ,
      σ.toMeasureOfLEZero_real_apply hneg hs.compl MeasurableSet.univ,
      Set.inter_univ, Set.inter_univ, sub_eq_add_neg]
  refine ⟨s, hs, ?_⟩
  rw [← he, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- An L¹ estimate on the approximants controls the limiting signed measure on
each raw σ-field. Only convergence on events is required. -/
theorem variation_le_of_setIntegral_limit {m : MeasurableSpace Ω} (hm : m ≤ m0)
    (σ : @SignedMeasure Ω m) (ν : ℕ → Measure[m0] Ω) (M : ℕ → Ω → ℝ) {C : ℝ}
    (hi : ∀ n, Integrable (M n) (ν n)) (hb : ∀ n, ∫ ω, |M n ω| ∂ν n ≤ C)
    (ht : ∀ s, MeasurableSet[m] s →
      Tendsto (fun n => ∫ ω in s, M n ω ∂ν n) atTop (𝓝 (σ s))) :
    @SignedMeasure.totalVariation Ω m σ Set.univ ≤ ENNReal.ofReal C := by
  obtain ⟨s, hs, he⟩ := exists_variation_split σ
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  refine le_of_tendsto' ((ht s hs).sub (ht sᶜ hs.compl)) ?_
  intro n
  refine le_trans ?_ (hb n)
  have ha : Integrable (fun ω => |M n ω|) (ν n) := (hi n).abs
  rw [← integral_add_compl (hm _ hs) ha, sub_eq_add_neg]
  apply add_le_add
  · exact integral_mono (hi n).integrableOn (hi n).abs.integrableOn fun ω => le_abs_self _
  · rw [← integral_neg]
    exact integral_mono (hi n).neg.integrableOn (hi n).abs.integrableOn fun ω => neg_le_abs _

/-- Rounding down gives a uniformly close simple function in the same raw σ-field. -/
private theorem uniform_simple_of_bounded {Y : Ω → ℝ} {K δ : ℝ}
    (hY : Measurable Y) (hK : ∀ ω, |Y ω| ≤ K) (hδ : 0 < δ) :
    ∃ S : SimpleFunc Ω ℝ, ∀ ω, |Y ω - S ω| ≤ δ := by
  let Z : Ω → ℤ := fun ω => ⌊Y ω / δ⌋
  have hZ : Measurable Z := (hY.div_const δ).floor
  have hf : (Set.range Z).Finite := by
    apply (Set.finite_Icc ⌊-K / δ⌋ ⌊K / δ⌋).subset
    rintro _ ⟨ω, rfl⟩
    obtain ⟨hl, hu⟩ := abs_le.mp (hK ω)
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hl hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right hu hδ.le)⟩
  let S : SimpleFunc Ω ℤ := ⟨Z, fun z => hZ (measurableSet_singleton z), hf⟩
  refine ⟨S.map (fun z : ℤ => (z : ℝ) * δ), ?_⟩
  intro ω
  change |Y ω - (⌊Y ω / δ⌋ : ℝ) * δ| ≤ δ
  rw [abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ hδ)]
  exact (Int.sub_floor_div_mul_lt _ hδ).le

/-- Linearity extends convergence on events to simple raw tests. -/
private theorem tendsto_integral_simple_of_setIntegral {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure[m0] Ω} {f : Ω → ℝ} {ν : ℕ → Measure[m0] Ω} {M : ℕ → Ω → ℝ}
    (hi : ∀ n, Integrable (M n) (ν n)) (hf : Integrable f μ)
    (ht : ∀ s, MeasurableSet[m] s →
      Tendsto (fun n => ∫ ω in s, M n ω ∂ν n) atTop (𝓝 (∫ ω in s, f ω ∂μ)))
    (Y : @SimpleFunc Ω m ℝ) :
    Tendsto (fun n => ∫ ω, Y ω * M n ω ∂ν n) atTop (𝓝 (∫ ω, Y ω * f ω ∂μ)) := by
  apply @SimpleFunc.induction _ _ m _ (fun Y => _)
    (fun c s hs => ?_) (fun Y₁ Y₂ _ h₁ h₂ => ?_) Y
  · have he : ∀ (g : Ω → ℝ), (fun ω => s.indicator (Function.const Ω c) ω * g ω) =
        s.indicator (fun ω => c * g ω) := by
      intro g
      ext ω
      by_cases hω : ω ∈ s <;> simp [hω]
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      FunLike.coe_zero, Set.piecewise_eq_indicator, he, integral_indicator (hm _ hs),
      integral_const_mul]
    exact (ht s hs).const_mul c
  · obtain ⟨c₁, hc₁⟩ := @SimpleFunc.exists_forall_norm_le _ _ m _ Y₁
    obtain ⟨c₂, hc₂⟩ := @SimpleFunc.exists_forall_norm_le _ _ m _ Y₂
    have he {ρ : Measure[m0] Ω} {g : Ω → ℝ} (hg : Integrable g ρ) :
        (∫ ω, (Y₁ + Y₂) ω * g ω ∂ρ) =
          (∫ ω, Y₁ ω * g ω ∂ρ) + ∫ ω, Y₂ ω * g ω ∂ρ := by
      simp only [FunLike.coe_add, Pi.add_apply, add_mul]
      exact integral_add
        (hg.bdd_mul (Y₁.stronglyMeasurable.mono hm).aestronglyMeasurable (ae_of_all _ hc₁))
        (hg.bdd_mul (Y₂.stronglyMeasurable.mono hm).aestronglyMeasurable (ae_of_all _ hc₂))
    simp_rw [he (hi _), he hf]
    exact h₁.add h₂

/-- Uniform approximation of a test costs at most its uniform error times the
L¹ mass of the observable. The two tests can depend on the underlying law. -/
theorem dist_integral_test_le {μ : Measure Ω} {M Y Z : Ω → ℝ} {δ : ℝ}
    (hi : Integrable M μ) (hY : Integrable (fun ω => Y ω * M ω) μ)
    (hZ : Integrable (fun ω => Z ω * M ω) μ) (hd : ∀ᵐ ω ∂μ, |Y ω - Z ω| ≤ δ) :
    dist (∫ ω, Y ω * M ω ∂μ) (∫ ω, Z ω * M ω ∂μ) ≤ δ * ∫ ω, |M ω| ∂μ := by
  rw [dist_eq_norm, ← integral_sub hY hZ, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.abs.const_mul δ)
  filter_upwards [hd] with ω hω
  rw [← sub_mul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)

/-- Eventwise limits and a uniform L¹ bound imply convergence against every bounded
raw test. The approximating measures may vary with `n`. -/
theorem tendsto_integral_test_of_setIntegral {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure[m0] Ω} {f : Ω → ℝ} {ν : ℕ → Measure[m0] Ω} {M : ℕ → Ω → ℝ}
    {C K : ℝ} (hi : ∀ n, Integrable (M n) (ν n)) (hf : Integrable f μ)
    (hb : ∀ n, ∫ ω, |M n ω| ∂ν n ≤ C)
    (ht : ∀ s, MeasurableSet[m] s →
      Tendsto (fun n => ∫ ω in s, M n ω ∂ν n) atTop (𝓝 (∫ ω in s, f ω ∂μ)))
    {Y : Ω → ℝ} (hY : Measurable[m] Y) (hK : ∀ ω, |Y ω| ≤ K) :
    Tendsto (fun n => ∫ ω, Y ω * M n ω ∂ν n) atTop (𝓝 (∫ ω, Y ω * f ω ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R := max 1 (max C (∫ ω, |f ω| ∂μ))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ := (ε / 3) / R
  have hδ : 0 < δ := div_pos (by positivity) hR
  obtain ⟨S, hS⟩ := uniform_simple_of_bounded hY hK hδ
  obtain ⟨L, hL⟩ := @SimpleFunc.exists_forall_norm_le _ _ m _ S
  have hd {ρ : Measure[m0] Ω} {g : Ω → ℝ} (hg : Integrable g ρ)
      (hgR : ∫ ω, |g ω| ∂ρ ≤ R) :
      dist (∫ ω, Y ω * g ω ∂ρ) (∫ ω, S ω * g ω ∂ρ) ≤ ε / 3 := by
    have h₁ := hg.bdd_mul (hY.mono hm le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hK ω))
    have h₂ := hg.bdd_mul (S.stronglyMeasurable.mono hm).aestronglyMeasurable
      (ae_of_all _ hL)
    refine (dist_integral_test_le hg h₁ h₂ (ae_of_all _ hS)).trans ?_
    exact (mul_le_mul_of_nonneg_left hgR hδ.le).trans_eq (div_mul_cancel₀ _ hR.ne')
  have hst := tendsto_integral_simple_of_setIntegral hm hi hf ht S
  filter_upwards [(Metric.tendsto_nhds.mp hst) (ε / 3) (by positivity)] with n hn
  have hfirst := hd (hi n) ((hb n).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hlast := hd hf ((le_max_right _ _).trans (le_max_right _ _))
  rw [dist_comm] at hlast
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hfirst hn) hlast).trans_eq
      (by ring))

/-- A completed-measurable test admits a bounded version on the raw σ-field.
The bounds are pointwise, so this version may be evaluated under another law. -/
theorem exists_bounded_raw_version {μ : Measure Ω} {G : MeasurableSpace Ω}
    {Y b : Ω → ℝ} (hY : AEStronglyMeasurable[G] Y μ)
    (hb : StronglyMeasurable[G] b) (hn : ∀ ω, 0 ≤ b ω)
    (hbound : ∀ᵐ ω ∂μ, |Y ω| ≤ b ω) :
    ∃ Z : Ω → ℝ, StronglyMeasurable[G] Z ∧ (∀ ω, |Z ω| ≤ b ω) ∧ Z =ᵐ[μ] Y := by
  obtain ⟨g, hg, he⟩ := hY
  let Z := fun ω => max (-(b ω)) (min (b ω) (g ω))
  refine ⟨Z, ?_, ?_, ?_⟩
  · exact (hb.measurable.neg.max (hb.measurable.min hg.measurable)).stronglyMeasurable
  · intro ω
    exact abs_le.mpr ⟨le_max_left _ _,
      max_le ((neg_nonpos.mpr (hn ω)).trans (hn ω)) (min_le_left _ _)⟩
  · filter_upwards [hbound, he] with ω hω eω
    dsimp only [Z]
    rw [← eω, min_eq_right (abs_le.mp hω).2, max_eq_right (abs_le.mp hω).1]

/-- On passing to the completed σ-field, only the terminal integral is evaluated
using the original test `Y`. A bounded raw version `Z` works for every prelimit. -/
theorem TransverseData.tendsto_raw_test {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} (D : TransverseData μ ℱ) (j : ℕ)
    {ν : ℕ → Measure Ω} {M : ℕ → Ω → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (M n) (ν n)) (hb : ∀ n, ∫ ω, |M n ω| ∂ν n ≤ C)
    (ht : ∀ s, MeasurableSet[ℱ j] s →
      Tendsto (fun n => ∫ ω in s, M n ω ∂ν n) atTop (𝓝 (D.signed j s)))
    {Y : Ω → ℝ} {K : ℝ} (hY : AEStronglyMeasurable[ℱ j] Y μ)
    (hK : 0 ≤ K) (hbound : ∀ᵐ ω ∂μ, |Y ω| ≤ K) :
    ∃ Z : Ω → ℝ, StronglyMeasurable[ℱ j] Z ∧ (∀ ω, |Z ω| ≤ K) ∧ Z =ᵐ[μ] Y ∧
      Tendsto (fun n => ∫ ω, Z ω * M n ω ∂ν n) atTop
        (𝓝 (∫ ω, Y ω * D.density j ω ∂μ)) := by
  obtain ⟨Z, hZ, hZK, he⟩ := exists_bounded_raw_version (b := fun _ => K)
    hY stronglyMeasurable_const (fun _ => hK) hbound
  refine ⟨Z, hZ, hZK, he, ?_⟩
  have heq : (∫ ω, Y ω * D.density j ω ∂μ) = ∫ ω, Z ω * D.density j ω ∂μ :=
    integral_congr_ae (he.symm.mono fun ω hω => congrArg (· * D.density j ω) hω)
  rw [heq]
  refine tendsto_integral_test_of_setIntegral (ℱ.le j) hi (D.integrable j) hb ?_ hZ.measurable hZK
  intro s hs
  rw [D.setIntegral_eq j hs]
  exact ht s hs

/-- The scalar event identities obtained after summing the history contributions
of the rotation formula. The reference measure for the correction may depend on
the level and need not equal the marked law. -/
structure TransverseTests (ℱ : Filtration ℕ m0) where
  ν : ℕ → Measure Ω
  M : ℕ → Ω → ℝ
  intM : ∀ n, Integrable (M n) (ν n)
  C : ℝ
  bound : ∀ n, ∫ ω, |M n ω| ∂ν n ≤ C
  ρ : ℕ → Measure Ω
  B : ℕ → Ω → ℝ
  intB : ∀ j, Integrable (B j) (ρ j)
  events : ∀ j s, MeasurableSet[ℱ j] s →
    Tendsto (fun n => ∫ ω in s, M n ω ∂ν n) atTop (𝓝 (∫ ω in s, B j ω ∂ρ j))

namespace TransverseTests

variable {ℱ : Filtration ℕ m0} (A : TransverseTests ℱ)

/-- Restrict the finite signed integral of the rotation correction to the raw σ-field. -/
def signed (j : ℕ) : @SignedMeasure Ω (ℱ j) :=
  ((A.ρ j).withDensityᵥ (A.B j)).trim (ℱ.le j)

theorem signed_apply (j : ℕ) {s : Set Ω} (hs : MeasurableSet[ℱ j] s) :
    A.signed j s = ∫ ω in s, A.B j ω ∂A.ρ j :=
  (A.intB j).withDensityᵥ_trim_eq_integral (ℱ.le j) hs

theorem tendsto_signed (j : ℕ) (s : Set Ω) (hs : MeasurableSet[ℱ j] s) :
    Tendsto (fun n => ∫ ω in s, A.M n ω ∂A.ν n) atTop (𝓝 (A.signed j s)) := by
  rw [A.signed_apply j hs]
  exact A.events j s hs

theorem consistent (i j : ℕ) (hij : i ≤ j) (s : Set Ω) (hs : MeasurableSet[ℱ i] s) :
    A.signed i s = A.signed j s :=
  tendsto_nhds_unique (A.tendsto_signed i s hs) (A.tendsto_signed j s (ℱ.mono hij _ hs))

theorem variation_le (j : ℕ) :
    @SignedMeasure.totalVariation Ω (ℱ j) (A.signed j) Set.univ ≤ ENNReal.ofReal A.C :=
  variation_le_of_setIntegral_limit (ℱ.le j) (A.signed j) A.ν A.M A.intM A.bound
    (A.tendsto_signed j)

/-- Localization is needed only to show vanishing of the original integrals on
null events. The absolute continuity of the correction follows by uniqueness. -/
def NullTests (μ : Measure Ω) : Prop :=
  ∀ j s, MeasurableSet[ℱ j] s → μ s = 0 →
    Tendsto (fun n => ∫ ω in s, A.M n ω ∂A.ν n) atTop (𝓝 0)

variable {μ : Measure Ω}

theorem absolutelyContinuous (hn : A.NullTests μ) (j : ℕ) :
    A.signed j ≪ᵥ (μ.trim (ℱ.le j)).toENNRealVectorMeasure := by
  refine VectorMeasure.AbsolutelyContinuous.mk fun s hs hμs => ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hs, trim_measurableSet_eq (ℱ.le j) hs] at hμs
  exact tendsto_nhds_unique (A.tendsto_signed j s hs) (hn j s hs hμs)

/-- Build all the signed-measure data from the raw event identities. -/
def data (hn : A.NullTests μ) : TransverseData μ ℱ where
  signed := A.signed
  ac := A.absolutelyContinuous hn
  consistent := A.consistent
  bounded := (iSup_le A.variation_le).trans_lt ENNReal.ofReal_lt_top

variable [IsFiniteMeasure μ]

theorem density_norm_le (hn : A.NullTests μ) (j : ℕ) :
    eLpNorm ((A.data hn).density j) 1 μ ≤ ENNReal.ofReal A.C := by
  rw [(A.data hn).norm_eq_variation]
  exact A.variation_le j

/-- The transverse martingale represents every bounded raw test, as in Lemma 10. -/
theorem tendsto_test (hn : A.NullTests μ) (j : ℕ) {Y : Ω → ℝ} {K : ℝ}
    (hY : Measurable[ℱ j] Y) (hK : ∀ ω, |Y ω| ≤ K) :
    Tendsto (fun n => ∫ ω, Y ω * A.M n ω ∂A.ν n) atTop
      (𝓝 (∫ ω, Y ω * (A.data hn).density j ω ∂μ)) := by
  refine tendsto_integral_test_of_setIntegral (ℱ.le j) A.intM ((A.data hn).integrable j)
    A.bound ?_ hY hK
  intro s hs
  rw [(A.data hn).setIntegral_eq j hs]
  exact A.tendsto_signed j s hs

/-- At a fixed level, the projected density and the rotation contribution
represent the same functional on all bounded raw tests. -/
theorem test_integral_eq (hn : A.NullTests μ) (j : ℕ) {Y : Ω → ℝ} {K : ℝ}
    (hY : Measurable[ℱ j] Y) (hK : ∀ ω, |Y ω| ≤ K) :
    (∫ ω, Y ω * (A.data hn).density j ω ∂μ) = ∫ ω, Y ω * A.B j ω ∂A.ρ j :=
  tendsto_nhds_unique (A.tendsto_test hn j hY hK)
    (tendsto_integral_test_of_setIntegral (ℱ.le j) A.intM (A.intB j) A.bound
      (A.events j) hY hK)

end TransverseTests

/-! ## The quotient formula on a fixed history -/

section WeightedProjection

variable {μ ρ : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
  {m : MeasurableSpace Ω} {w B f : Ω → ℝ}

/-- The observed measure of a branch has density the conditional mean of its
assignment weight, even when the weight itself is hidden. -/
theorem trim_eq_withDensity_condExp (hm : m ≤ m0)
    (hw : Integrable w ρ) (hn : 0 ≤ᵐ[ρ] w)
    (hμ : ∀ s, MeasurableSet[m] s → μ.real s = ∫ ω in s, w ω ∂ρ) :
    μ.trim hm = (ρ.trim hm).withDensity (fun ω => ENNReal.ofReal (ρ[w | m] ω)) := by
  have hwi : Integrable (ρ[w | m]) (ρ.trim hm) :=
    integrable_condExp.trim hm stronglyMeasurable_condExp
  have hwn : 0 ≤ᵐ[ρ.trim hm] ρ[w | m] :=
    StronglyMeasurable.ae_le_trim_of_stronglyMeasurable hm stronglyMeasurable_zero
      stronglyMeasurable_condExp (condExp_nonneg hn)
  ext s hs
  rw [trim_measurableSet_eq hm hs, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hwi.integrableOn (ae_restrict_of_ae hwn),
    ← setIntegral_trim hm stronglyMeasurable_condExp hs, setIntegral_condExp hm hw hs,
    ← hμ s hs, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The weighted projection equation holds under the reference law, including
where the conditional assignment weight vanishes. -/
theorem condExp_eq_weight_mul_of_setIntegral (hm : m ≤ m0)
    (hw : Integrable w ρ) (hn : 0 ≤ᵐ[ρ] w)
    (hμ : ∀ s, MeasurableSet[m] s → μ.real s = ∫ ω in s, w ω ∂ρ)
    (hB : Integrable B ρ) (hf : Integrable f μ) (hfm : StronglyMeasurable[m] f)
    (hsigned : ∀ s, MeasurableSet[m] s → ∫ ω in s, f ω ∂μ = ∫ ω in s, B ω ∂ρ) :
    ρ[B | m] =ᵐ[ρ.trim hm] (fun ω => ρ[w | m] ω * f ω) := by
  let d := fun ω => ENNReal.ofReal (ρ[w | m] ω)
  have hd : Measurable[m] d := stronglyMeasurable_condExp.measurable.ennreal_ofReal
  have hfin : ∀ᵐ ω ∂ρ.trim hm, d ω < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : μ.trim hm = (ρ.trim hm).withDensity d :=
    trim_eq_withDensity_condExp hm hw hn hμ
  have hfi := hf.trim hm hfm
  rw [he] at hfi
  have hprod := (integrable_withDensity_iff_integrable_smul' hd hfin).mp hfi
  have hu : ρ[B | m] =ᵐ[ρ.trim hm] (fun ω => (d ω).toReal • f ω) := by
    have hBi : Integrable (ρ[B | m]) (ρ.trim hm) :=
      integrable_condExp.trim hm stronglyMeasurable_condExp
    refine hBi.ae_eq_of_forall_setIntegral_eq _ _ hprod ?_
    intro s hs _
    rw [← setIntegral_trim hm stronglyMeasurable_condExp hs, setIntegral_condExp hm hB hs,
      ← hsigned s hs, setIntegral_trim hm hfm hs, he,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hd (ae_restrict_of_ae hfin) f hs]
  have hwn : 0 ≤ᵐ[ρ.trim hm] ρ[w | m] :=
    StronglyMeasurable.ae_le_trim_of_stronglyMeasurable hm stronglyMeasurable_zero
      stronglyMeasurable_condExp (condExp_nonneg hn)
  filter_upwards [hu, hwn] with ω hω hω'
  simpa only [d, ENNReal.toReal_ofReal hω', smul_eq_mul] using hω

/-- The explicit quotient in Lemma 10. The numerator vanishes on the zero
denominator set under the reference law. The branch law does not charge this set. -/
theorem conditional_ratio_of_setIntegral (hm : m ≤ m0)
    (hw : Integrable w ρ) (hn : 0 ≤ᵐ[ρ] w)
    (hμ : ∀ s, MeasurableSet[m] s → μ.real s = ∫ ω in s, w ω ∂ρ)
    (hB : Integrable B ρ) (hf : Integrable f μ) (hfm : StronglyMeasurable[m] f)
    (hsigned : ∀ s, MeasurableSet[m] s → ∫ ω in s, f ω ∂μ = ∫ ω in s, B ω ∂ρ) :
    (∀ᵐ ω ∂ρ, ρ[w | m] ω = 0 → ρ[B | m] ω = 0) ∧
    (∀ᵐ ω ∂μ, 0 < ρ[w | m] ω ∧ f ω = ρ[B | m] ω / ρ[w | m] ω) := by
  have he := condExp_eq_weight_mul_of_setIntegral hm hw hn hμ hB hf hfm hsigned
  constructor
  · filter_upwards [ae_eq_of_ae_eq_trim he] with ω hω ha
    rw [hω, ha, zero_mul]
  · apply ae_of_ae_trim hm
    have hd : Measurable[m] (fun ω => ENNReal.ofReal (ρ[w | m] ω)) :=
      stronglyMeasurable_condExp.measurable.ennreal_ofReal
    rw [trim_eq_withDensity_condExp hm hw hn hμ, ae_withDensity_iff hd]
    filter_upwards [he] with ω hω hpos
    have hp : 0 < ρ[w | m] ω := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hpos)
    exact ⟨hp, (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans hω.symm)⟩

end WeightedProjection

/-- Pull the density back to a single fixed label history. The map `e` assigns
that history to an unlabelled sample, and is only required to be measurable for
the information available at this level. Its pullback σ-field is the observed
exterior information. Both the weight and the rotated contribution are taken
under the original unlabelled measure `ρ`. -/
theorem TransverseData.history_ratio {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} (D : TransverseData μ ℱ) (j : ℕ) {t : Set Ω}
    (ht : MeasurableSet[ℱ j] t)
    {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {ρ : Measure Ξ} [IsFiniteMeasure ρ]
    {e : Ξ → Ω} (he : Measurable[mΞ, ℱ j] e) {w B : Ξ → ℝ}
    (hw : Integrable w ρ) (hn : 0 ≤ᵐ[ρ] w) (hB : Integrable B ρ)
    (hmass : ∀ s, MeasurableSet[ℱ j] s → μ.real (s ∩ t) = ∫ x in e ⁻¹' s, w x ∂ρ)
    (hrot : ∀ s, MeasurableSet[ℱ j] s → D.signed j (s ∩ t) = ∫ x in e ⁻¹' s, B x ∂ρ) :
    let ζ := (ℱ j).comap e
    (∀ᵐ x ∂ρ, ρ[w | ζ] x = 0 → ρ[B | ζ] x = 0) ∧
      (∀ᵐ x ∂ρ.withDensity (fun y => ENNReal.ofReal (w y)),
        0 < ρ[w | ζ] x ∧ D.density j (e x) = ρ[B | ζ] x / ρ[w | ζ] x) := by
  let ν := ρ.withDensity (fun x => ENNReal.ofReal (w x))
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hw.2
  have hm : ∀ s, MeasurableSet s → ν.real s = ∫ x in s, w x ∂ρ := by
    intro s hs
    rw [measureReal_def, withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal
      hw.integrableOn (ae_restrict_of_ae hn), ENNReal.toReal_ofReal
        (integral_nonneg_of_ae (ae_restrict_of_ae hn))]
  have hmap : @Measure.map Ξ Ω mΞ (ℱ j) e ν = (μ.restrict t).trim (ℱ.le j) := by
    refine @Measure.ext Ω (ℱ j) _ _ ?_
    intro s hs
    rw [Measure.map_apply he hs, trim_measurableSet_eq (ℱ.le j) hs,
      Measure.restrict_apply (ℱ.le j _ hs)]
    have hr := (hm _ (he hs)).trans (hmass s hs).symm
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hr
  have hi : Integrable (D.density j) (@Measure.map Ξ Ω mΞ (ℱ j) e ν) := by
    rw [hmap]
    exact (D.integrable j).integrableOn.trim (ℱ.le j) (D.adapted j)
  have hie : Integrable (D.density j ∘ e) ν :=
    @Integrable.comp_measurable _ _ _ _ _ _ _ (ℱ j) _ _ hi he
  have hme : StronglyMeasurable[(ℱ j).comap e] (D.density j ∘ e) :=
    (D.adapted j).comp_measurable (comap_measurable e)
  refine conditional_ratio_of_setIntegral he.comap_le hw hn (fun s hs => hm s (he.comap_le _ hs))
    hB hie hme ?_
  rintro _ ⟨s, hs, rfl⟩
  have h := @setIntegral_map Ξ ℝ mΞ _ _ ν Ω (ℱ j) e (D.density j) s hs
    hi.aestronglyMeasurable (@Measurable.aemeasurable Ξ Ω mΞ (ℱ j) e ν he)
  rw [hmap, ← setIntegral_trim (ℱ.le j) (D.adapted j) hs,
    Measure.restrict_restrict (ℱ.le j _ hs),
    D.setIntegral_eq j (@MeasurableSet.inter Ω (ℱ j) _ _ hs ht), hrot s hs] at h
  exact h.symm

/-! ## Conditional slopes and bounded versions -/

section Slopes

variable (μ : Measure Ω) (ℱ : Filtration ℕ m0) (q : Ω → ℝ)

/-- The observed conditional slope and its terminal value. -/
def slope (j : ℕ) : Ω → ℝ := μ[q | ℱ j]

def slopeLimit : Ω → ℝ := μ[q | ⨆ j, ℱ j]

variable [IsFiniteMeasure μ]

theorem martingale_slope : Martingale (slope μ ℱ q) ℱ μ :=
  martingale_condExp q ℱ μ

theorem ae_tendsto_slope :
    ∀ᵐ ω ∂μ, Tendsto (fun j => slope μ ℱ q j ω) atTop (𝓝 (slopeLimit μ ℱ q ω)) :=
  tendsto_ae_condExp q

/-- A random slope bound is preserved when it is already visible at level zero. -/
theorem ae_slope_bound_variable {b : Ω → ℝ} (hb : Integrable b μ)
    (hbM : StronglyMeasurable[ℱ 0] b) (hq : ∀ᵐ ω ∂μ, |q ω| ≤ b ω) :
    ∀ᵐ ω ∂μ, ∀ j, |slope μ ℱ q j ω| ≤ b ω := by
  rw [ae_all_iff]
  intro j
  by_cases hi : Integrable q μ
  · have hl : -b ≤ᵐ[μ] q := hq.mono fun _ h => (abs_le.mp h).1
    have hu : q ≤ᵐ[μ] b := hq.mono fun _ h => (abs_le.mp h).2
    have h₁ := condExp_mono (m := ℱ j) hb.neg hi hl
    have h₂ := condExp_mono (m := ℱ j) hi hb hu
    have hbj := hbM.mono (ℱ.mono (Nat.zero_le j))
    rw [condExp_of_stronglyMeasurable (ℱ.le j) hbj.neg hb.neg] at h₁
    rw [condExp_of_stronglyMeasurable (ℱ.le j) hbj hb] at h₂
    filter_upwards [h₁, h₂] with ω h₁ω h₂ω
    exact abs_le.mpr ⟨h₁ω, h₂ω⟩
  · filter_upwards [hq] with ω h
    simpa only [slope, condExp_of_not_integrable hi, Pi.zero_apply, abs_zero] using
      (abs_nonneg _).trans h

theorem ae_slope_bound {b : ℝ} (_hb : 0 ≤ b) (hq : ∀ᵐ ω ∂μ, |q ω| ≤ b) :
    ∀ᵐ ω ∂μ, ∀ j, |slope μ ℱ q j ω| ≤ b :=
  ae_slope_bound_variable μ ℱ q (integrable_const b) stronglyMeasurable_const hq

/-- The tower property identifies the observed slope with the projection of the limit. -/
theorem slope_ae_eq_condExp (j : ℕ) :
    slope μ ℱ q j =ᵐ[μ] μ[slopeLimit μ ℱ q | ℱ j] :=
  (condExp_condExp_of_le (f := q) (le_iSup (fun i => ℱ i) j) (iSup_le fun i => ℱ.le i)).symm

theorem ae_slopeLimit_bound {b : ℝ} (hb : 0 ≤ b) (hq : ∀ᵐ ω ∂μ, |q ω| ≤ b) :
    ∀ᵐ ω ∂μ, |slopeLimit μ ℱ q ω| ≤ b := by
  filter_upwards [ae_tendsto_slope μ ℱ q, ae_slope_bound μ ℱ q hb hq] with ω ht h
  exact le_of_tendsto' ht.abs h

/-- Mean-square convergence of bounded slopes, in the orientation used in the
transverse correction estimate. -/
theorem tendsto_integral_sq_slope {b : ℝ} (hb : 0 ≤ b) (hq : ∀ᵐ ω ∂μ, |q ω| ≤ b) :
    Tendsto (fun j => ∫ ω, (slopeLimit μ ℱ q ω - slope μ ℱ q j ω) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hzero : (∫ _ : Ω, (0 : ℝ) ∂μ) = 0 := by simp
  rw [← hzero]
  refine tendsto_integral_of_dominated_convergence (fun _ => (b + b) ^ 2)
    ?_ (integrable_const _) ?_ ?_
  · intro j
    have hL : Integrable (slopeLimit μ ℱ q) μ := integrable_condExp
    have hj : Integrable (slope μ ℱ q j) μ := integrable_condExp
    exact (hL.aestronglyMeasurable.sub hj.aestronglyMeasurable).pow (2 : ℕ)
  · intro j
    filter_upwards [ae_slopeLimit_bound μ ℱ q hb hq, ae_slope_bound μ ℱ q hb hq] with ω hL h
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) _
    simpa only [Real.norm_eq_abs] using add_le_add hL (h j)
  · filter_upwards [ae_tendsto_slope μ ℱ q] with ω ht
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((tendsto_const_nhds (x := slopeLimit μ ℱ q ω)).sub ht).pow 2

end Slopes

/-- Clip a raw conditional expectation to get a version bounded at every input,
including inputs that have zero probability under the observed label. -/
theorem exists_bounded_projection {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : MeasurableSpace Ω} (hG : G ≤ m0) {P : Ω → ℝ}
    (hi : Integrable P μ) (hb : ∀ᵐ x ∂μ, |P x| ≤ 1) :
    ∃ d : Ω → ℝ, StronglyMeasurable[G] d ∧ (∀ x, |d x| ≤ 1) ∧
      ∀ s, MeasurableSet[G] s → (∫ x in s, d x ∂μ) = ∫ x in s, P x ∂μ := by
  have hbound : ∀ᵐ x ∂μ, |μ[P | G] x| ≤ 1 := by
    filter_upwards [ae_slope_bound μ (Filtration.const ℕ G hG) P zero_le_one hb] with x hx
    exact hx 0
  obtain ⟨d, hd, hd₁, he⟩ := exists_bounded_raw_version
    (b := fun _ => (1 : ℝ)) stronglyMeasurable_condExp.aestronglyMeasurable
    stronglyMeasurable_const (fun _ => zero_le_one) hbound
  refine ⟨d, hd, hd₁, ?_⟩
  intro s hs
  exact (integral_congr_ae (ae_restrict_of_ae he)).trans (setIntegral_condExp hG hi hs)

/-! ## Recovery of the unlabelled data -/

section VanishingErrors

variable {E : Type*} [MeasurableSpace E] {π : Measure E}

/-- Summable nonnegative first moments force almost sure convergence to zero. -/
private theorem ae_zero_of_summable_masses {S : ℕ → E → ℝ}
    (hi : ∀ j, Integrable (S j) π) (hn : ∀ j x, 0 ≤ S j x)
    (hs : Summable (fun j => ∫ x, S j x ∂π)) :
    ∀ᵐ x ∂π, Tendsto (fun j => S j x) atTop (𝓝 0) := by
  have hm (j) : AEMeasurable (fun x => ENNReal.ofReal (S j x)) π :=
    (hi j).aemeasurable.ennreal_ofReal
  have hfin : (∫⁻ x, ∑' j, ENNReal.ofReal (S j x) ∂π) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have he (j) := ofReal_integral_eq_lintegral_ofReal (hi j)
      (ae_of_all π (hn j) : 0 ≤ᵐ[π] S j)
    simp_rw [← he]
    exact hs.tsum_ofReal_lt_top.ne
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin] with x hx
  have hsum : Summable (fun j => S j x) :=
    (ENNReal.summable_toReal hx.ne).congr (fun j => ENNReal.toReal_ofReal (hn j x))
  exact hsum.tendsto_atTop_zero

/-- The choice of disk can use arbitrary marked data. The sum over all possible
disks removes this dependence before the estimate is transferred from the base law. -/
theorem ae_tendsto_of_disk_moments {μ : Measure Ω} {z : Ω → E}
    (hz : AEMeasurable z μ) (hdom : μ.map z ≪ π)
    {K : ℕ → Type*} [∀ j, Fintype (K j)] (err : ∀ j, K j → E → ℝ)
    (hi : ∀ j k, Integrable (fun x => (err j k x) ^ 2) π)
    (hs : Summable (fun j => ∑ k, ∫ x, (err j k x) ^ 2 ∂π))
    {Y : ℕ → Ω → ℝ} {X : Ω → ℝ}
    (hchoice : ∀ j, ∀ᵐ ω ∂μ, ∃ k, |Y j ω - X ω| ≤ |err j k (z ω)|) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => Y j ω) atTop (𝓝 (X ω)) := by
  let S (j : ℕ) (x : E) := ∑ k, (err j k x) ^ 2
  have hiS (j) : Integrable (S j) π := integrable_finsetSum _ (fun k _ => hi j k)
  have hnS (j x) : 0 ≤ S j x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsS : Summable (fun j => ∫ x, S j x ∂π) :=
    hs.congr fun j => (integral_finsetSum _ (fun k _ => hi j k)).symm
  have hzero := ae_zero_of_summable_masses hiS hnS hsS
  filter_upwards [ae_of_ae_map hz (hzero.filter_mono hdom.ae_le), ae_all_iff.mpr hchoice]
    with ω hω he
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hω.eventually_lt_const (pow_pos hε 2)] with j hj
  obtain ⟨k, hk⟩ := he j
  rw [Real.dist_eq]
  apply lt_of_not_ge
  intro hbad
  have hle : ε ^ 2 ≤ (err j k (z ω)) ^ 2 :=
    sq_le_sq.mpr ((abs_of_pos hε).le.trans (hbad.trans hk))
  exact hj.not_ge (hle.trans (Finset.single_le_sum
    (f := fun l => (err j l (z ω)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)))

/-- In two dimensions there are at most `A * 4^j` candidate labels, while the
second moment of each field test is at most `B * 2^(-4j)`. The resulting
geometric series alone suffices for recovery. -/
theorem summable_disk_moments {K : ℕ → Type*} [∀ j, Fintype (K j)]
    (err : ∀ j, K j → E → ℝ) {A B : ℝ} (hB : 0 ≤ B)
    (hcard : ∀ j, (Fintype.card (K j) : ℝ) ≤ A * 4 ^ j)
    (hvar : ∀ j k, ∫ x, (err j k x) ^ 2 ∂π ≤ B * (1 / 16) ^ j) :
    Summable (fun j => ∑ k, ∫ x, (err j k x) ^ 2 ∂π) := by
  have hg : Summable (fun j : ℕ => (1 / 4 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun j =>
    Finset.sum_nonneg fun k _ => integral_nonneg (fun x => sq_nonneg _)) ?_ (hg.mul_left (A * B))
  intro j
  calc
    _ ≤ ∑ _k : K j, B * (1 / 16 : ℝ) ^ j := Finset.sum_le_sum (fun k _ => hvar j k)
    _ = (Fintype.card (K j) : ℝ) * (B * (1 / 16) ^ j) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (A * 4 ^ j) * (B * (1 / 16) ^ j) :=
      mul_le_mul_of_nonneg_right (hcard j) (by positivity)
    _ = A * B * (1 / 4) ^ j := by
      rw [mul_mul_mul_comm, ← mul_pow]
      norm_num

end VanishingErrors

/-- It suffices for the countably many real coordinates determining the base to
be recoverable in measure. Different coordinates may use different almost sure
subsequences. In particular no common exceptional set over all spatial points
is needed. -/
theorem revealed_of_countable_tests {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {base : MeasurableSpace Ω} {ι : Type*} [Countable ι] (X : Ω → ι → ℝ)
    (Y : ι → ℕ → Ω → ℝ) (ha : ∀ i, StronglyAdapted ℱ (Y i))
    (ht : ∀ i, TendstoInMeasure μ (Y i) atTop (fun ω => X ω i))
    (hgen : base ≤ (inferInstance : MeasurableSpace (ι → ℝ)).comap X)
    {p : Ω → ℝ} (hp : StronglyMeasurable[base] p) :
    AEStronglyMeasurable[⨆ j, ℱ j] p μ := by
  choose N _ hN using fun i => (ht i).exists_seq_tendsto_ae
  let Z : Ω → ι → ℝ := fun ω i => limsup (fun n => Y i (N i n) ω) atTop
  have hZ : Measurable[⨆ j, ℱ j] Z := by
    refine @Measurable.of_eval Ω ι (fun _ => ℝ) (⨆ j, ℱ j) _ Z ?_
    intro i
    exact Measurable.limsup (fun n =>
      (ha i (N i n)).measurable.mono (le_iSup (fun j => ℱ j) (N i n)) le_rfl)
  have he : X =ᵐ[μ] Z := by
    filter_upwards [ae_all_iff.mpr hN] with ω hω
    exact funext fun i => (hω i).limsup_eq.symm
  obtain ⟨F, hF, rfl⟩ := (hp.mono hgen).exists_eq_measurable_comp
  exact ⟨F ∘ Z, hF.comp_measurable hZ, he.mono fun _ h => congrArg F h⟩

/-! ## Conditional means before and after assigning labels -/

section ObservedLabels

variable {μ : Measure Ω} [IsFiniteMeasure μ] {base hidden : MeasurableSpace Ω}
  {q : Ω → ℝ}

/-- A label event whose conditional probability given the unlabelled data
depends only on `base` cannot change the projection of `q` on any base event. -/
theorem setIntegral_inter_eq_of_label (hbh : base ≤ hidden) (hh : hidden ≤ m0)
    (hq : Integrable q μ) (hqm : AEStronglyMeasurable[hidden] q μ)
    {u s : Set Ω} (hu : MeasurableSet[m0] u) (hs : MeasurableSet[base] s)
    (hlabel : AEStronglyMeasurable[base] (μ[u.indicator (fun _ => (1 : ℝ)) | hidden]) μ) :
    ∫ ω in s ∩ u, q ω ∂μ = ∫ ω in s ∩ u, μ[q | base] ω ∂μ := by
  let v := u.indicator (fun _ => (1 : ℝ))
  let w := μ[v | hidden]
  have hv : Integrable v μ := (integrable_const _).indicator hu
  have pull (g : Ω → ℝ) (hgi : Integrable g μ) (hgm : AEStronglyMeasurable[hidden] g μ) :
      Integrable (w * g) μ ∧ (∫ ω in s ∩ u, g ω ∂μ) = ∫ ω in s, (w * g) ω ∂μ := by
    have hvq : v * g = u.indicator g := by
      ext ω
      by_cases hω : ω ∈ u <;> simp [v, hω]
    have hvg : Integrable (v * g) μ := hvq.symm ▸ hgi.indicator hu
    have he := condExp_mul_of_aestronglyMeasurable_right hgm hvg hv
    refine ⟨integrable_condExp.congr he, ?_⟩
    rw [← setIntegral_indicator hu, ← hvq, ← setIntegral_condExp hh hvg (hbh _ hs)]
    exact integral_congr_ae (ae_restrict_of_ae he)
  obtain ⟨hwi, hwe⟩ := pull q hq hqm
  have hp := (pull (μ[q | base]) integrable_condExp
    (stronglyMeasurable_condExp.mono hbh).aestronglyMeasurable).2
  rw [hwe, hp, ← setIntegral_condExp (hbh.trans hh) hwi hs]
  exact integral_congr_ae (ae_restrict_of_ae
    (condExp_mul_of_aestronglyMeasurable_left hlabel hwi hq))

/-- Slice a set in the join of a base σ-field and a discrete label into one
base event for each possible label value. -/
theorem exists_label_slices {ι : Type*} (L : Ω → ι) {s : Set Ω}
    (hs : MeasurableSet[base ⊔ (⊤ : MeasurableSpace ι).comap L] s) :
    ∃ E : ι → Set Ω, (∀ k, MeasurableSet[base] (E k)) ∧ s = ⋃ k, E k ∩ {ω | L ω = k} := by
  have hp : MeasurableSet[(base.prod ⊤).comap (fun ω => (id ω, L ω))] s := by
    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.comap_id]
    exact hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hp
  refine ⟨fun k => (fun ω => (ω, k)) ⁻¹' t, fun k => ?_, ?_⟩
  · exact @measurable_prodMk_right Ω ι base ⊤ k _ ht
  · ext ω
    rw [Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨L ω, h, rfl⟩
    · rintro ⟨k, hk, (he : L ω = k)⟩
      subst k
      exact hk

/-- Conditional projection is unchanged by any countable label history whose
conditional probabilities depend only on the visible base data. -/
theorem setIntegral_eq_of_countable_labels {ι : Type*} [Countable ι] (L : Ω → ι)
    (hbh : base ≤ hidden) (hh : hidden ≤ m0)
    (hq : Integrable q μ) (hqm : AEStronglyMeasurable[hidden] q μ)
    (hL : ∀ k, MeasurableSet[m0] {ω | L ω = k})
    (hlabel : ∀ k, AEStronglyMeasurable[base]
      (μ[({ω | L ω = k} : Set Ω).indicator (fun _ => (1 : ℝ)) | hidden]) μ)
    {s : Set Ω} (hs : MeasurableSet[base ⊔ (⊤ : MeasurableSpace ι).comap L] s) :
    ∫ ω in s, q ω ∂μ = ∫ ω in s, μ[q | base] ω ∂μ := by
  obtain ⟨E, hE, rfl⟩ := exists_label_slices L hs
  let T (k : ι) := E k ∩ {ω | L ω = k}
  have hT (k) : MeasurableSet[m0] (T k) := ((hbh.trans hh) _ (hE k)).inter (hL k)
  have hdis : Pairwise (Function.onFun Disjoint T) := by
    intro k l hkl
    exact Set.disjoint_left.mpr fun ω h₁ h₂ =>
      hkl ((show L ω = k from h₁.2).symm.trans h₂.2)
  rw [integral_iUnion hT hdis hq.integrableOn, integral_iUnion hT hdis
    integrable_condExp.integrableOn]
  exact tsum_congr fun k => setIntegral_inter_eq_of_label hbh hh hq hqm
    (hL k) (hE k) (hlabel k)

/-- `hidden` is the complete unlabelled information, including `q`.
`base` records the mark and the underlying fields. At level `j`, `L j` can be
the entire finite label history. Its assignment probabilities depend only on
the base data. No independence between different levels is assumed. -/
structure LabelObservation (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (base hidden : MeasurableSpace Ω) where
  base_le : base ≤ hidden
  hidden_le : hidden ≤ m0
  ι : ℕ → Type*
  countable : ∀ j, Countable (ι j)
  L : ∀ j, Ω → ι j
  measurable : ∀ j k, MeasurableSet[m0] {ω | L j ω = k}
  observed : ∀ j, ℱ j ≤ base ⊔ (⊤ : MeasurableSpace (ι j)).comap (L j)
  probabilities : ∀ j k, AEStronglyMeasurable[base]
    (μ[({ω | L j ω = k} : Set Ω).indicator (fun _ => (1 : ℝ)) | hidden]) μ

namespace LabelObservation

variable {ℱ : Filtration ℕ m0} (A : LabelObservation μ ℱ base hidden)

include A in
theorem slope_step (hq : Integrable q μ) (hqm : AEStronglyMeasurable[hidden] q μ)
    (j : ℕ) : μ[μ[q | base] | ℱ j] =ᵐ[μ] slope μ ℱ q j := by
  have : Countable (A.ι j) := A.countable j
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le j) hq
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro s hs _
  rw [setIntegral_condExp (ℱ.le j) integrable_condExp hs]
  exact (setIntegral_eq_of_countable_labels (A.L j) A.base_le A.hidden_le hq hqm
    (A.measurable j) (A.probabilities j) (A.observed j _ hs)).symm

include A in
/-- Revealing the base slope up to null sets suffices for almost sure
convergence to the conditional expectation before assigning labels. -/
theorem ae_tendsto_base (hq : Integrable q μ) (hqm : AEStronglyMeasurable[hidden] q μ)
    (hreveal : AEStronglyMeasurable[⨆ j, ℱ j] (μ[q | base]) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => slope μ ℱ q j ω) atTop (𝓝 (μ[q | base] ω)) := by
  have he : ∀ᵐ ω ∂μ, ∀ j, μ[μ[q | base] | ℱ j] ω = slope μ ℱ q j ω :=
    ae_all_iff.mpr (A.slope_step hq hqm)
  have hle : (⨆ j, ℱ j) ≤ m0 := iSup_le fun j => ℱ.le j
  filter_upwards [tendsto_ae_condExp (μ := μ) (ℱ := ℱ) (μ[q | base]),
    condExp_of_aestronglyMeasurable' hle hreveal integrable_condExp, he] with ω ht hr heω
  rw [← hr]
  exact ht.congr heω

include A in
theorem slopeLimit_eq (hq : Integrable q μ) (hqm : AEStronglyMeasurable[hidden] q μ)
    (hreveal : AEStronglyMeasurable[⨆ j, ℱ j] (μ[q | base]) μ) :
    slopeLimit μ ℱ q =ᵐ[μ] μ[q | base] := by
  filter_upwards [ae_tendsto_slope μ ℱ q, A.ae_tendsto_base hq hqm hreveal] with ω ht h
  exact tendsto_nhds_unique ht h

end LabelObservation

end ObservedLabels

/-- Express a conditional assignment probability by checking its masses on
the unlabelled events. -/
theorem label_probability_of_masses {μ : Measure Ω} [IsFiniteMeasure μ]
    {hidden : MeasurableSpace Ω} (hh : hidden ≤ m0)
    {u : Set Ω} (hu : MeasurableSet[m0] u) {w : Ω → ℝ}
    (hw : Integrable w μ) (hwm : AEStronglyMeasurable[hidden] w μ)
    (mass : ∀ s, MeasurableSet[hidden] s → μ.real (s ∩ u) = ∫ ω in s, w ω ∂μ) :
    w =ᵐ[μ] μ[u.indicator (fun _ => (1 : ℝ)) | hidden] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hh
    ((integrable_const _).indicator hu) (fun _ _ _ => hw.integrableOn) ?_ hwm
  intro s hs _
  rw [setIntegral_indicator hu, setIntegral_const, smul_eq_mul, mul_one]
  exact (mass s hs).symm

section LabelExtension

variable {Ξ : Type*} {G : MeasurableSpace Ξ} [mΞ : MeasurableSpace Ξ]
  {μ : Measure Ω} [IsFiniteMeasure μ]
  {ν : Measure Ξ} [IsFiniteMeasure ν] {π : Ω → Ξ}
  {Q : Ξ → ℝ}

/-- Forgetting the auxiliary labels commutes with projection on an unlabelled
σ-field. This identifies the conditional mean on the extension with the one
defined under the original marked law. -/
theorem condExp_pullback (hπ : Measurable[m0, mΞ] π) (hmap : μ.map π = ν)
    (hG : G ≤ mΞ) (hQ : Integrable Q ν) :
    μ[Q ∘ π | G.comap π] =ᵐ[μ] (ν[Q | G]) ∘ π := by
  have hi : Integrable Q (μ.map π) := hmap.symm ▸ hQ
  have hp : Integrable (ν[Q | G]) (μ.map π) := hmap.symm ▸ integrable_condExp
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq
    ((MeasurableSpace.comap_mono hG).trans hπ.comap_le) (hi.comp_measurable hπ)
    (fun _ _ _ => (hp.comp_measurable hπ).integrableOn) ?_
    (stronglyMeasurable_condExp.comp_measurable (@comap_measurable Ω Ξ G π)).aestronglyMeasurable
  rintro _ ⟨s, hs, rfl⟩ _
  simp only [Function.comp_apply]
  rw [← setIntegral_map (hG _ hs) hp.aestronglyMeasurable hπ.aemeasurable,
    ← setIntegral_map (hG _ hs) hi.aestronglyMeasurable hπ.aemeasurable,
    hmap, setIntegral_condExp hG hQ hs]

omit [IsFiniteMeasure ν] in
/-- The pushforward formula for the mass of a fixed history supplies its
conditional probability given the unlabelled variables. -/
theorem label_probability_of_atom_law (hπ : Measurable π) (hmap : μ.map π = ν)
    {u : Set Ω} (hu : MeasurableSet u) {w : Ξ → ℝ} (hw : Integrable w ν)
    (hn : 0 ≤ᵐ[ν] w) (hwm : StronglyMeasurable w)
    (huLaw : (μ.restrict u).map π = ν.withDensity (fun x => ENNReal.ofReal (w x))) :
    w ∘ π =ᵐ[μ] μ[u.indicator (fun _ => (1 : ℝ)) | mΞ.comap π] := by
  have hi : Integrable w (μ.map π) := hmap.symm ▸ hw
  refine label_probability_of_masses hπ.comap_le hu (hi.comp_measurable hπ)
    (hwm.comp_measurable (comap_measurable π)).aestronglyMeasurable ?_
  rintro _ ⟨s, hs, rfl⟩
  simp only [Function.comp_apply]
  rw [← setIntegral_map hs hi.aestronglyMeasurable hπ.aemeasurable,
    hmap, measureReal_def, ← Measure.restrict_apply (hπ hs), ← Measure.map_apply hπ hs, huLaw,
    withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hw.integrableOn
      (ae_restrict_of_ae hn), ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hn))]

variable {ℱ : Filtration ℕ m0}

/-- Assemble an observation system directly from the conditional weights
of the histories. A single space `Ξ` and a single marked law `ν` suffice. -/
def LabelObservation.of_atom_law (hπ : Measurable π) (hmap : μ.map π = ν)
    (hG : G ≤ mΞ) {ι : ℕ → Type*} [∀ j, Countable (ι j)]
    (L : ∀ j, Ω → ι j) (w : ∀ j, ι j → Ξ → ℝ)
    (hL : ∀ j k, MeasurableSet {ω | L j ω = k})
    (hread : ∀ j, ℱ j ≤ G.comap π ⊔ (⊤ : MeasurableSpace (ι j)).comap (L j))
    (hi : ∀ j k, Integrable (w j k) ν) (hn : ∀ j k, 0 ≤ᵐ[ν] w j k)
    (hw : ∀ j k, StronglyMeasurable[G] (w j k))
    (hlaw : ∀ j k, (μ.restrict {ω | L j ω = k}).map π =
      ν.withDensity (fun x => ENNReal.ofReal (w j k x))) :
    LabelObservation μ ℱ (G.comap π) (mΞ.comap π) where
  base_le := MeasurableSpace.comap_mono hG
  hidden_le := hπ.comap_le
  ι := ι
  countable := fun _ => inferInstance
  L := L
  measurable := hL
  observed := hread
  probabilities := fun j k =>
    ((hw j k).comp_measurable (@comap_measurable Ω Ξ G π)).aestronglyMeasurable.congr
      (label_probability_of_atom_law hπ hmap (hL j k) (hi j k) (hn j k) ((hw j k).mono hG)
        (hlaw j k))

/-- Recovery of a countable determining family identifies the terminal slope
with the conditional expectation under the unlabelled law. The approximations
`Y` may be selected using the auxiliary labels. -/
theorem LabelObservation.slopeLimit_eq_pullback
    (A : LabelObservation μ ℱ (G.comap π) (mΞ.comap π))
    (hπ : Measurable π) (hmap : μ.map π = ν) (hG : G ≤ mΞ) (hQ : Integrable Q ν)
    {ι : Type*} [Countable ι] (X : Ξ → ι → ℝ) (Y : ι → ℕ → Ω → ℝ)
    (ha : ∀ i, StronglyAdapted ℱ (Y i))
    (ht : ∀ i, TendstoInMeasure μ (Y i) atTop (fun ω => X (π ω) i))
    (hgen : G ≤ (inferInstance : MeasurableSpace (ι → ℝ)).comap X) :
    slopeLimit μ ℱ (Q ∘ π) =ᵐ[μ] (ν[Q | G]) ∘ π := by
  have hi : Integrable Q (μ.map π) := hmap.symm ▸ hQ
  have hm : AEStronglyMeasurable[mΞ.comap π] (Q ∘ π) μ := by
    obtain ⟨g, hg, he⟩ := hi.aestronglyMeasurable
    exact ⟨g ∘ π, hg.comp_measurable (comap_measurable π), ae_of_ae_map hπ.aemeasurable he⟩
  have hg : G.comap π ≤ (inferInstance : MeasurableSpace (ι → ℝ)).comap (X ∘ π) := by
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hgen
  exact (A.slopeLimit_eq (hi.comp_measurable hπ) hm
    (revealed_of_countable_tests (X ∘ π) Y ha ht hg stronglyMeasurable_condExp)).trans
      (condExp_pullback hπ hmap hG hQ)

end LabelExtension

section LabelKernel

open ProbabilityTheory

variable {Ξ Λ : Type*} {G : MeasurableSpace Ξ} [mΞ : MeasurableSpace Ξ]
  [mΛ : MeasurableSpace Λ] {ν : Measure Ξ} [IsFiniteMeasure ν]
  {κ : Kernel Ξ Λ} [IsMarkovKernel κ]
  {ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Ξ × Λ))}

/-- Given a Markov kernel, it suffices to check the history probabilities on
the original marked space and the decomposition of raw events into slices.
A bound on their densities follows from the probability law. -/
def LabelObservation.of_kernel (hG : G ≤ mΞ) {ι : ℕ → Type*} [∀ j, Countable (ι j)]
    (read : ∀ j, Λ → ι j) (w : ∀ j, ι j → Ξ → ℝ)
    (hread : ∀ j k, MeasurableSet {l | read j l = k})
    (hraw : ∀ j s, MeasurableSet[ℱ j] s → ∃ t : ι j → Set Ξ,
      (∀ k, MeasurableSet[G] (t k)) ∧ ∀ ω l, (ω, l) ∈ s ↔ ω ∈ t (read j l))
    (hn : ∀ j k ω, 0 ≤ w j k ω) (hw : ∀ j k, StronglyMeasurable[G] (w j k))
    (hp : ∀ j k, ∀ᵐ ω ∂ν, κ ω {l | read j l = k} = ENNReal.ofReal (w j k ω)) :
    LabelObservation (ν ⊗ₘ κ) ℱ (G.comap Prod.fst) (mΞ.comap Prod.fst) := by
  let L : ∀ j, Ξ × Λ → ι j := fun j x => read j x.2
  have hmap : (ν ⊗ₘ κ).map Prod.fst = ν := Measure.fst_compProd ν κ
  refine LabelObservation.of_atom_law measurable_fst hmap hG L w
    (fun j k => measurable_snd (hread j k)) ?_ ?_ (fun j k => ae_of_all _ (hn j k)) hw ?_
  · intro j s hs
    obtain ⟨t, ht, he⟩ := hraw j s hs
    have eq : s = ⋃ i, (Prod.fst ⁻¹' t i : Set (Ξ × Λ)) ∩ (L j ⁻¹' {i}) := by
      ext ⟨ω, l⟩
      rw [he, Set.mem_iUnion]
      exact ⟨fun h => ⟨read j l, h, rfl⟩, fun h => by
        obtain ⟨i, hi, (hi' : read j l = i)⟩ := h
        rwa [hi']⟩
    rw [eq]
    apply MeasurableSet.iUnion
    intro i
    have hleft : G.comap (@Prod.fst Ξ Λ) ≤
        G.comap Prod.fst ⊔ (⊤ : MeasurableSpace (ι j)).comap (L j) := le_sup_left
    have hright : (⊤ : MeasurableSpace (ι j)).comap (L j) ≤
        G.comap Prod.fst ⊔ (⊤ : MeasurableSpace (ι j)).comap (L j) := le_sup_right
    exact (hleft _ ⟨t i, ht i, rfl⟩).inter
      (hright _ ⟨{i}, MeasurableSpace.measurableSet_top, rfl⟩)
  · intro j k
    refine (integrable_const (1 : ℝ)).mono' ((hw j k).mono hG).aestronglyMeasurable ?_
    filter_upwards [hp j k] with x hx
    rw [Real.norm_of_nonneg (hn j k x)]
    exact ENNReal.ofReal_le_one.mp (hx.symm.le.trans prob_le_one)
  · intro j k
    ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
      withDensity_apply _ hs]
    change (ν ⊗ₘ κ) (s ×ˢ {l | read j l = k}) = _
    rw [Measure.compProd_apply_prod hs (hread j k)]
    exact lintegral_congr_ae (ae_restrict_of_ae (hp j k))

/-- The conditional slope under the original marked law is the terminal
slope under the extension by labels, provided the raw observations recover
a countable family generating the base information. -/
theorem LabelObservation.slopeLimit_eq_fst
    (A : LabelObservation (ν ⊗ₘ κ) ℱ (G.comap Prod.fst) (mΞ.comap Prod.fst))
    (hG : G ≤ mΞ) {Q : Ξ → ℝ} (hQ : Integrable Q ν) {ι : Type*} [Countable ι]
    (X : Ξ → ι → ℝ) (Y : ι → ℕ → Ξ × Λ → ℝ)
    (ha : ∀ i, StronglyAdapted ℱ (Y i))
    (ht : ∀ i, TendstoInMeasure (ν ⊗ₘ κ) (Y i) atTop (fun ω => X ω.1 i))
    (hgen : G ≤ (inferInstance : MeasurableSpace (ι → ℝ)).comap X) :
    slopeLimit (ν ⊗ₘ κ) ℱ (Q ∘ Prod.fst) =ᵐ[ν ⊗ₘ κ] (ν[Q | G]) ∘ Prod.fst :=
  A.slopeLimit_eq_pullback measurable_fst (Measure.fst_compProd ν κ) hG hQ X Y ha ht hgen

end LabelKernel

/-! ## The local second moment at a fixed disk -/

namespace DiskTest

open Metric
open scoped RealInnerProductSpace

private theorem parts {c : ℂ} {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (hcu : HasCompactSupport u) :
    (∫ z, u z ^ 2) = -∫ z, 2 * u z * (fderiv ℝ u z 1) * (z.re - c.re) := by
  let v := fun z : ℂ => u z ^ 2
  let x := fun z : ℂ => z.re - c.re
  have hx (z) : HasFDerivAt x Complex.reCLM z := Complex.reCLM.hasFDerivAt.sub_const _
  have dx (z) : fderiv ℝ x z 1 = 1 := by rw [(hx z).fderiv]; simp
  have dv (z) : fderiv ℝ v z 1 = 2 * u z * fderiv ℝ u z 1 := by
    unfold v
    rw [((hu.differentiable (by simp) z).hasFDerivAt.pow 2).fderiv]
    simp [two_mul]
  have cv : ContDiff ℝ 1 v := hu.pow 2
  have cx : Continuous x := Complex.continuous_re.sub continuous_const
  have hcv : HasCompactSupport v := hcu.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hd : HasCompactSupport (fun z => fderiv ℝ v z 1) :=
    (hcv.fderiv ℝ).comp_left (g := fun l : ℂ →L[ℝ] ℝ => l 1) rfl
  have h1 : Integrable (fun z => fderiv ℝ v z 1 * x z) :=
    (((cv.continuous_fderiv (by simp)).clm_apply continuous_const).mul cx)
      |>.integrable_of_hasCompactSupport hd.mul_right
  have h2 : Integrable (fun z => v z * fderiv ℝ x z 1) := by
    simp only [dx, mul_one]
    exact cv.continuous.integrable_of_hasCompactSupport hcv
  have h3 : Integrable (fun z => v z * x z) :=
    (cv.continuous.mul cx).integrable_of_hasCompactSupport hcv.mul_right
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun z _ => cv.differentiable (by simp) z) (fun z _ => (hx z).differentiableAt)
  simp only [dx, mul_one, dv] at h
  exact h

private theorem pointwise {z c : ℂ} {r : ℝ} {u : ℂ → ℝ}
    (hs : u z ≠ 0 → z ∈ closedBall c r) :
    -(2 * u z * fderiv ℝ u z 1 * (z.re - c.re)) ≤
      (1 / 2) * (u z) ^ 2 + 2 * r ^ 2 * ‖fderiv ℝ u z‖ ^ 2 := by
  by_cases he : u z = 0
  · simp only [he, mul_zero, zero_mul, neg_zero]
    positivity
  have hx : |z.re - c.re| ≤ r := by
    have h := mem_closedBall.mp (hs he)
    rw [dist_eq_norm] at h
    exact (Complex.abs_re_le_norm (z - c)).trans h
  have hd : |fderiv ℝ u z 1| ≤ ‖fderiv ℝ u z‖ := by
    simpa using (fderiv ℝ u z).le_opNorm (1 : ℂ)
  have he' : (fderiv ℝ u z 1 * (z.re - c.re)) ^ 2 ≤ (‖fderiv ℝ u z‖ * r) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_mul]
    exact (mul_le_mul hd hx (abs_nonneg _) (norm_nonneg _)).trans (le_abs_self _)
  nlinarith [sq_nonneg (u z + 2 * (fderiv ℝ u z 1 * (z.re - c.re)))]


/-- A planar Poincaré inequality with scale-independent constant. Integration
by parts in the real direction suffices. -/
theorem poincare {c : ℂ} {r : ℝ} {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (hs : Function.support u ⊆ closedBall c r) :
    (∫ z, u z ^ 2) ≤ 4 * r ^ 2 * ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
  have hz (z) (h : z ∉ closedBall c r) : u z = 0 :=
    by_contra fun he => h (hs he)
  have hcu := HasCompactSupport.intro (isCompact_closedBall c r) hz
  have hi : Integrable (fun z => u z ^ 2) :=
    (hu.continuous.memLp_of_hasCompactSupport hcu).integrable_sq
  have hd := hu.continuous_fderiv (by simp)
  have hdi : Integrable (fun z => ‖fderiv ℝ u z‖ ^ 2) :=
    (hd.norm.memLp_of_hasCompactSupport (hcu.fderiv ℝ).norm).integrable_sq
  have hl : Integrable (fun z => -(2 * u z * fderiv ℝ u z 1 * (z.re - c.re))) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (((continuous_const.mul hu.continuous).mul (hd.clm_apply continuous_const)).mul
        (Complex.continuous_re.sub continuous_const)).neg
    · exact HasCompactSupport.intro (isCompact_closedBall c r) fun z h => by simp [hz z h]
  have h := integral_mono hl ((hi.const_mul (1 / 2 : ℝ)).add (hdi.const_mul (2 * r ^ 2)))
    (fun z => pointwise (z := z) (u := u) (c := c) (r := r) fun he => hs he)
  simp only [Pi.add_apply] at h
  rw [integral_neg, ← parts hu hcu, integral_add (hi.const_mul _) (hdi.const_mul _),
    integral_const_mul, integral_const_mul] at h
  linarith


private theorem pair {μ : Measure ℂ} {u v : ℂ → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ⟪hu.toLp u, hv.toLp v⟫ = ∫ z, u z * v z ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with z h k
  simp only [h, k, RCLike.inner_apply', conj_trivial]

/-- The fourth power of the radius comes from the product of the disk area
and the Poincaré constant. -/
theorem pairing_sq {c : ℂ} {r C : ℝ} (hr : 0 ≤ r) {f u : ℂ → ℝ}
    (hf : Measurable f) (hC : ∀ z, |f z| ≤ C) (hu : ContDiff ℝ 1 u)
    (hs : Function.support u ⊆ closedBall c r) :
    (∫ z, u z * f z) ^ 2 ≤
      4 * Real.pi * C ^ 2 * r ^ 4 * ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
  let s := closedBall c r
  let ρ := (volume : Measure ℂ).restrict s
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hz (z) (h : z ∉ s) : u z = 0 := by_contra fun he => h (hs he)
  have hcu := HasCompactSupport.intro (isCompact_closedBall c r) hz
  have hU : MemLp u 2 ρ := hu.continuous.memLp_of_hasCompactSupport hcu
  have hF : MemLp f 2 ρ := memLp_of_bounded
    (ae_of_all _ fun z => abs_le.mp (hC z)) hf.aestronglyMeasurable 2
  have hcs : (∫ z, u z * f z ∂ρ) ^ 2 ≤
      (∫ z, u z ^ 2 ∂ρ) * ∫ z, f z ^ 2 ∂ρ := by
    simpa only [pair hU hF, pair hU hU, pair hF hF, sq] using
      real_inner_mul_inner_self_le (hU.toLp u) (hF.toLp f)
  have hh : ∫ z, f z ^ 2 ∂ρ ≤ r ^ 2 * Real.pi * C ^ 2 := by
    refine (integral_mono hF.integrable_sq (integrable_const (C ^ 2))
      (fun z => sq_le_sq.mpr ((hC z).trans (le_abs_self C)))).trans_eq ?_
    change (∫ _ in closedBall c r, C ^ 2) = _
    rw [setIntegral_const, measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi,
      smul_eq_mul]
  have he : (∫ z, u z ^ 2 ∂ρ) = ∫ z, u z ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => by simp [hz z h]
  have he' : (∫ z, u z * f z ∂ρ) = ∫ z, u z * f z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => by simp [hz z h]
  rw [he, he'] at hcs
  refine hcs.trans ((mul_le_mul (poincare hu hs) hh
    (integral_nonneg fun _ => sq_nonneg _) ?_).trans_eq (by ring))
  exact (integral_nonneg fun _ => sq_nonneg _).trans (poincare hu hs)


variable {E : Type*} [MeasurableSpace E] {π : Measure E} {e : E → ℝ}
    {f : ℂ → ℝ} {c : ℂ} {r C : ℝ}

/-- A disk component tested against `f`. The dense test functions are
represented directly in L² of the unmarked base law, so the Hilbert space
can vary with the disk. Either sign of a disk component is allowed by
changing the sign of `f`. -/
def Represented (π : Measure E) (e : E → ℝ) (f : ℂ → ℝ) (c : ℂ) (r : ℝ) : Prop :=
  ∃ (g : Lp ℝ 2 π) (s : Set (Lp ℝ 2 π)), e =ᵐ[π] g ∧ g ∈ closure s ∧
    ∀ h ∈ s, ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ Function.support u ⊆ closedBall c r ∧
      (∫ z, ‖fderiv ℝ u z‖ ^ 2) ≤ ‖h‖ ^ 2 ∧ ⟪h, g⟫ = ∫ z, u z * f z

/-- The usual isonormal realization of a zero-boundary field supplies the
preceding representation directly. -/
theorem Represented.of_isometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : H →ₗᵢ[ℝ] Lp ℝ 2 π) (g : H) (he : e =ᵐ[π] W g)
    {s : Set H} (hs : Dense s) (u : H → ℂ → ℝ)
    (hu : ∀ h ∈ s, ContDiff ℝ 1 (u h))
    (hsub : ∀ h ∈ s, Function.support (u h) ⊆ closedBall c r)
    (hen : ∀ h ∈ s, (∫ z, ‖fderiv ℝ (u h) z‖ ^ 2) ≤ ‖h‖ ^ 2)
    (hpair : ∀ h ∈ s, ⟪h, g⟫ = ∫ z, u h z * f z) :
    Represented π e f c r := by
  refine ⟨W g, W '' s, he, image_closure_subset_closure_image W.continuous ⟨g, hs g, rfl⟩, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨u h, hu h hh, hsub h hh, by rw [W.norm_map]; exact hen h hh,
    (W.inner_map_map h g).trans (hpair h hh)⟩

theorem Represented.integrable (h : Represented π e f c r) :
    Integrable (fun t => e t ^ 2) π := by
  obtain ⟨g, -, he, -, -⟩ := h
  exact (Lp.memLp g).integrable_sq.congr (he.symm.pow_const 2)

/-- Transfer the deterministic estimate to the second moment of the field
test by continuity on the closed span of the smooth Dirichlet tests. -/
theorem Represented.second_moment (h : Represented π e f c r)
    (hr : 0 ≤ r) (hf : Measurable f) (hC : ∀ z, |f z| ≤ C) :
    ∫ t, e t ^ 2 ∂π ≤ 4 * Real.pi * C ^ 2 * r ^ 4 := by
  obtain ⟨g, s, he, hg, htest⟩ := h
  let D := 4 * Real.pi * C ^ 2 * r ^ 4
  have hn : 0 ≤ D := by unfold D; positivity
  have hi : (∫ t, e t ^ 2 ∂π) = ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [he] with t ht
    simp only [ht, Real.inner_apply, sq]
  rw [hi]
  let U := {h : Lp ℝ 2 π | ⟪h, g⟫ ^ 2 ≤ D * ‖h‖ ^ 2}
  have incl : s ⊆ U := by
    intro h hh
    obtain ⟨u, hu, hsub, hen, hpair⟩ := htest h hh
    change ⟪h, g⟫ ^ 2 ≤ D * ‖h‖ ^ 2
    rw [hpair]
    exact (pairing_sq hr hf hC hu hsub).trans (mul_le_mul_of_nonneg_left hen hn)
  have closed : IsClosed U := isClosed_le (by fun_prop) (by fun_prop)
  have h : ⟪g, g⟫ ^ 2 ≤ D * ‖g‖ ^ 2 := closure_minimal incl closed hg
  by_cases hz : g = 0
  · simpa [hz] using hn
  rw [real_inner_self_eq_norm_sq, sq (‖g‖ ^ 2)] at h
  exact le_of_mul_le_mul_right h (pow_pos (norm_pos_iff.mpr hz) _)


end DiskTest


/-! ## Recovery from the chosen disk and its exterior fields -/

section ExteriorRecovery

variable {E ι L : Type*} [mE : MeasurableSpace E] {π : Measure E}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} {B : Ω → E} {T : E → ι → ℝ}

/-- The exterior test on the currently selected disk must be visible. The
second moment is taken before marking, for each fixed disk and fixed test.
The index set may contain both fields and any exactly observed coordinates. -/
structure ExteriorTests (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (π : Measure E) (B : Ω → E) (T : E → ι → ℝ) (L : Type*) where
  K : ℕ → Finset L
  pick : ℕ → Ω → L
  possible : ∀ᵐ ω ∂μ, ∀ j, pick j ω ∈ K j
  A : ℝ
  count : ∀ j, ((K j).card : ℝ) ≤ A * 4 ^ j
  exterior : ℕ → L → E → ι → ℝ
  observed : ∀ i, StronglyAdapted ℱ (fun j ω => exterior j (pick j ω) (B ω) i)
  integrable : ∀ i j k, k ∈ K j →
    Integrable (fun t => (exterior j k t i - T t i) ^ 2) π
  moments : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k, k ∈ K j →
    ∫ t, (exterior j k t i - T t i) ^ 2 ∂π ≤ C * (1 / 16) ^ j

/-- Build the exterior recovery hypotheses from zero-boundary disk
components. The test bound can depend on the test, and the enlargement
is fixed before the level tends to infinity. -/
def ExteriorTests.of_dirichlet (K : ℕ → Finset L) (pick : ℕ → Ω → L)
    (hpossible : ∀ᵐ ω ∂μ, ∀ j, pick j ω ∈ K j)
    {A : ℝ} (hcount : ∀ j, ((K j).card : ℝ) ≤ A * 4 ^ j)
    (exterior : ℕ → L → E → ι → ℝ)
    (hobs : ∀ i, StronglyAdapted ℱ (fun j ω => exterior j (pick j ω) (B ω) i))
    (center : ℕ → L → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (f : ι → ℂ → ℝ) (hf : ∀ i, Measurable (f i)) (hb : ∀ i, ∃ C, ∀ z, |f i z| ≤ C)
    (hrepr : ∀ i j k, k ∈ K j → DiskTest.Represented π
      (fun t => exterior j k t i - T t i) (f i) (center j k) (R / 2 ^ j)) :
    ExteriorTests μ ℱ π B T L where
  K := K
  pick := pick
  possible := hpossible
  A := A
  count := hcount
  exterior := exterior
  observed := hobs
  integrable i j k hk := (hrepr i j k hk).integrable
  moments := by
    intro i
    obtain ⟨C, hC⟩ := hb i
    refine ⟨4 * Real.pi * C ^ 2 * R ^ 4, by positivity, ?_⟩
    intro j k hk
    refine ((hrepr i j k hk).second_moment (by positivity) (hf i) hC).trans_eq ?_
    rw [div_pow, ← pow_mul, mul_comm j 4, pow_mul, mul_div_assoc',
      div_eq_mul_inv, one_div, inv_pow]
    norm_num

namespace ExteriorTests

variable (D : ExteriorTests μ ℱ π B T L)

/-- Simultaneous almost sure recovery of the countable family, under any
marked law with absolutely continuous base marginal. -/
theorem ae_tendsto [Countable ι] (hB : AEMeasurable B μ) (hdom : μ.map B ≪ π) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => D.exterior j (D.pick j ω) (B ω)) atTop (𝓝 (T (B ω))) := by
  simp only [tendsto_pi_nhds, ae_all_iff]
  intro i
  obtain ⟨C, hC, hv⟩ := D.moments i
  let err (j : ℕ) (k : D.K j) (t : E) := D.exterior j k t i - T t i
  have hc : ∀ j, (Fintype.card (D.K j) : ℝ) ≤ D.A * 4 ^ j := by
    simpa only [Fintype.card_coe] using D.count
  refine ae_tendsto_of_disk_moments hB hdom err
    (fun j k => D.integrable i j k k.property)
    (summable_disk_moments err hC hc (fun j k => hv j k k.property)) ?_
  intro j
  filter_upwards [D.possible] with ω hω
  exact ⟨⟨D.pick j ω, hω j⟩, le_rfl⟩

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [mZ : MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] [Countable ι]

include D in
/-- The selected centers recover the mark. The same sequence of raw levels
recovers every observable determined by the mark and the countable tests.
The observable can be merely measurable, with no continuity assumption. -/
theorem revealed (hB : AEMeasurable B μ) (hdom : μ.map B ≪ π)
    {X : Ω → Z} {center : ℕ → Ω → Z}
    (hc : StronglyAdapted ℱ center)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun j => center j ω) atTop (𝓝 (X ω)))
    {base : MeasurableSpace Ω}
    (hgen : base ≤ mZ.comap X ⊔ (inferInstance : MeasurableSpace (ι → ℝ)).comap (T ∘ B))
    {f : Ω → ℝ} (hf : StronglyMeasurable[base] f) :
    AEStronglyMeasurable[⨆ j, ℱ j] f μ := by
  let U (j : ℕ) (ω : Ω) := (center j ω, D.exterior j (D.pick j ω) (B ω))
  have hm (j) : StronglyMeasurable[⨆ i, ℱ i] (U j) := by
    have he : Measurable[ℱ j] (fun ω => D.exterior j (D.pick j ω) (B ω)) :=
      @Measurable.of_eval Ω ι (fun _ => ℝ) (ℱ j) _ _ (fun i => (D.observed i j).measurable)
    exact ((hc j).measurable.prodMk he).stronglyMeasurable.mono (le_iSup (fun i => ℱ i) j)
  rw [← MeasurableSpace.comap_prodMk] at hgen
  obtain ⟨F, hF, rfl⟩ := (hf.mono hgen).exists_eq_measurable_comp
  let V (ω : Ω) := limUnder atTop (fun j => U j ω)
  have hv : StronglyMeasurable[⨆ i, ℱ i] V := by
    let : MeasurableSpace Ω := ⨆ i, ℱ i
    exact StronglyMeasurable.limUnder hm
  refine ⟨F ∘ V, hF.comp_measurable hv.measurable, ?_⟩
  filter_upwards [ht, D.ae_tendsto hB hdom] with ω hω he
  exact congrArg F (hω.prodMk_nhds he).limUnder_eq.symm

end ExteriorTests

end ExteriorRecovery


section SlopeRecovery

open ProbabilityTheory

variable {Ξ Λ E Z ι L : Type*} {G : MeasurableSpace Ξ} [mΞ : MeasurableSpace Ξ]
  [mΛ : MeasurableSpace Λ] {ν : Measure Ξ} [IsFiniteMeasure ν]
  {κ : Kernel Ξ Λ} [IsMarkovKernel κ]
  {ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Ξ × Λ))}
  [mE : MeasurableSpace E] {π : Measure E} {B : Ξ → E} {T : E → ι → ℝ}
  [TopologicalSpace Z] [PolishSpace Z] [mZ : MeasurableSpace Z] [BorelSpace Z]
  [Nonempty Z] [Countable ι] {X : Ξ → Z} {center : ℕ → Ξ × Λ → Z}
  {Q : Ξ → ℝ}

/-- Identification of the terminal slope from the marked law, countable
exterior tests and the disk centers. The auxiliary labels need no independence
from one another, only the history probabilities in the observation system. -/
theorem LabelObservation.slopeLimit_eq_of_exterior
    (A : LabelObservation (ν ⊗ₘ κ) ℱ (G.comap Prod.fst) (mΞ.comap Prod.fst))
    (D : ExteriorTests (ν ⊗ₘ κ) ℱ π (B ∘ Prod.fst) T L)
    (hQ : Integrable Q ν) (hG : G ≤ mΞ) (hB : Measurable B) (hdom : ν.map B ≤ π)
    (hc : StronglyAdapted ℱ center)
    (ht : ∀ᵐ ω ∂(ν ⊗ₘ κ), Tendsto (fun j => center j ω) atTop (𝓝 (X ω.1)))
    (hgen : G ≤ mZ.comap X ⊔ (inferInstance : MeasurableSpace (ι → ℝ)).comap (T ∘ B)) :
    slopeLimit (ν ⊗ₘ κ) ℱ (Q ∘ Prod.fst) =ᵐ[ν ⊗ₘ κ] (ν[Q | G]) ∘ Prod.fst := by
  have hmap : (ν ⊗ₘ κ).map Prod.fst = ν := Measure.fst_compProd ν κ
  have hi : Integrable Q ((ν ⊗ₘ κ).map Prod.fst) := hmap.symm ▸ hQ
  have hm : AEStronglyMeasurable[mΞ.comap Prod.fst] (Q ∘ Prod.fst) (ν ⊗ₘ κ) := by
    obtain ⟨g, hg, he⟩ := hi.aestronglyMeasurable
    exact ⟨g ∘ Prod.fst, hg.comp_measurable (comap_measurable _),
      ae_of_ae_map measurable_fst.aemeasurable he⟩
  have hb : (ν ⊗ₘ κ).map (B ∘ Prod.fst) ≪ π := by
    rw [← Measure.map_map hB measurable_fst, hmap]
    exact Measure.absolutelyContinuous_of_le hdom
  have hg : G.comap (@Prod.fst Ξ Λ) ≤ mZ.comap (X ∘ Prod.fst) ⊔
      (inferInstance : MeasurableSpace (ι → ℝ)).comap (T ∘ (B ∘ Prod.fst)) := by
    have h := MeasurableSpace.comap_mono (g := @Prod.fst Ξ Λ) hgen
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
      MeasurableSpace.comap_comp] at h
    exact h
  have hr := D.revealed (hB.comp measurable_fst).aemeasurable hb hc ht hg
    (stronglyMeasurable_condExp (f := Q ∘ Prod.fst) (μ := ν ⊗ₘ κ))
  exact (A.slopeLimit_eq (hi.comp_measurable measurable_fst) hm hr).trans
    (condExp_pullback measurable_fst hmap hG hQ)


/-- On a standard Borel base, a measurable family of tests separating
samples already generates the base σ-field. In particular the family may
consist of the aperture and the evaluations of the two fields. -/
theorem LabelObservation.slopeLimit_eq_of_separation [StandardBorelSpace E]
    (A : LabelObservation (ν ⊗ₘ κ) ℱ ((mZ.comap X ⊔ mE.comap B).comap Prod.fst)
      (mΞ.comap Prod.fst))
    (D : ExteriorTests (ν ⊗ₘ κ) ℱ π (B ∘ Prod.fst) T L)
    (hQ : Integrable Q ν) (hX : Measurable X) (hB : Measurable B) (hdom : ν.map B ≤ π)
    (hT : Measurable T) (hsep : Function.Injective T)
    (hc : StronglyAdapted ℱ center)
    (ht : ∀ᵐ ω ∂(ν ⊗ₘ κ), Tendsto (fun j => center j ω) atTop (𝓝 (X ω.1))) :
    slopeLimit (ν ⊗ₘ κ) ℱ (Q ∘ Prod.fst) =ᵐ[ν ⊗ₘ κ]
      (ν[Q | mZ.comap X ⊔ mE.comap B]) ∘ Prod.fst := by
  refine A.slopeLimit_eq_of_exterior D hQ (sup_le hX.comap_le hB.comap_le) hB hdom hc ht ?_
  rw [← MeasurableSpace.comap_comp, (hT.measurableEmbedding hsep).comap_eq]


end SlopeRecovery

end Peres

end
