import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Observe

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace LoopObs

variable {d k : ℕ} {F : ℕ → Path d → ℝ} {D : Set (Y d)}

def Good (f : Path d → ℝ) : Prop :=
  Measurable f ∧ (∀ p, |f p| ≤ 1) ∧
  (∀ p q : Path d, ∀ u : ℝ, 0 ≤ u → (∀ t i, |p t i - q t i| ≤ u) →
    |f p - f q| ≤ u) ∧ ∀ p, f (clamped k p) = f p

def far (σ : ℚ → ℚ) (η : ℝ) : Set (Path d) :=
  {p | ∃ q : ℚ, ∃ i, η < |p q i - p (σ q) i|}

def Suited (P : ℕ → ProbabilityMeasure (Path d)) :=
  ∀ η : ℝ, 0 < η → ∃ σ : ℚ → ℚ, (Set.range σ).Finite ∧
    ∀ᶠ i in atTop, (P i : Measure (Path d)).real (far σ η) ≤ η

lemma far_open (σ : ℚ → ℚ) (η : ℝ) : IsOpen (far (d:=d) σ η) := by
  unfold far
  simp only [Set.ofPred_exists]
  exact isOpen_iUnion fun q => isOpen_iUnion fun i =>
    isOpen_lt continuous_const (by fun_prop)

private lemma transfer {σ : ℚ → ℚ} {η : ℝ} (hη : 0 < η)
    {P : ProbabilityMeasure (Path d)} {Pn : ℕ → ProbabilityMeasure (Path d)}
    (hP : Tendsto Pn atTop (𝓝 P))
    (h : ∀ᶠ i in atTop, (Pn i : Measure (Path d)).real (far σ η) ≤ η) :
    (P : Measure (Path d)).real (far σ η) ≤ η := by
  have he : ∀ᶠ i in atTop, (Pn i : Measure (Path d)) (far σ η) ≤ ENNReal.ofReal η := by
    filter_upwards [h] with i hi
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le).2 hi
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le).1
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP (far_open σ η)).trans ?_
  simpa using (liminf_le_liminf he)

def grid (F : ℕ → Path d → ℝ) (σ : ℚ → ℚ) (k : ℕ) (p : Path d) := F k (p ∘ σ)

lemma cont_grid (hF : Good (k:=k) (F k)) {σ : ℚ → ℚ} (hs : (Set.range σ).Finite) :
    Continuous (grid F σ k) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : 0 < ε/2 := half_pos hε
  have ev : ∀ᶠ q : Path d in 𝓝 p, ∀ t ∈ Set.range σ, ∀ i, |q t i - p t i| < ε/2 := by
    refine (eventually_all_finite hs).2 fun t _ => eventually_all.mpr fun i => ?_
    have hc : Continuous (fun q : Path d => q t i) := by fun_prop
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hc.tendsto p) _ hh
  filter_upwards [ev] with q hq
  rw [Real.dist_eq]
  exact (hF.2.2.1 (q ∘ σ) (p ∘ σ) _ hh.le fun t i =>
    (hq _ (Set.mem_range_self t) i).le).trans_lt (half_lt_self hε)

private lemma integr {f : Path d → ℝ} (hf : Measurable f)
    (hb : ∀ p, |f p| ≤ 1) (μ : ProbabilityMeasure (Path d)) :
    Integrable f (μ : Measure (Path d)) :=
  Integrable.mono' (integrable_const (1:ℝ)) hf.aestronglyMeasurable
    (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hb p)

private lemma error_bound (hm : MeasurableSet D) (hF : Good (k:=k) (F k))
    (x : Y d) {σ : ℚ → ℚ} (hs : (Set.range σ).Finite)
    (μ : ProbabilityMeasure (Path d)) {η : ℝ} (he : 0 < η)
    (h : (μ : Measure (Path d)).real (far σ η) ≤ η) :
    |(∫ p, obs D F k (ty x p) ∂(μ : Measure (Path d))) -
      (∫ p, obs D (grid F σ) k (ty x p) ∂(μ : Measure (Path d)))| ≤ 3*η := by
  have ht : Continuous (fun p : Path d => ty x p) :=
    continuous_pi fun q => continuous_const.add (continuous_apply q)
  have hf : Measurable (fun p => obs D F k (ty x p)) := (measurable_obs D F k hm hF.1).comp ht.measurable
  have hg : Measurable (fun p => obs D (grid F σ) k (ty x p)) := (measurable_obs D (grid F σ) k hm (cont_grid hF hs).measurable).comp ht.measurable
  have hf' (p : Path d) := abs_obs_le_one D F k hF.2.1 (ty x p)
  have hg' (p : Path d) := abs_obs_le_one D (grid F σ) k
    (fun z => hF.2.1 (z ∘ σ)) (ty x p)
  let G := (far (d:=d) σ η).indicator fun _ => (2:ℝ)
  have hG := (integrable_const (μ:=(μ : Measure (Path d))) (2:ℝ)).indicator
    (far_open (d:=d) σ η).measurableSet
  rw [← integral_sub (integr hf hf' μ) (integr hg hg' μ), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hs' : Integrable (fun p => η + G p) (μ : Measure (Path d)) := (integrable_const _).add hG
  refine le_trans (integral_mono ((integr hf hf' μ).sub (integr hg hg' μ)).norm hs' ?_) ?_
  · intro p
    simp only [Real.norm_eq_abs]
    by_cases hp : p ∈ far σ η
    · rw [show G p = 2 from Set.indicator_of_mem hp _]
      exact (abs_sub _ _).trans (by linarith only [hf' p,hg' p,he])
    rw [show G p = 0 from Set.indicator_of_notMem hp _, add_zero]
    have hi := hF.2.2.1 (ty x p) (ty x p ∘ σ) η he.le fun t i => by
      simp only [ty,Function.comp_apply,Pi.add_apply, add_sub_add_left_eq_sub]
      exact le_of_not_gt (fun bad => hp ⟨t,i,bad⟩)
    unfold obs grid
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (visits D k (ty x p)) : (0:ℝ) ≤ _)]
    by_cases hz : visits D k (ty x p) = 0
    · simpa only [hz,Nat.cast_zero,div_zero] using he.le
    have hv : (1:ℝ) ≤ visits D k (ty x p) := by exact_mod_cast Nat.pos_of_ne_zero hz
    exact (div_le_self (abs_nonneg _) hv).trans hi
  · unfold G
    rw [integral_add (integrable_const _) hG,integral_const,probReal_univ, one_smul,
      integral_indicator_const _ (far_open σ η).measurableSet, smul_eq_mul]
    linarith

theorem ae_tendsto_obs (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (hk : 0 < k) (hD : MeasurableSet D) (hbd : volume (frontier D) = 0)
    (hf : Good (k:=k) (F k))
    (P : ProbabilityMeasure (Path d)) (Pn : ℕ → ProbabilityMeasure (Path d))
    (hP : Tendsto Pn atTop (𝓝 P)) (ht : Suited Pn) :
    ∀ᵐ x : Y d ∂volume, ∀ xn : ℕ → Y d, Tendsto xn atTop (𝓝 x) →
      Tendsto (fun n ↦ ∫ p, obs D F k (ty (xn n) p) ∂(Pn n : Measure (Path d))) atTop
        (𝓝 (∫ p, obs D F k (ty x p) ∂(P : Measure (Path d)))) := by
  let r (m : ℕ) := 1/((m:ℝ)+1)
  have hr (m : ℕ) : 0 < r m := by unfold r; positivity
  choose σ hs hμ using fun m => ht _ (hr m)
  have hm (m : ℕ) := mesh_tendsto D (grid F (σ m)) k hk hD hbd (cont_grid hf (hs m))
    (fun p => hf.2.1 (p ∘ σ m)) P Pn hP
  filter_upwards [ae_all_iff.mpr hm] with x hx
  intro xn hxn
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m,hm⟩ := (ht0.eventually (gt_mem_nhds (show (0:ℝ) < ε/8 by positivity))).exists
  have hb := error_bound hD hf x (hs m) P (hr m) (transfer (hr m) hP (hμ m))
  filter_upwards [hμ m,Metric.tendsto_nhds.mp (hx m xn hxn) _ (hr m)] with i hi hi'
  have ha := error_bound hD hf (xn i) (hs m) (Pn i) (hr m) hi
  rw [Real.dist_eq,abs_lt] at hi' ⊢
  rw [abs_le] at ha hb
  change r m < ε/8 at hm
  constructor <;> linarith
end LoopObs
end
