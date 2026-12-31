import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.ExpectGrid
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Tight

noncomputable section
namespace DistantBridge

open MeasureTheory Filter Topology
open scoped Classical

variable {d : ℕ}

namespace Grid

private lemma integr {f : Paths d → ℝ} (hf : Measurable f)
    (hb : ∀ p, |f p| ≤ 1) (μ : ProbabilityMeasure (Paths d)) :
    Integrable f (μ : Measure (Paths d)) :=
  Integrable.mono' (integrable_const (1:ℝ)) hf.aestronglyMeasurable
    (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hb p)

lemma error_bound (F : ℝ → W d → ℝ)
    (hm : Measurable (Function.uncurry F)) (hf : ∀ t p, |F t p| ≤ 1)
    (hl : ∀ s t p q (u : ℝ), 0 ≤ u → (∀ i a k, |p i a k-q i a k| ≤ u) →
      |F s p-F t q| ≤ |s-t|+u)
    (t : ℝ) {σ : ℚ → ℚ} (μ : ProbabilityMeasure (Paths d)) {η : ℝ} (he : 0 < η)
    (h : (μ : Measure (Paths d)).real (far σ η) ≤ η) :
    |(∫ p, eval F t p ∂(μ : Measure (Paths d))) -
      (∫ p, eval F t (p ∘ σ) ∂(μ : Measure (Paths d)))| ≤ (Real.sqrt t + 2)*η := by
  have ha := eval_meas F hm t
  have hb : Measurable (fun p : Paths d => eval F t (p ∘ σ)) :=
    ha.comp (measurable_pi_iff.mpr fun q => measurable_pi_apply (σ q))
  have ha' (p : Paths d) : |eval F t p| ≤ 1 := hf _ _
  have hb' (p : Paths d) : |eval F t (p ∘ σ)| ≤ 1 := hf _ _
  let G := (far (d:=d) σ η).indicator fun _ => (2:ℝ)
  have hG := (integrable_const (μ:=(μ : Measure (Paths d))) (2:ℝ)).indicator
    (far_open (d:=d) σ η).measurableSet
  rw [← integral_sub (integr ha ha' μ) (integr hb hb' μ), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hs : Integrable (fun p => Real.sqrt t * η + G p) (μ : Measure (Paths d)) :=
    (integrable_const _).add hG
  refine le_trans (integral_mono ((integr ha ha' μ).sub (integr hb hb' μ)).norm hs ?_) ?_
  · intro p
    simp only [Real.norm_eq_abs]
    by_cases hp : p ∈ far σ η
    · rw [show G p = 2 from Set.indicator_of_mem hp _]
      have hu := mul_nonneg (Real.sqrt_nonneg t) he.le
      exact (abs_sub _ _).trans (by linarith only [ha' p,hb' p,hu])
    rw [show G p = 0 from Set.indicator_of_notMem hp _, add_zero]
    unfold eval
    refine (hl t t _ _ (Real.sqrt t * η) (by positivity) ?_).trans ?_
    · intro i a k
      rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt (fun bad => hp ⟨a.val,k,bad⟩))
        (Real.sqrt_nonneg t)
    simp
  · unfold G
    rw [integral_add (integrable_const _) hG,integral_const,probReal_univ, one_smul,
      integral_indicator_const _ (far_open σ η).measurableSet, smul_eq_mul]
    linarith

lemma drift_eval {κ : Measure (W d)} [IsProbabilityMeasure κ] (θ : Y d)
    (F : ℝ → W d → ℝ) (hm : Measurable (Function.uncurry F)) {x : ℝ} (hx : 0 < x) :
    (∫ p, eval F x p ∂(driftLaw κ (fun i => θ i / Real.sqrt x) : Measure (Paths d))) =
      target κ θ F x := by
  rw [driftLaw, TothFarBridge.limitLaw_integral (drift_meas _) (eval_meas F hm _), target]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  unfold eval
  apply congrArg (F x)
  funext i a k
  have hi : i = 0 := Subsingleton.elim _ _
  have he : TothFarBridge.clip 1 a.val = a.val := by
    simp only [TothFarBridge.clip,Nat.cast_one,max_eq_right a.property.1,min_eq_right a.property.2]
  have he' : (⟨min 1 (max 0 (a.val / (1:ℕ))), le_min zero_le_one (le_max_left _ _),
      min_le_left _ _⟩ : Q) = a := by
    apply Subtype.ext
    simp only [Nat.cast_one, div_one, max_eq_right a.property.1, min_eq_right a.property.2]
  simp only [hi, TothFarBridge.clamped, he, drift, rescale, he']
  simp only [Nat.cast_one, Real.sqrt_one, one_mul]
  have hpos : 0 < Real.sqrt x := by positivity
  field_simp

end Grid

theorem expectation {κ : Measure (W d)} [IsProbabilityMeasure κ] (θ : Y d)
    (F : ℝ → W d → ℝ) (hm : Measurable (Function.uncurry F)) (hf : ∀ t p, |F t p| ≤ 1)
    (hl : ∀ s t p q (u : ℝ), 0 ≤ u → (∀ i a k, |p i a k-q i a k| ≤ u) →
      |F s p-F t q| ≤ |s-t|+u)
    {t : ℕ → ℝ} {x : ℝ} (hx : 0 < x) (ht : Tendsto t atTop (𝓝 x))
    (P : ℕ → ProbabilityMeasure (Paths d))
    (hw : Tendsto P atTop (𝓝 (driftLaw κ (fun i => θ i / Real.sqrt x))))
    (hs : ∀ η : ℝ, 0 < η → ∃ σ : ℚ → ℚ, (Set.range σ).Finite ∧
      ∀ᶠ n in atTop, (P n : Measure (Paths d)).real
        {p | ∃ q : ℚ, ∃ i, η < |p q i - p (σ q) i|} ≤ η) :
    Tendsto (fun n => ∫ p, eval F (t n) p ∂(P n : Measure (Paths d))) atTop
      (𝓝 (target κ θ F x)) := by
  rw [← Grid.drift_eval (κ:=κ) θ F hm hx]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (2 * Real.sqrt x + 7)
  have he : 0 < η := by unfold η; positivity
  have hη : (2 * Real.sqrt x + 7)*η = ε := by unfold η; field_simp
  obtain ⟨σ, hσ, hμ⟩ := hs η he
  have hc := Grid.grid_tendsto F hf hl hσ ht hw
  have hlim := Grid.error_bound F hm hf hl x _ he (Grid.transfer he hw hμ)
  have htop : ∀ᶠ n in atTop, Real.sqrt (t n) < Real.sqrt x + 1 :=
    ht.sqrt.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hμ, htop, Metric.tendsto_nhds.mp hc _ he] with n hn hh hmesh
  have hstart := Grid.error_bound F hm hf hl (t n) (P n) he hn
  have hb := mul_lt_mul_of_pos_right hh he
  rw [Real.dist_eq, abs_lt] at hmesh ⊢
  rw [abs_le] at hstart hlim
  constructor <;> linarith

end DistantBridge
end
