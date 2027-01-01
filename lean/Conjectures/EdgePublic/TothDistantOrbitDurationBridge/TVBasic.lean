import Mathlib

noncomputable section
open MeasureTheory
namespace DistantTV

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]

private lemma one_set (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : Z → ℝ} (hμ : Integrable g μ) (hν : Integrable g ν)
    (hg : ∀ z, |g z| ≤ 1) {s : Set Z} (hle : μ.restrict s ≤ ν.restrict s) :
    |(∫ z in s, g z ∂μ) - (∫ z in s, g z ∂ν)| ≤ ν.real s - μ.real s := by
  have hi := (integrable_const (μ := ν.restrict s) (1:ℝ))
  have hj := (integrable_const (μ := μ.restrict s) (1:ℝ))
  have hadd := integral_mono_measure hle
    (Filter.Eventually.of_forall fun z => show 0 ≤ (1:ℝ) + g z from
      neg_le_iff_add_nonneg'.mp (abs_le.mp (hg z)).1) (hi.add hν.integrableOn)
  have hsub := integral_mono_measure hle
    (Filter.Eventually.of_forall fun z => show 0 ≤ (1:ℝ) - g z from
      sub_nonneg.mpr (abs_le.mp (hg z)).2) (hi.sub hν.integrableOn)
  rw [integral_add hj hμ.integrableOn,integral_add hi hν.integrableOn] at hadd
  rw [integral_sub hj hμ.integrableOn,integral_sub hi hν.integrableOn] at hsub
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hadd hsub
  rw [abs_sub_le_iff]
  exact ⟨by linarith only [hadd],by linarith only [hsub]⟩

lemma signed_tv (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : Z → ℝ} (hm : Measurable g) (hg : ∀ z, |g z| ≤ 1)
    {δ : ℝ} (htv : ∀ s : Set Z, MeasurableSet s → |μ.real s - ν.real s| ≤ δ) :
    |(∫ z, g z ∂μ) - (∫ z, g z ∂ν)| ≤ 2*δ := by
  have hi (γ : Measure Z) [IsFiniteMeasure γ] : Integrable g γ :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by simpa using hg z)
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition μ ν
  have h1 := (one_set μ ν (hi _) (hi _) hg hs.le_on).trans
    (abs_sub_le_iff.mp (htv s hs.measurableSet)).2
  have h2 := (one_set ν μ (hi _) (hi _) hg hs.ge_on_compl).trans
    (abs_sub_le_iff.mp (htv sᶜ hs.measurableSet.compl)).1
  rw [← integral_add_compl hs.measurableSet (hi μ),
    ← integral_add_compl hs.measurableSet (hi ν),add_sub_add_comm,two_mul]
  rw [abs_sub_comm] at h2
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

def mix (μ : Measure X) (A : ℕ → Set X) (T : ℕ → X → Z) : Measure Z :=
  Measure.sum fun n : ℕ => (μ.restrict (A n)).map (T n)

lemma mix_set (μ : Measure X) (A : ℕ → Set X) {T : ℕ → X → Z}
    (hT : ∀ n, Measurable (T n)) {s : Set Z} (hs : MeasurableSet s) :
    mix μ A T s = ∑' n, μ {x | x ∈ A n ∧ T n x ∈ s} := by
  rw [mix,Measure.sum_apply _ hs]
  refine tsum_congr fun n => ?_
  rw [Measure.map_apply (hT n) hs, Measure.restrict_apply (hT n hs)]
  congr 1
  ext x
  simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,and_comm]

lemma mix_union (μ : Measure X) {A : ℕ → Set X} {T : ℕ → X → Z}
    (hT : ∀ n, Measurable (T n)) (hA : ∀ n, MeasurableSet (A n))
    (hd : Pairwise (Function.onFun Disjoint A)) {s : Set Z} (hs : MeasurableSet s) :
    mix μ A T s = μ {x | ∃ n, x ∈ A n ∧ T n x ∈ s} := by
  rw [mix_set μ A hT hs]
  have hds : Pairwise (Function.onFun Disjoint
      (fun n => {x | x ∈ A n ∧ T n x ∈ s})) :=
    fun _ _ h => (hd h).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
  rw [← measure_iUnion hds fun n => (hA n).inter (hT n hs)]
  congr 1
  ext z
  simp

lemma mix_finite (μ : Measure X) [IsFiniteMeasure μ] {A : ℕ → Set X} {T : ℕ → X → Z}
    (hT : ∀ n, Measurable (T n)) (hs : Summable (fun n => (μ (A n)).toReal)) :
    IsFiniteMeasure (mix μ A T) := by
  constructor
  rw [mix_set μ A hT MeasurableSet.univ]
  simp only [Set.mem_univ,and_true,Set.ofPred_mem_eq]
  refine lt_top_iff_ne_top.mpr ?_
  have h := ENNReal.ofReal_tsum_of_nonneg (fun n => ENNReal.toReal_nonneg) hs
  simp_rw [ENNReal.ofReal_toReal (measure_ne_top μ _)] at h
  rw [← h]
  exact ENNReal.ofReal_ne_top

lemma mix_int (μ : Measure X) (A : ℕ → Set X) {T : ℕ → X → Z}
    (hT : ∀ n, Measurable (T n)) [IsFiniteMeasure (mix μ A T)]
    {g : Z → ℝ} (hm : Measurable g) (hg : ∀ z, |g z| ≤ 1) :
    (∫ z, g z ∂(mix μ A T)) = ∑' n : ℕ, ∫ x in A n, g (T n x) ∂μ := by
  have hi : Integrable g (mix μ A T) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by simpa using hg z)
  unfold mix at hi ⊢
  rw [integral_sum_measure hi]
  exact tsum_congr fun n => integral_map (hT n).aemeasurable hm.aestronglyMeasurable

end DistantTV
end
