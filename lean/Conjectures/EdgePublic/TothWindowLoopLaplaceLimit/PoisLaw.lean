import Conjectures.EdgePublic.TothPoissonTableOfLoops.Bonferroni

noncomputable section
open MeasureTheory TothPTL
open scoped Classical
namespace PTLStep

private lemma one_sided {α : Type} {p q g : α → ℝ} {ε : ℝ}
    (hp : Summable p) (hq : Summable q)
    (hp' : ∀ x, 0 ≤ p x) (hq' : ∀ x, 0 ≤ q x)
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ A : Set α, (∑' i : A, p i) - (∑' i : A, q i) ≤ ε) :
    (∑' x, p x * g x) - (∑' x, q x * g x) ≤ ε := by
  let A := {i | q i ≤ p i}
  have hpg : Summable (fun i => p i * g i) :=
    hp.of_nonneg_of_le (fun i => mul_nonneg (hp' i) (hg i).1)
      (fun i => mul_le_of_le_one_right (hp' i) (hg i).2)
  have hqg : Summable (fun i => q i * g i) :=
    hq.of_nonneg_of_le (fun i => mul_nonneg (hq' i) (hg i).1)
      (fun i => mul_le_of_le_one_right (hq' i) (hg i).2)
  have hpoint (x : α) : p x * g x - q x * g x ≤ A.indicator p x - A.indicator q x := by
    rw [← sub_mul]
    by_cases hm : x ∈ A
    · rw [Set.indicator_of_mem hm,Set.indicator_of_mem hm]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hm) (hg x).2
    · rw [Set.indicator_of_notMem hm,Set.indicator_of_notMem hm,sub_self]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hm)) (hg x).1
  have h := hd A
  rw [tsum_subtype,tsum_subtype,← (hp.indicator A).tsum_sub (hq.indicator A)] at h
  rw [← hpg.tsum_sub hqg]
  exact ((hpg.sub hqg).tsum_le_tsum hpoint ((hp.indicator A).sub (hq.indicator A))).trans h

private lemma mass_law {α : Type} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) :
    (∑' i : A, μ.real {i.val}) = μ.real A := by
  have h := setIntegral_countable (μ := μ) (fun _ => (1:ℝ)) (Set.to_countable A)
    (integrable_const (1:ℝ)).integrableOn
  simpa [smul_eq_mul] using h.symm

private lemma law_test {α : Type} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    {p g : α → ℝ} {ε : ℝ} (hp : Summable p) (hp' : ∀ x, 0 ≤ p x)
    (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ A : Set α, |μ.real A - (∑' i : A, p i)| ≤ ε) :
    |(∫ x, g x ∂μ) - (∑' x, p x * g x)| ≤ ε := by
  have hgi : Integrable g μ :=
    Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg i).1]
        exact (hg i).2)
  have hμ : Summable (fun i => μ.real {i}) := by
    refine summable_of_sum_le (c := 1) (fun _ => measureReal_nonneg) ?_
    intro s
    rw [sum_measureReal_singleton]
    exact measureReal_le_one
  rw [integral_countable hgi]
  simp only [smul_eq_mul]
  rw [abs_sub_le_iff]
  constructor
  · apply one_sided hμ hp (fun _ => measureReal_nonneg) hp' hg
    intro A
    rw [mass_law μ A]
    exact (abs_sub_le_iff.mp (hd A)).1
  · apply one_sided hp hμ hp' (fun _ => measureReal_nonneg) hg
    intro A
    rw [mass_law μ A]
    exact (abs_sub_le_iff.mp (hd A)).2

def expo {m : ℕ} (w : Fin m → ℝ) (k : Fin m → ℕ) : ℝ :=
  Real.exp (-(∑ i, w i * k i))

def loss (t : ℝ) : ℝ := 1 - Real.exp (-t)

lemma loss_bounds {x : ℝ} (hx : 0 ≤ x) : loss x ∈ Set.Icc (0:ℝ) 1 := by
  unfold loss
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)),
    sub_le_self _ (Real.exp_pos _).le⟩

lemma delta_exp {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp (-a) - Real.exp (-b) ≤ b - a := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos (-a)).le
  rw [← Real.exp_add, show -a + (a-b) = -b by ring] at h
  have h' := mul_le_of_le_one_right (sub_nonneg.mpr hab)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  linarith

private lemma laplace_scalar (a t : ℝ) : HasSum (fun k : ℕ =>
    pois1 a k * Real.exp (-(t*k))) (Real.exp (-(a * loss t))) := by
  have h := (hasSum_pois1 (a * Real.exp (-t))).mul_left (Real.exp (-(a * loss t)))
  rw [mul_one] at h
  refine h.congr_fun fun k => ?_
  unfold pois1 loss
  rw [show -(t * (k:ℝ)) = ↑k * -t by ring,Real.exp_nat_mul,mul_pow]
  have eq : Real.exp (-(a * (1 - Real.exp (-t)))) * Real.exp (-(a * Real.exp (-t))) =
      Real.exp (-a) := by rw [← Real.exp_add]; congr 1; ring
  rw [← eq]
  ring

lemma laplace_formula {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i) (w : Fin m → ℝ) :
    (∑' k, poisVec r k * expo w k) = Real.exp (-(∑ i, r i * loss (w i))) := by
  have h := hasSum_fin_prod (fun i : Fin m => fun k : ℕ => pois1 (r i) k * Real.exp (-(w i*k)))
    (fun i => Real.exp (-(r i * loss (w i)))) (fun i => laplace_scalar (r i) (w i))
    (fun i k => mul_nonneg (pois1_nonneg (hr i) k) (Real.exp_pos _).le)
  rw [← Real.exp_sum, Finset.sum_neg_distrib] at h
  suffices hh : HasSum (fun k => poisVec r k * expo w k) (Real.exp (-(∑ i, r i * loss (w i))))
      from hh.tsum_eq
  refine h.congr_fun fun k => ?_
  rw [Finset.prod_mul_distrib,← Real.exp_sum,Finset.sum_neg_distrib]
  rfl

theorem poisson_test {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {Z : Ω → Fin m → ℕ} (hmeas : Measurable Z)
    {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    {ε : ℝ} (hd : ∀ A : Set (Fin m → ℕ),
      |(μ {ω | Z ω ∈ A}).toReal - ∑' k : A, poisVec r k.val| ≤ ε) :
    |(∫ ω, expo w (Z ω) ∂μ) - Real.exp (-(∑ i, r i * loss (w i)))| ≤ ε := by
  have hg : ∀ k, expo w k ∈ Set.Icc (0:ℝ) 1 := fun k =>
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)))⟩
  have : IsProbabilityMeasure (μ.map Z) := (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rw [← integral_map hmeas.aemeasurable (measurable_of_countable (expo w)).aestronglyMeasurable,
    ← laplace_formula hr w]
  apply law_test _ (summable_poisVec hr) (poisVec_nonneg hr) hg
  intro A
  rw [Measure.real, Measure.map_apply hmeas MeasurableSet.of_discrete]
  exact hd A

end PTLStep
end
