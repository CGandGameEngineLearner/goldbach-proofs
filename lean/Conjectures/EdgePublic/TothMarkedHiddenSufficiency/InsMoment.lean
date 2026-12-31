import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsVariance

namespace Hide801
open MeasureTheory Finset
open scoped Classical
noncomputable section

private lemma insMath {H a X Y Z : ℝ} (hH : 0 < H)
    (h₁ : (H*X-Y)^2 ≤ H + 2*a*H^2) (h₂ : |Z-Y| ≤ H*a) :
    |X - Z/H| ≤ a + Real.sqrt (1/H + 2*a) := by
  rw [add_comm a]
  refine (abs_sub_le _ (Y/H) _).trans (add_le_add ?_ ?_)
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs, ← mul_div_cancel_right₀ X hH.ne', ← sub_div, mul_comm X H, div_pow]
    rw [div_le_iff₀ (by positivity)]
    refine h₁.trans_eq ?_
    field_simp
  rw [abs_sub_comm, ← sub_div, abs_div, abs_of_pos hH, div_le_iff₀ hH, mul_comm a]
  exact h₂

set_option maxHeartbeats 600000 in
theorem insMoment {I W : Type} [Fintype I] [MeasurableSpace W] (ρ : Measure W)
    [IsProbabilityMeasure ρ] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hH : 0 < ∑ i, p i)
    (A Q : I → Set W) (hm : ∀ i, MeasurableSet (A i) ∧ MeasurableSet (Q i))
    {a : ℝ} (_ha : 0 ≤ a) (hA : ∀ i, 1 - a ≤ ρ.real (A i))
    (hQ : ∀ i, ρ.real (Q i) = p i * ρ.real (A i))
    (hQQ : ∀ i j, i ≠ j → ρ.real (Q i ∩ Q j) ≤ p i * p j)
    (f : W → ℝ) (g : I → W → ℝ)
    (hf : Measurable f ∧ ∀ w, |f w| ≤ 1)
    (hg : ∀ i, Measurable (g i) ∧ ∀ w, |g i w| ≤ 1)
    (he : ∀ i, (∫ w in Q i, f w ∂ρ) = p i * ∫ w in A i, g i w ∂ρ) :
    |(∫ w, f w ∂ρ) - (∫ w, ∑ i, p i / (∑ j, p j) * g i w ∂ρ)| ≤
      a + Real.sqrt (1 / (∑ j, p j) + 2 * a)
    := by
  let H := ∑ i, p i
  have hf' : Integrable f ρ := Integrable.of_bound hf.1.aestronglyMeasurable 1
    (ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le (hf.2 _))
  have hg' (i) : Integrable (g i) ρ := Integrable.of_bound (hg i).1.aestronglyMeasurable 1
    (ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le ((hg i).2 _))
  let Y := ∑ i, ∫ w in Q i, f w ∂ρ
  let Z := ∑ i, p i * ∫ w, g i w ∂ρ
  have hZ : (∫ w, ∑ i, p i / H * g i w ∂ρ) = Z / H := by
    rw [integral_finsetSum _ (fun i _ => (hg' i).const_mul (p i/H))]
    unfold Z
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    ring
  change |(∫ w, f w ∂ρ) - (∫ w, ∑ i, p i / H * g i w ∂ρ)| ≤ _
  rw [hZ]
  refine insMath (Y := Y) hH ?_ ?_
  · have hq (i) : p i * (1-a) ≤ ρ.real (Q i) ∧ ρ.real (Q i) ≤ p i := by
      rw [hQ]
      exact ⟨mul_le_mul_of_nonneg_left (hA i) (hp i),
        mul_le_of_le_one_right (hp i) measureReal_le_one⟩
    obtain ⟨it, ht⟩ := insVariance ρ p hH Q (fun i => (hm i).2) a hq hQQ
    let T (w) := H - tally Q w
    have hte (w) : T w * f w = H * f w - ∑ i, (Q i).indicator f w := by
      unfold T tally
      rw [sub_mul, sum_mul univ (fun i => (Q i).indicator (1 : W → ℝ) w) (f w)]
      apply congrArg (fun r => H * f w - r)
      refine sum_congr rfl fun i _ => ?_
      by_cases h : w ∈ Q i <;> simp [h]
    have hq' (i) (_ : i ∈ univ) := hf'.indicator (hm i).2
    have hs := integrable_finsetSum _ hq'
    have hu : Integrable (fun w => T w*f w) ρ := by
      simp_rw [hte]
      exact (hf'.const_mul H).sub' hs
    have eq : (∫ w, T w * f w ∂ρ) = H * (∫ w, f w ∂ρ) - Y := by
      simp_rw [hte]
      rw [integral_sub (hf'.const_mul H) hs, integral_const_mul, integral_finsetSum _ hq']
      exact congrArg (fun y => H * (∫ w, f w ∂ρ) - y)
        (sum_congr rfl fun i _ => integral_indicator (hm i).2)
    exact (congrArg (·^2) eq).symm.le.trans ((insCauchy ρ f T hf.2 hu it).trans ht)
  · unfold Z Y
    rw [← sum_sub_distrib,sum_mul]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
    have hi := norm_integral_sub_setIntegral_le (μ := ρ) (f := g i) (C := 1)
      (ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le ((hg i).2 _)) (hm i).1 (hg' i)
    rw [Real.norm_eq_abs, measureReal_compl (hm i).1, probReal_univ, mul_one] at hi
    rw [he, ← mul_sub, abs_mul, abs_of_nonneg (hp i)]
    exact mul_le_mul_of_nonneg_left (hi.trans (by linarith [hA i])) (hp i)

end
end Hide801
