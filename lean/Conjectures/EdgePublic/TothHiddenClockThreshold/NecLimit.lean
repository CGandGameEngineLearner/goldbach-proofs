import Conjectures.EdgePublic.TothHiddenClockThreshold.NecAtom

namespace Hide801
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section

lemma no_predict {Θ W : Type} [MeasurableSpace Θ] [MeasurableSpace W]
    {ν : Measure Θ} [IsProbabilityMeasure ν] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {X : Θ → ℝ} (hX : Measurable X) (hatom : ∀ z, ν {θ | X θ = z} = 0)
    {Y : ℕ → W → ℝ} (hY : ∀ l, Measurable (Y l))
    {α : ℕ → Type} [∀ l, MeasurableSpace (α l)] [∀ l, Countable (α l)]
    [∀ l, MeasurableSingletonClass (α l)] (code : ∀ l, W → α l) (hm : ∀ l, Measurable (code l))
    (read : ∀ l, α l → ℝ) (hr : ∀ l t, read l t ∈ Set.Icc (0:ℝ) 1)
    (hsep : ∀ f : ℝ → ℝ, Continuous f → (∀ t, |f t| ≤ 1) →
      ∀ g : ℕ → W → ℝ, (∀ l, Measurable (g l) ∧ ∀ w, |g l w| ≤ 1) →
      (∀ l w v, code l w = code l v → g l w = g l v) →
      Tendsto (fun l => ∫ w, g l w * (f (Y l w) - ∫ θ, f (X θ) ∂ν) ∂ρ) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l in atTop, ρ.real {w | Y l w = read l (code l w)} ≤ 4 * δ := by
  obtain ⟨s, f, hf, hu, hi, hcov⟩ := tests hX hatom hδ
  choose j hj hp using fun l t => hcov _ (hr l t)
  let g (z : ℝ) (l : ℕ) (w : W) : ℝ := if z = j l (code l w) then 1 else 0
  let I (z : ℝ) := ∫ θ, f z (X θ) ∂ν
  let R (z : ℝ) (l : ℕ) (w : W) := g z l w * (f z (Y l w) - I z)
  have hgm (z : ℝ) (l : ℕ) : Measurable (g z l) :=
    (measurable_of_countable (fun t => if z = j l t then (1:ℝ) else 0)).comp (hm l)
  have hgb (z : ℝ) (l : ℕ) (w : W) : |g z l w| ≤ 1 := by
    unfold g
    split <;> norm_num
  have hfb (z t) : |f z t| ≤ 1 := (abs_of_nonneg (hu z t).1).trans_le (hu z t).2
  have hlim (z) : Tendsto (fun l => ∫ w, R z l w ∂ρ) atTop (𝓝 0) := by
    apply hsep (f z) (hf z) (hfb z) (g z) (fun l => ⟨hgm z l, hgb z l⟩)
    intro l w v h
    simp only [g, h]
  have hint (z l) : Integrable (R z l) ρ := by
    have hm' : Measurable (R z l) :=
      (hgm z l).mul (((hf z).measurable.comp (hY l)).sub measurable_const)
    refine Integrable.of_bound hm'.aestronglyMeasurable (1 + |I z|) (ae_of_all _ fun w => ?_)
    unfold R
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hgb z l w)).trans
      ((abs_sub _ _).trans (add_le_add (hfb _ _) le_rfl))
  have hsum : Tendsto (fun l => ∑ z ∈ s, ∫ w, R z l w ∂ρ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun z _ => hlim z)
  filter_upwards [hsum.eventually (gt_mem_nhds hδ)] with l hl
  let Q := {w | Y l w = read l (code l w)}
  have hQ : MeasurableSet Q := measurableSet_eq_fun (hY l)
    ((measurable_of_countable (read l)).comp (hm l))
  have lower (w : W) :
      Q.indicator (fun _ => (1:ℝ)) w ≤ 2 * ((∑ z ∈ s, R z l w) + δ) := by
    have he : ∑ z ∈ s, R z l w = f (j l (code l w)) (Y l w) - I (j l (code l w)) := by
      simp [R, g, ite_mul, hj l (code l w)]
    rw [he]
    have hz := hi (j l (code l w))
    by_cases hw : w ∈ Q
    · rw [Set.indicator_of_mem hw, (show Y l w = read l (code l w) from hw)]
      unfold I
      linarith [hp l (code l w)]
    rw [Set.indicator_of_notMem hw]
    unfold I
    linarith [(hu (j l (code l w)) (Y l w)).1]
  have ib : Integrable (fun w => ∑ z ∈ s, R z l w) ρ :=
    integrable_finsetSum _ (fun z _ => hint z l)
  have hh := integral_mono ((integrable_const (μ := ρ) (1:ℝ)).indicator hQ)
    ((ib.add (integrable_const δ)).const_mul 2) lower
  change (∫ w, Q.indicator (1 : W → ℝ) w ∂ρ) ≤
    ∫ w, 2 * ((∑ z ∈ s, R z l w) + δ) ∂ρ at hh
  rw [integral_indicator_one hQ, integral_const_mul, integral_add ib (integrable_const δ),
    integral_finsetSum _ (fun z _ => hint z l)] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  change ρ.real Q ≤ _
  change (∑ z ∈ s, ∫ w, R z l w ∂ρ) < δ at hl
  linarith

end
end Hide801
