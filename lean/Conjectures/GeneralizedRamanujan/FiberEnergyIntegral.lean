import Mathlib

/-!
# Fiber energy integral (Volume 4, step S4, C3 generic temperedness)

Source (fixed revision):
https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L236

For a countable family of real functions `u i` with unit second moment (`∫ (u i)^2 = 1`)
and positive weights `w i`, each normalized square `(u i / w i)^2` is integrable with
integral `1 / (w i)^2`.  Proof: distribute the square via `div_pow`, then reuse
`MeasureTheory.Integrable.div_const` and `MeasureTheory.integral_div`.
-/

theorem Conjectures.GeneralizedRamanujan.FiberEnergyIntegral : (by
  classical
  exact ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (I : Type) [Countable I] (w : I → ℝ) (u : I → Ω → ℝ), (∀ i, 0 < w i) → Summable (fun i => 1/(w i)^2) → (∀ i, MeasureTheory.Integrable (fun y => (u i y)^2) μ) → (∀ i, (∫ y, (u i y)^2 ∂μ)=1) → ∀ i, MeasureTheory.Integrable (fun y => (u i y/w i)^2) μ ∧ (∫ y, (u i y/w i)^2 ∂μ)=1/(w i)^2) := by
  intro Ω _ μ I _ w u hw _ hInt hNorm i
  have hEq : (fun y => (u i y / w i) ^ 2) = fun y => (u i y) ^ 2 / (w i) ^ 2 := by
    funext y
    rw [div_pow]
  constructor
  · rw [hEq]
    exact (hInt i).div_const _
  · rw [hEq, MeasureTheory.integral_div, hNorm i]
