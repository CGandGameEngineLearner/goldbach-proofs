import Mathlib
import Conjectures.PrimeCountingError.StrictConstant.TranslatedMean

-- Prime-counting error project. Strict coefficient bound under RH.
-- L-prime-counting-error-strict-constant
-- e767ee1ccc9e3f712e1c39d1a7f1e5cdb4d4e16dfd00c4ab055cff31598b626e

theorem Conjectures.PrimeCountingError.StrictConstant : (by
  classical
  exact let E : ℝ → ℝ := fun x => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹; RiemannHypothesis → (∃ δ : ℝ, 0 < δ ∧ (∀ᶠ x : ℝ in Filter.atTop, |E x| ≤ ((1 / (8 * Real.pi)) - δ) * Real.sqrt x * Real.log x))) := by
  intro E hRH
  refine ⟨1 / (8000 * Real.pi),by positivity,?_⟩
  have hc : (1:ℝ) / (8*Real.pi) - 1 / (8000*Real.pi) = 999/1000 / (8*Real.pi) := by
    ring
  filter_upwards [StrictPCE.Coefficient.Rectangle.strict_both hRH 0] with x hx
  rw [hc]
  rw [add_zero] at hx
  exact hx.1.le
