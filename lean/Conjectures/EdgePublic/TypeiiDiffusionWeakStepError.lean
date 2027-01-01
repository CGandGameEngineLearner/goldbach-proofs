import Mathlib

open MeasureTheory

theorem Conjectures.EdgePublic.TypeiiDiffusionWeakStepError : (by
  classical
  exact (∀ (μ : ℕ → MeasureTheory.Measure (ℂ × ℂ)) (φ : ℂ → ℝ) (G : ℂ → ℂ)
    (E H F : ℕ → ℝ) (τ K : ℝ), 0 < τ → 0 ≤ K →
  let d := fun z : ℂ × ℂ => ‖z.1 - z.2‖ ^ 2
  let a := fun z : ℂ × ℂ => φ z.1 - φ z.2
  let b := fun z : ℂ × ℂ => inner ℝ (z.1 - z.2) (G z.1)
  (∀ z, |a z - b z| ≤ K/2 * d z) →
  (∀ j, MeasureTheory.Integrable d (μ j) ∧ MeasureTheory.Integrable a (μ j) ∧
    MeasureTheory.Integrable b (μ j) ∧ 0 ≤ E (j+1) ∧
    E (j+1) + Real.pi/(2*τ) * (∫ z, d z ∂μ j) ≤ E j ∧
    (∫ z, a z ∂μ j) = H (j+1) - H j ∧
    (∫ z, b z ∂μ j) = τ/Real.pi * F j) →
  ∀ N : ℕ, |H N - H 0 - τ/Real.pi * (∑ j ∈ Finset.range N, F j)| ≤
    K*τ/Real.pi * (E 0 - E N))) := by
  intro μ φ G E H F τ K hτ hK d a b hrem hstep N
  have hπ := Real.pi_pos
  induction N with
  | zero => simp
  | succ n ih =>
    obtain ⟨hd, ha, hb, _, hdrop, hA, hB⟩ := hstep n
    have step : |H (n+1) - H n - τ/Real.pi * F n| ≤ K*τ/Real.pi * (E n - E (n+1)) := by
      rw [← hA, ← hB, ← integral_sub ha hb]
      calc
        _ ≤ ∫ z, |a z - b z| ∂μ n := abs_integral_le_integral_abs
        _ ≤ ∫ z, K/2 * d z ∂μ n := integral_mono (ha.sub hb).abs (hd.const_mul _) hrem
        _ = K*τ/Real.pi * (Real.pi/(2*τ) * (∫ z, d z ∂μ n)) := by
          rw [integral_const_mul]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hdrop]) (by positivity)
    rw [Finset.sum_range_succ]
    calc
      _ = |(H n - H 0 - τ/Real.pi * (∑ j ∈ Finset.range n, F j)) +
            (H (n+1) - H n - τ/Real.pi * F n)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add ih step).trans_eq (by ring))
