import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

namespace GoldbachIntegratedFourierBudget

open MeasureTheory

noncomputable def heightDensity (d : ℕ) (θ : ℝ) : ℝ := ((1 + ‖θ‖) ^ (d + 2))⁻¹

theorem heightDensity_nonneg (d : ℕ) (θ : ℝ) : 0 ≤ heightDensity d θ := by
  unfold heightDensity
  positivity

theorem heightDensity_degree_cancel (d : ℕ) (θ : ℝ) :
    (1 + ‖θ‖) ^ d * heightDensity d θ = heightDensity 0 θ := by
  have hn : 1 + ‖θ‖ ≠ 0 := ne_of_gt (by positivity)
  simp only [heightDensity, zero_add, pow_add, mul_inv_rev]
  field_simp

theorem heightDensity_zero_integrable : Integrable (heightDensity 0) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ))
    (r := ((2 : ℕ) : ℝ)) (by norm_num)
  convert h using 1
  funext θ
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rfl

/-- A uniform pointwise bound at the chosen Fourier moment becomes a uniform
integral bound even when every finite frequency uses a different envelope. -/
theorem norm_integral_of_height_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ → ℂ) (d : ℕ) (E : ℝ), 0 ≤ E →
      AEStronglyMeasurable F volume →
      (∀ θ, ‖F θ‖ ≤ E * ((1 + ‖θ‖) ^ d * heightDensity d θ)) →
      Integrable F ∧ ‖∫ θ, F θ‖ ≤ C * E := by
  let I := ∫ θ, heightDensity 0 θ
  have hI : 0 ≤ I := integral_nonneg (heightDensity_nonneg 0)
  refine ⟨I + 1, by linarith, ?_⟩
  intro F d E hE hF h
  have hθ (θ : ℝ) : ‖F θ‖ ≤ E * heightDensity 0 θ := by
    simpa only [heightDensity_degree_cancel] using h θ
  have hD : Integrable (fun θ => E * heightDensity 0 θ) :=
    heightDensity_zero_integrable.const_mul E
  have hFI := hD.mono' hF (Filter.Eventually.of_forall hθ)
  refine ⟨hFI, ?_⟩
  calc
    _ ≤ ∫ θ, ‖F θ‖ := norm_integral_le_integral_norm F
    _ ≤ ∫ θ, E * heightDensity 0 θ := integral_mono hFI.norm hD hθ
    _ = I * E := by rw [integral_const_mul]; exact mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hE

#print axioms norm_integral_of_height_budget

end GoldbachIntegratedFourierBudget
