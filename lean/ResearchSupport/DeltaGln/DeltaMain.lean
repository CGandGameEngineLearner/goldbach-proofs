import ResearchSupport.DeltaGln.DeltaConsequence
import ResearchSupport.DeltaGln.DeltaPrefix

/-! Theorems are conditional only on the indicated arithmetic families. -/
set_option autoImplicit false
noncomputable section
open Filter
namespace GoldbachGL

theorem uniform_modes_of_primitive {θ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, PrimitiveEstimate θ C n) : UniformModes θ := by
  refine ⟨C+3,by positivity,?_⟩
  filter_upwards [level_eventually,h] with n hn he using modes_of_primitive hn he

theorem input_of_primitive {θ : ℕ → ℝ} (hθ : SignAngles θ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, PrimitiveEstimate θ C n) : AnalyticInput :=
  input_of_modes hθ (uniform_modes_of_primitive hC h)

theorem input_of_completed {θ : ℕ → ℝ} (hθ : SignAngles θ)
    (h : CompletedFamily θ) : AnalyticInput :=
  input_of_primitive hθ (by norm_num : (0:ℝ) ≤ 6912144) h.primitive

theorem four_of_completed {θ : ℕ → ℝ} (hθ : SignAngles θ) (h : CompletedFamily θ) :
    TH8009 ∧ TH8007 ∧ TH8008 ∧ Parent :=
  four_tasks (input_of_completed hθ h)

end GoldbachGL
