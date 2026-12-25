import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Deterministic
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Fatou
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Projection
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Strip

/-! # Combining the estimates -/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Peres
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

def transverseError (m g p h : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  m j ω - g j ω + p j ω * h j ω

def WindowUpper (μ : Measure Ω) (m g p h : ℕ → Ω → ℝ) (c : ℝ) : Prop :=
  ∀ᶠ J : ℕ in atTop,
    (∫ ω, (∑ j ∈ Finset.Ico J (2*J), |m j ω - g j ω + p j ω * h j ω|) /
      (J:ℝ) ∂μ) ≤ c

/-- No independence of limits or rates of convergence are assumed. -/
theorem incompatible_estimates {R : Set Ω} {b v w : Ω → ℝ}
    {h g p m : ℕ → Ω → ℝ} {C τ : ℝ}
    (hR : MeasurableSet R) (hr : 0 < μ R)
    (hC : 0 ≤ C) (hτ : 0 < τ)
    (hb : ∀ᵐ ω ∂μ, b ω ≤ 1/2)
    (hp : ∀ᵐ ω ∂μ, ∀ j, |p j ω| ≤ b ω)
    (hpv : ∀ᵐ ω ∂μ, Tendsto (fun j => p j ω) atTop (𝓝 (v ω)))
    (hmw : ∀ᵐ ω ∂μ, Tendsto (fun j => m j ω) atTop (𝓝 (w ω)))
    (hcone : ∀ᵐ ω ∂μ, ω ∈ R → ConeWindows (b ω) C
      (fun j => h j ω) (fun j => g j ω))
    (hstrip : ∀ᵐ ω ∂μ, StripExclusion τ (fun j => h j ω) (fun j => g j ω))
    (hint : ∀ j, Integrable (transverseError m g p h j) μ)
    (hupper : WindowUpper μ m g p h (τ / 10 / 2 * (μ R).toReal)) : False := by
  let e (J : ℕ) := mean_abs (Finset.Ico J (2 * J)) (transverseError m g p h)
  have he (J : ℕ) (ω : Ω) :
      e J ω = (∑ j ∈ Finset.Ico J (2 * J), |m j ω - g j ω + p j ω * h j ω|) /
        (J:ℝ) := by
    have hc : (Finset.Ico J (2*J)).card = J := by rw [Nat.card_Ico]; omega
    simp only [e, mean_abs, transverseError, hc]
  refine fatou_contradiction (e := e) hR hr (show 0 < τ/10 by positivity)
    (fun J => mean_abs_nonneg _ _) (fun J => integrable_mean_abs _ hint) ?_ ?_
  · filter_upwards [hp, hb, hpv, hmw, hcone, hstrip] with ω hp' hb' hv hw hc hs
    intro hω
    simp only [he]
    exact eventual_error_lower hb' hp' hC hτ hv hw (hc hω) hs
  · simp only [he]
    exact hupper

end Peres
end
