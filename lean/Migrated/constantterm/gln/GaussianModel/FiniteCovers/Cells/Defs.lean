-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.FiniteCovers.Defs
import GaussianModel.Foundations.Statement.Towers

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations MeasureTheory Set
open GaussianFoundations.Rules (IsOpenProfile mass)
open GaussianFoundations.Motives (constIndicatorProfile)
open scoped ENNReal
variable {Z : Flow}

def variation (α : Z → ℝ) (u : Z) : ℝ := ∫ z, |α (z * u) - α z|

structure HasNoDiffusionPart (E : (Z → ℝ) → ℝ≥0∞) (ι : ℂˣ →ₜ* Z) : Prop where
  smul {ψ} {h : ℝ} (u : Z) : IsOpenProfile ψ → 0 < h → E (fun z => h * ψ (z * u⁻¹)) = .ofReal (h ^ 2 * Z.exp u) * E ψ
  le (b : ℝ) : ∃ C : ℝ, ∀ (α : Z → ℝ) (m : ℕ → ℝ), IsOpenProfile α → α ≤ constIndicatorProfile 1 (Z.pos ⁻¹' Ioo (-b) b) → Summable m →
    (∀ k g u, ‖u.1 - 1‖ ≤ 2⁻¹ ^ k → variation α (g * ι u * g⁻¹) ≤ m k) → E α ≤ .ofReal (C * (mass α + ∑' k, m k))

def edge {I : Type*} (U : I → Set Z) (η : ℝ) : Set Z := {z | ∀ i, ¬Metric.ball z η ⊆ U i}

structure IsFine {I : Type*} (B : Set Z) (N : ℝ) (U : I → Set Z) : Prop where
  isOpen (i) : IsOpen (U i)
  disjoint : Pairwise fun i j => Disjoint (U i) (U j)
  le : ∀ η > 0, volume (B ∩ edge U η) ≤ .ofReal (N * η)

end FiniteCoverTheory
