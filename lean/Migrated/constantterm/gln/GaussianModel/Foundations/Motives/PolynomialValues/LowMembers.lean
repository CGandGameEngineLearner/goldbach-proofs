-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.PolynomialValues.ThinProfiles
import GaussianModel.Foundations.Motives.PolynomialValues.AverageSteps

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Values Metric
open Integers (placesOver PrimePlace)
open Rules (IsOpenProfile mass comass)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {w : ℕ} {U : Set Z} {h r η δ : ℝ}

namespace Values
variable {P : Finset Nat.Primes}

end Values

namespace Curve
variable (C : Curve D Z)

structure IsAsymptoticallyHeightZero₂ (x : Z → L.SubspaceFlag) : Prop where
  uniformContinuous : UniformContinuous x
  low (z) : ∀ η > 0, ∀ᶠ t in atTop, ∃ m, C.IsMark 1 m ∧ dist m (x (z * Z.real (-t))) ≤ η ∧ ∀ τ, Bdl (m τ) ∧ ht (m τ) ≤ η

structure Matches (x : Z → L.SubspaceFlag) (z : Z) (l : Nat.Primes →₀ ℝ) (s η : ℝ) (m : PrimePlace L → L.SubspaceFlag) : Prop where
  marks : IsMarks D m
  isMark (ω) : C.IsMark 1 (m ω)
  near : ∃ e, Integrable e (loads D l) ∧ ∫ ω, e ω ∂loads D l ≤ η ∧
    ∀ᵐ ω ∂loads D l, rampDist₁ ω.2 (markOrder D l s ω) (x (z * (C.frob ω)⁻¹)) (m ω) ≤ e ω

variable {C} [Averages L] {x : Z → L.SubspaceFlag}

end Curve
end GaussianFoundations.Motives
