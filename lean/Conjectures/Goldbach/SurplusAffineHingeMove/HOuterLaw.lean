import Conjectures.Goldbach.SurplusAffineHingeMove.HSupport
namespace NianAffineMove
noncomputable section
open Finset Filter
open scoped Classical
def OuterLaw : Prop := ∀ δ : ℝ, 0 < δ → δ < 1/20 →
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ (g : ℕ) (b : Bool) (h a : ℝ), 1 ≤ g → (g:ℝ) ≤ (N:ℝ)^(1/2-δ) →
    |h| ≤ 1 → δ/2 ≤ a → δ/2 ≤ a+h → a ≤ 501/1000 - u N g → a+h ≤ 501/1000 - u N g →
    (∑ m ∈ support N g, swing b h (H N m) a) ≤
      oddEuler N * oddEuler g * ((N:ℝ)/g) / (Real.log N)^2 * K * (gain b h + 1/Real.log N)
end
end NianAffineMove
