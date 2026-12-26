import Conjectures.Goldbach.SurplusAffineHingeSize.Domain

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

def PointBound : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/20 →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ z : ℝ, δ/2 ≤ z → z ≤ 1 →
    ∃ f : Finset ℕ → ℝ, (∀ e, 0 ≤ f e) ∧
      (∑ e ∈ (Nat.primesLE N).powerset, wt e * f e) ≤ C ∧
      ∀ m ∈ Icc 1 N, ∀ b : ℝ, δ/2 ≤ b → b ≤ 1 → |b-z| ≤ width N →
        |cut (lx N) m.primeFactors b| ≤ f m.primeFactors
end SASH
