import Conjectures.Goldbach.SurplusAffineHingeMove.HPDefs
namespace NianAffineMove
open Finset
open scoped Classical
noncomputable section
def support (N g : ℕ) := (Icc 1 (N/g)).filter fun (m : ℕ) =>
  g*m < N ∧ (N:ℝ)/(Real.log N)^300 ≤ ((g*m:ℕ):ℝ) ∧
    ∀ p : ℕ, p.Prime → p ∣ N-g*m → N < p^3
end
end NianAffineMove
