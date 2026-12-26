import Conjectures.Goldbach.SurplusAffineHingeMove.HDefs
namespace NianAffineMove
open Finset
def InvInput : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (N T : ℕ), 2 ≤ N → 1 ≤ T →
   ∑ p ∈ (Finset.Ioc ⌊(N:ℝ)^(1/(T:ℝ))⌋₊ N).filter Nat.Prime, (1:ℝ)/(p:ℝ) ≤ Real.log (T:ℝ)+C
end NianAffineMove
