import Conjectures.Goldbach.SurplusAffineHingeMove.HBundleDefs
import Conjectures.Goldbach.SurplusAffineHingeMove.HInvWeights
namespace NianAffineMove
noncomputable section
open Finset Filter
open scoped Classical
def MidLaw : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (δ : ℝ) (s v : ℕ) (b : Bool) (h a : ℝ), 0 < δ → s ∈ bands N → v ∈ roughAt N s →
      |h| ≤ 1 → |a| ≤ 1 →
      (∑ w ∈ smoothAt N s δ, oddEuler w/(w:ℝ) *
        ∑ p ∈ primesAt N s, oddEuler p/(p:ℝ) * pairCharge N v w p b h a) ≤
      C*s*(Real.exp (1-δ*s/2) * gain b h + 1/(Real.log N)^6)

end
end NianAffineMove
