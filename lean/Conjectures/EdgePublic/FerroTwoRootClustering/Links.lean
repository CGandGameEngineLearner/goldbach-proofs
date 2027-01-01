import Conjectures.EdgePublic.FerroTwoRootClustering.Base

noncomputable section
namespace FTOD.Two
open Root Filter

def Links (β m : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ (∀ᶠ r in atTop, |polar r β t - m| ≤ ε) ∧
    ∀ z : Z, z ≠ 0 → ∃ n : ℕ, 0 < n ∧ 2 ∣ n ∧
      ∀ᶠ r in atTop, n ∣ r+3 → ∀ᶠ l in atTop,
        |bond l β 0 (md l z) - bond r β t (md r z)| ≤ ε

def SquareTail (β : ℝ) :=
  ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, Even (l+3) →
    (∑ x : X l, |bond l β t x - (1/2 + 2 * (polar l β t)^2)|^2) ≤ C

end FTOD.Two
