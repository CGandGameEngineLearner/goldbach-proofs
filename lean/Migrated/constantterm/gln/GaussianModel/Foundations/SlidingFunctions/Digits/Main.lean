import GaussianModel.Foundations.SlidingFunctions.Digits.Styles
import GaussianModel.Foundations.SlidingFunctions.Digits.Staircase
import GaussianModel.Foundations.SlidingFunctions.Digits.LeadingDigits.Main
import GaussianModel.Foundations.SlidingFunctions.Digits.Scrambling.Main

namespace GaussianFoundations.SlidingFunctions

theorem exists_lead (L : Lin) [World L] [Motives.HasReadings L] (ℓ : ℕ) [Fact (1 < ℓ)] : ∃ R : Digits L ℓ, Nonempty (Lead R) :=
  let ⟨R⟩ := nonempty_digits L ℓ; ⟨R, R.nonempty_lead⟩

end GaussianFoundations.SlidingFunctions
