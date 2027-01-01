import Conjectures.EdgePublic.FerroFixedLengthConcentration.Base

noncomputable section
namespace FTOD.FLC
open scoped Classical

def Cost (k : ℕ) : Prop := ∀ {β ε : ℝ}, 0 < β → 0 < ε → ∃ d : ℝ, 0 < d ∧
  ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ l : ℕ, ∃ c : X l → ℝ, ∀ a : X l → ℝ, (∀ x, |a x| ≤ 1) →
    total l β (fun σ => weight t σ * Real.exp (d*t*∑ x, a x*(long k σ x-c x))) ≤
      part l β t * Real.exp (ε*(d*t)*V l)

end FTOD.FLC
