import Conjectures.EdgePublic.FerroHalfCircleClockTail.Base

noncomputable section
namespace FTOD.HC
open scoped Classical

def Cost : Prop := ∀ {β ε : ℝ}, 0 < β → 0 < ε → ∃ d : ℝ, 0 < d ∧
  ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ l : ℕ, ∃ c : X l → ℝ, ∀ a : X l → ℝ, (∀ x, |a x| ≤ 1) →
    slab l β t (fun A => Real.exp (d*t*∑ x, a x*(miss x A-c x))) ≤
      part l β t * Real.exp (ε*(d*t)*V l)

end FTOD.HC
