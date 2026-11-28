import Mathlib

namespace Conjectures.Cuts

theorem Task05ce7b11f1a78ec70d9a130d : ∀ (x1 : Finset ℕ) (x2 : ℕ → Prop) [x3 : DecidablePred x2], (↑x1.card : ℝ) = (↑(Finset.filter x2 x1).card : ℝ) + (↑{x4 ∈ x1 | ¬x2 x4}.card : ℝ) := by
  intro x1 x2 _
  have h : x1.card = (Finset.filter x2 x1).card + {x4 ∈ x1 | ¬x2 x4}.card :=
    (Finset.card_filter_add_card_filter_not (s := x1) x2).symm
  exact_mod_cast h

end Conjectures.Cuts
