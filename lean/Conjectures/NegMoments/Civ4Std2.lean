import Mathlib
import Conjectures.NegMoments.Civ4Std2.Helper

theorem Conjectures.NegMoments.Civ4Std2 : (∀ a b : Nat, a + b = b + a ∧ a * b = b * a) := by
  intro a b
  exact civ4_helper_comm a b
