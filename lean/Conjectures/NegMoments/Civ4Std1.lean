import Mathlib
import Conjectures.Goldbach.Rfc11DescendingTail

theorem Conjectures.NegMoments.Civ4Std1 : (∀ n : Nat, n + 0 = n ∧ 0 + n = n) := by
  intro n
  exact ⟨Nat.add_zero n, Nat.zero_add n⟩
