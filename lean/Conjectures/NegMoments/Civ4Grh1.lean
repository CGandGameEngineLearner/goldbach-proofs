import Mathlib
import Lib.Base

theorem Conjectures.NegMoments.Civ4Grh1 : (∀ n : Nat, n * 1 = n ∧ 1 * n = n) := by
  intro n
  exact ⟨Nat.mul_one n, Nat.one_mul n⟩
