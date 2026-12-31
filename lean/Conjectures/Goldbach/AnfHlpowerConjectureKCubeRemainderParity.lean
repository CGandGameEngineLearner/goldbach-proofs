import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.AnfHlpowerConjectureKCubeRemainderParity : (∀ N₀ n p m : ℕ,
  N₀ ≤ n → p.Prime → n = p + m ^ 3 →
  p % 2 = (n - m ^ 3) % 2 ∧ m ^ 3 + 2 ≤ n ∧ p ≤ n ∧ 2 ≤ n) := by
  intro N₀ n p m
  intros
  have := (show Nat.Prime p by assumption).two_le
  repeat' apply And.intro
  all_goals first | assumption | omega | grind
