import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Cuts.Refute5a08f0771f54d51d0634dd84 : ¬ ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {i n : ℝ}, 0 ≤ i → i ≤ n → i ≤ n ∧ 0 ≤ n - i ∧ i + (n - i) = n ∧ i - 1 < i) ∧ ((6 : ℝ) - 1 = 5 ∧ (5 : ℝ) < 6 ∧ (6 : ℝ) / 2 = 3 ∧ (3 : ℝ) ≤ 6) ∧ (∀ {r n : ℝ}, 0 ≤ r → r < n → r ≤ n ∧ 0 < n - r ∧ r + (n - r) = n ∧ r / 2 ≤ n) ∧ (∀ {a b n : ℝ}, a ≤ n → b ≤ n → a ≤ n ∧ b ≤ n ∧ a + b ≤ 2 * n ∧ a - b ≤ n))) := by
  intro h
  have bad := (h (R := ℝ) (α := ℝ) (β := ℝ)).2.2.2 (show (0 : ℝ) ≤ 0 from le_rfl) (show (-1 : ℝ) ≤ 0 by norm_num)
  norm_num at bad
