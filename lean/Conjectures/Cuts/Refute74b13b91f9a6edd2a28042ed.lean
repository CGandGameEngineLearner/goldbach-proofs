import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Cuts.Refute74b13b91f9a6edd2a28042ed : ¬ ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, a ≤ b → a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b ∧ (a + b) / 2 - a = (b - a) / 2 ∧ b - (a + b) / 2 = (b - a) / 2) ∧ (∀ {w : ℝ}, 0 ≤ w → w / 2 ^ 10 = w / 1024 ∧ w / 1024 ≤ w ∧ ((1 : ℝ) / 2) ^ 10 = 1 / 1024) ∧ (((1 : ℝ) + 2) / 2 = 3 / 2 ∧ ((3 : ℝ) / 2) ^ 2 = 9 / 4 ∧ ((1 : ℝ) + 3 / 2) / 2 = 5 / 4 ∧ ((5 : ℝ) / 4) ^ 2 = 25 / 16 ∧ (25 : ℝ) / 16 < 2 ∧ 2 < 9 / 4) ∧ (∀ {e : ℝ}, 0 ≤ e → e ≤ 1 / 1024 → e < 1 / 1000 ∧ e ≤ 1 / 512 ∧ e ≤ 1))) := by
  intro h
  have hh := h (R:=ℝ) (α:=ℝ) (β:=ℝ)
  have bad : (2 : ℕ) < 9 / 4 := hh.2.2.1.2.2.2.2.2
  norm_num at bad
