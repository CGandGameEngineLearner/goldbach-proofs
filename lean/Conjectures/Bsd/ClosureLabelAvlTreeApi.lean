import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelAvlTreeApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {l r : ℝ}, -1 ≤ l - r → l - r ≤ 1 → l ≤ r + 1 ∧ r ≤ l + 1 ∧ l - r ≤ 1 ∧ -1 ≤ l - r) ∧ ((3 : ℝ) - 2 = 1 ∧ (1 : ℝ) ≤ 1 ∧ (2 : ℝ) + 1 = 3 ∧ (3 : ℝ) > 2) ∧ (∀ {h l r : ℝ}, l ≤ h → r ≤ h → h ≤ l + 1 → l ≤ h ∧ r ≤ h ∧ h - l ≤ 1 ∧ l + r ≤ 2 * h) ∧ (∀ {n h : ℝ}, 0 ≤ n → 0 ≤ h → h ≤ n → h ≤ n ∧ 0 ≤ n - h ∧ h + (n - h) = n ∧ h / 2 ≤ n))) := by
  intro R _ _ α β _ _
  refine ⟨?_,?_,?_,?_⟩
  · intro l r h k
    exact ⟨by linarith, by linarith, k, h⟩
  · norm_num
  · intro h l r a b c
    exact ⟨a, b, by linarith, by linarith⟩
  · intro n h _ a b
    exact ⟨b, sub_nonneg.mpr b, by ring, by linarith⟩
