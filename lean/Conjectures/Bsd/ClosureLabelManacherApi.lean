import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelManacherApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {r n : ℝ}, 1 ≤ r → r ≤ n → 2 * r - 1 ≤ 2 * n - 1 ∧ 1 ≤ 2 * r - 1 ∧ (2 * r - 1) + 1 = 2 * r ∧ r - 1 < r) ∧ ((2 : ℝ) * 5 - 1 = 9 ∧ (9 : ℝ) < 11 ∧ (11 : ℝ) - 9 = 2 ∧ (5 : ℝ) - 1 = 4) ∧ (∀ {c i : ℝ}, (2 * c - i) + i = 2 * c ∧ (2 * c - i) - c = c - i ∧ i - c = -(c - i) ∧ (2 * c - i) - i = 2 * (c - i)) ∧ (∀ {i r R : ℝ}, 0 ≤ r → i + r ≤ R → i ≤ R ∧ r ≤ R - i ∧ 0 ≤ R - (i + r) ∧ (i + r) - i = r))) := by
  intro R _ _ α β _ _
  refine ⟨?_,?_,?_,?_⟩
  · intro r n hr hn
    exact ⟨by linarith, by linarith, by ring, by linarith⟩
  · norm_num
  · intro c i
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro i r R hr h
    exact ⟨by linarith, by linarith, by linarith, by ring⟩
