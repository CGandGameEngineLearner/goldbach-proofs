import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelLcsDpApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {x y m : ℝ}, 0 ≤ x → 0 ≤ y → x ≤ m → y ≤ m → x ≤ m ∧ y ≤ m ∧ 0 ≤ m - x ∧ x + y ≤ 2 * m) ∧ ((4 : ℝ) + 1 = 5 ∧ (5 : ℝ) > 4 ∧ (5 : ℝ) - 1 = 4 ∧ (4 : ℝ) ≤ 5) ∧ (∀ {L a b : ℝ}, 0 ≤ L → L ≤ a → L ≤ b → L ≤ a ∧ L ≤ b ∧ 0 ≤ a - L ∧ L + L ≤ a + b) ∧ (∀ {d a b : ℝ}, d ≤ a → d ≤ b → d + 1 ≤ a + 1 ∧ d + 1 ≤ b + 1 ∧ (d + 1) - d = 1 ∧ d ≤ a))) := by
  intro R _ _ α β _ _
  refine ⟨?_,?_,?_,?_⟩
  · intro x y m _ _ h k
    exact ⟨h, k, sub_nonneg.mpr h, by linarith⟩
  · norm_num
  · intro L a b _ h k
    exact ⟨h, k, sub_nonneg.mpr h, add_le_add h k⟩
  · intro d a b h k
    exact ⟨by linarith, by linarith, by ring, h⟩
