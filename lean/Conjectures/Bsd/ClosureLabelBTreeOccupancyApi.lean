import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelBTreeOccupancyApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 2 ≤ t → t - 1 ≤ 2 * t - 1 ∧ (2 * t - 1) - (t - 1) = t ∧ 1 ≤ t - 1 ∧ (2 * t - 1) + 1 = 2 * t) ∧ ((2 : ℝ) * 3 - 1 = 5 ∧ (5 : ℝ) < 6 ∧ (3 : ℝ) - 1 = 2 ∧ (6 : ℝ) / 2 = 3) ∧ (∀ {t : ℝ}, 0 < t → (t - 1) + (t - 1) + 1 = 2 * t - 1 ∧ (2 * t - 1) - (t - 1) = t ∧ t - 1 < 2 * t - 1 ∧ (t - 1) + 1 = t) ∧ (∀ {n b : ℝ}, 0 ≤ n → 2 ≤ b → 2 * n ≤ b * n ∧ b * n - 2 * n = (b - 2) * n ∧ n ≤ b * n ∧ 0 ≤ (b - 2) * n))) := by
  intro R _ _ α β _ _
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    exact ⟨by linarith, by ring, by linarith, by ring⟩
  · norm_num
  · intro t ht
    exact ⟨by ring, by ring, by linarith, by ring⟩
  · intro n b hn hb
    have h := mul_le_mul_of_nonneg_right hb hn
    exact ⟨h, by ring, by linarith, mul_nonneg (sub_nonneg.mpr hb) hn⟩
