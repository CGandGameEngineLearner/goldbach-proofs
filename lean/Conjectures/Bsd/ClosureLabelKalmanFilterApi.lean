import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelKalmanFilterApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {P R K : ℝ}, 0 ≤ P → 0 < R → (1 - K) ^ 2 * P + K ^ 2 * R = P * R / (P + R) + (P + R) * (K - P / (P + R)) ^ 2 ∧ P * R / (P + R) ≤ P ∧ P * R / (P + R) ≤ R ∧ 0 ≤ P / (P + R) ∧ P / (P + R) ≤ 1) ∧ (∀ {P R : ℝ}, 0 < P → 0 < R → (1 - P / (P + R)) * P = P * R / (P + R) ∧ 1 / (P * R / (P + R)) = 1 / P + 1 / R ∧ P * R / (P + R) < P ∧ P * R / (P + R) < R) ∧ (∀ {P R H K m y x v : ℝ}, 0 < R → 0 ≤ P → K = P * H / (H ^ 2 * P + R) → (m + K * (y - H * m)) - x = (1 - K * H) * (m - x) + K * (y - H * x) ∧ (1 - K * H) * P = P * R / (H ^ 2 * P + R) ∧ 0 ≤ H ^ 2 * P + R) ∧ (∀ {P Q A : ℝ}, 0 ≤ P → 0 ≤ Q → 0 ≤ A ^ 2 * P + Q ∧ Q ≤ A ^ 2 * P + Q ∧ (|A| ≤ 1 → A ^ 2 * P + Q ≤ P + Q)) ∧ (∀ {P R1 R2 : ℝ}, 0 < P → 0 < R1 → 0 < R2 → 1 / (P * R1 / (P + R1) * R2 / (P * R1 / (P + R1) + R2)) = 1 / P + 1 / R1 + 1 / R2))) := by
  intro R _ _ α β _ _
  have invsum {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
      1 / (p * r / (p + r)) = 1 / p + 1 / r := by
    field_simp
    <;> ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p r k hp hr
    have hs : 0 < p + r := by positivity
    refine ⟨?_, (div_le_iff₀ hs).mpr ?_, (div_le_iff₀ hs).mpr ?_, by positivity,
      (div_le_one hs).mpr (by linarith)⟩
    · field_simp
      <;> ring
    · nlinarith [sq_nonneg p]
    · nlinarith [sq_nonneg r]
  · intro p r hp hr
    have hs : 0 < p + r := by positivity
    refine ⟨?_,invsum hp hr,(div_lt_iff₀ hs).mpr ?_,(div_lt_iff₀ hs).mpr ?_⟩
    · field_simp
      <;> ring
    · nlinarith [mul_pos hp hp]
    · nlinarith [mul_pos hr hr]
  · intro p r h k m y x v hr hp hk
    have hs : 0 < h ^ 2 * p + r := by positivity
    refine ⟨by ring,?_,hs.le⟩
    rw [hk]
    field_simp
    <;> ring
  · intro p q a hp hq
    have hs := mul_nonneg (sq_nonneg a) hp
    refine ⟨add_nonneg hs hq,le_add_of_nonneg_left hs,?_⟩
    intro ha
    have h2 : a ^ 2 ≤ 1 := by
      nlinarith [sq_abs a,abs_nonneg a]
    exact add_le_add_left (mul_le_of_le_one_left hp h2) q
  · intro p r s hp hr hs
    rw [invsum (show 0 < p * r / (p + r) by positivity) hs,invsum hp hr]
