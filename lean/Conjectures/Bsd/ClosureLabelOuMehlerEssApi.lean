import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelOuMehlerEssApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {v : ℕ → ℝ} {s : ℝ}, (∀ n, v (n + 1) = v n / 4 + 3 * s / 4) → ∀ n : ℕ, v n = s + (v 0 - s) / 4 ^ n) ∧ (∀ {m : ℕ → ℝ} {q mu : ℝ}, (∀ n, m (n + 1) = q * m n + (1 - q) * mu) → ∀ n : ℕ, m n = mu + q ^ n * (m 0 - mu)) ∧ (∀ {w : ℝ}, 0 ≤ w → w ≤ 1 → 1 ≤ 1 / (w ^ 2 + (1 - w) ^ 2) ∧ 1 / (w ^ 2 + (1 - w) ^ 2) ≤ 2) ∧ (∀ {s t k : ℝ}, 0 ≤ s → 0 ≤ t → Real.exp (-(s + t) * k ^ 2) = Real.exp (-s * k ^ 2) * Real.exp (-t * k ^ 2) ∧ Real.exp (-s * k ^ 2) ≤ 1))) := by
  intro R _ _ α β _ _
  refine ⟨?_,?_,?_,?_⟩
  · intro v s h n
    induction n with
    | zero => ring
    | succ n ih => rw [h, ih, pow_succ]; ring
  · intro m q u h n
    induction n with
    | zero => ring
    | succ n ih => rw [h, ih, pow_succ]; ring
  · intro w hw hw'
    have hp : 0 < w ^ 2 + (1 - w) ^ 2 := by nlinarith [sq_nonneg (w - 1/2)]
    rw [le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> nlinarith [sq_nonneg (w-1/2)]
  · intro s t k hs ht
    rw [← Real.exp_add, Real.exp_le_one_iff]
    exact ⟨congrArg Real.exp (by ring),mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)⟩
