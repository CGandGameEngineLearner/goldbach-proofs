import Mathlib

import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelRenewalGeometricApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {u : ℕ → ℝ} {c : ℝ}, u 0 = 1 → (∀ n, u (n + 1) = (1 + c) * u n) → ∀ n : ℕ, u n = (1 + c) ^ n) ∧ (∀ {s : ℕ → ℝ}, s 0 = 0 → (∀ n, s (n + 1) = s n + ((n : ℝ) + 1)) → ∀ n : ℕ, 2 * s n = (n : ℝ) * ((n : ℝ) + 1)) ∧ (∀ {ℓ : ℕ → ℝ} {c : ℝ}, (∀ i, ℓ i ≤ c) → ∀ n : ℕ, ∑ i ∈ Finset.range n, ℓ i ≤ (n : ℝ) * c))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_⟩
  · intro u c a b n
    induction n with
    | zero => simpa using a
    | succ n ih => rw [b, ih, pow_succ']
  · intro s a b n
    induction n with
    | zero => simp [a]
    | succ n ih => rw [b, Nat.cast_succ]; linarith
  · intro l c h n
    simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => h i)
