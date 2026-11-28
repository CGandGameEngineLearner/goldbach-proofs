import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

theorem Conjectures.Cuts.Taskb1bc5e32f56899629c2a5ec8 : (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → (0 : ℝ) < ↑x1 / Real.log ↑x1 ^ (2 : ℕ)) := by
  intro x hx
  have h1 : (1:ℝ) < (x:ℝ) := by exact_mod_cast hx
  have h2 : (0:ℝ) < Real.log (x:ℝ) := Real.log_pos h1
  have h3 : (0:ℝ) < (x:ℝ) := by linarith
  exact div_pos h3 (pow_pos h2 2)
