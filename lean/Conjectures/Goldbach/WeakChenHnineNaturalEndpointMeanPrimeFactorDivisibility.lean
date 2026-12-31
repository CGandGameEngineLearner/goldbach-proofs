import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.Goldbach.WeakChenHnineNaturalEndpointMeanPrimeFactorDivisibility : (∀ a b m : ℕ,
  a.Prime → b.Prime → m = a * b →
  a ∣ m ∧ b ∣ m ∧ ¬ a = 1 ∧ ¬ b = 1) := by
  classical
  intros
  first
  | omega
  | (solve | nlinarith)
  | (solve | grind)
  | (solve | grind [abs_le, abs_of_neg, abs_of_pos])
  | (solve | aesop (config := { maxRuleApplications := 120 }))
