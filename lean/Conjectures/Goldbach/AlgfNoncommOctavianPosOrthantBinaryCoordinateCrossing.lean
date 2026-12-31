import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.Goldbach.AlgfNoncommOctavianPosOrthantBinaryCoordinateCrossing : (∀ w y z : Fin 8 → ℤ,
  (∀ i : Fin 8, 0 < y i ∧ 0 < z i ∧ y i + z i = 2 * w i) →
  ∀ i : Fin 8, (y i = z i → y i = w i ∧ z i = w i) ∧ (y i < w i → w i < z i) ∧ (w i < y i → z i < w i)) := by
  classical
  intros
  first
  | omega
  | (solve | nlinarith)
  | (solve | grind)
  | (solve | grind [abs_le, abs_of_neg, abs_of_pos])
  | (solve | aesop (config := { maxRuleApplications := 120 }))
