import Mathlib
import Conjectures.TriangleLogSaving.Lc10.Core
import Conjectures.TriangleLogSaving.Lc10.WitnessDataA
import Conjectures.TriangleLogSaving.Lc10.WitnessDataB
import Conjectures.TriangleLogSaving.Lc10.WitnessDataC

namespace LCTen

set_option maxHeartbeats 1000000 in
theorem visible : ∃ P : Finset ℕ, P ⊆ Finset.Icc 2 D ∧ 9000 ≤ P.card ∧ ∀ p ∈ P, {p} ∈ B := by
  have hAB := roster_join harvestedA harvestedB (by decide) (by decide)
  have h := roster_join hAB harvestedC (by decide) (by decide)
  exact roster_done h (by decide +kernel) (core_ok (by decide +kernel))

end LCTen
