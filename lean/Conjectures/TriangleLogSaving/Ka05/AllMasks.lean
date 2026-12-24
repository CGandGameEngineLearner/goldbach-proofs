import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Primes2

namespace RepairFamily
open Finset Extra
open JRSeven (D)

theorem all_masks : Masks := by
  intro q hq
  simp [lost] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact parity28
  · exact parity29
  · exact parity30
  · exact parity31
  · exact parity33
  · exact parity35
  · exact parity52
  · exact parity75
  · exact parity78

end RepairFamily
