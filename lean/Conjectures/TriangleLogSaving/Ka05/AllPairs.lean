import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Color78

namespace RepairFamily
open Finset Extra
open JRSeven (D)

theorem all_pairs : ∀ q ∈ swaps, PairGood q := by
  intro q hq
  simp [swaps] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pair29
  · exact pair30
  · exact pair31
  · exact pair33
  · exact pair35
  · exact pair52
  · exact pair75
  · exact pair78

end RepairFamily
