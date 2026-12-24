import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Matrix78

namespace RepairFamily
open Finset Extra
open JRSeven (D)

theorem all_columns : ∀ q ∈ swaps, Sound q ∧ solid q := by
  intro q hq
  simp [swaps] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨marks29,sums29⟩
  · exact ⟨marks30,sums30⟩
  · exact ⟨marks31,sums31⟩
  · exact ⟨marks33,sums33⟩
  · exact ⟨marks35,sums35⟩
  · exact ⟨marks52,sums52⟩
  · exact ⟨marks75,sums75⟩
  · exact ⟨marks78,sums78⟩

end RepairFamily
