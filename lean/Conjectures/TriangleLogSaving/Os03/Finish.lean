import Mathlib
import Conjectures.TriangleLogSaving.Os03.Combine
import Conjectures.TriangleLogSaving.Os03.Dimension

namespace F
open Finset
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem result : (∀ H, ten H → (act H).card ≤ 2) ∧ P.card = 12 ∧ (P.filter fun A => fullRank (B ∪ A)).card = 8 := by
  have v : detects := by
    intro C i ha
    exact live_axis ha
  refine ⟨fun H h => (upper_rows v H h).1,?_⟩
  rw [all_pairs v]
  exact ⟨book_card,full_count⟩
end F
