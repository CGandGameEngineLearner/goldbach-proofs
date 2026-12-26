import Conjectures.TriangleLogSaving.Ov03.Shared
import Conjectures.TriangleLogSaving.Oz02.Patterns

namespace OZFinite
open Finset

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem names :
    PairErasure.row 128 = u133 ∧
    PairErasure.row 135 = u140 ∧
    PairErasure.row 160 = u165 ∧
    PairErasure.row 62 = u65 ∧
    PairErasure.row 121 = u126 ∧
    PairErasure.row 65 = u68 ∧
    PairErasure.row 130 = u135 := by decide +kernel

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem inside_table : (OU02.winners.filter fun U => U ⊆ u165) = inside := by
  decide +kernel

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem anchor_table : (OV03.common.filter fun F => u165 ∈ F) = anchors := by
  decide +kernel

end OZFinite
