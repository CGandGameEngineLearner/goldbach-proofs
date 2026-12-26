import Conjectures.TriangleLogSaving.Pa05.Dim.Criterion

/- SPDX-License-Identifier: Apache-2.0
   Two repairs, tested independently on all the candidate supports. -/
namespace CollisionSpan

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem result12 : criterion 12 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem result13 : criterion 13 := by decide +kernel

end CollisionSpan
