import Conjectures.TriangleLogSaving.Pa05.Dim.Criterion

/- SPDX-License-Identifier: Apache-2.0
   Two repairs, tested independently on all the candidate supports. -/
namespace CollisionSpan

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem result22 : criterion 22 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem result23 : criterion 23 := by decide +kernel

end CollisionSpan
