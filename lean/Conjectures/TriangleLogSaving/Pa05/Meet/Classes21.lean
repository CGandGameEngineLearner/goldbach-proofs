import Conjectures.TriangleLogSaving.Pa05.Meet.ClassesCore

/- SPDX-License-Identifier: Apache-2.0
   Check the unordered pairs with first coordinate in this block. -/
namespace CollisionSpan.PairChecks
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem group21 : checked 21 30 := by decide +kernel
end CollisionSpan.PairChecks
