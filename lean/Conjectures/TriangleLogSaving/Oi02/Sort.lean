import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Blocks

namespace Orchard.Seeds
set_option maxRecDepth 90000 in
set_option maxHeartbeats 300000000 in
theorem roll : let l := arrange localCodes
               l.length = 4781 ∧ ascending l = true := by decide +kernel
end Orchard.Seeds
