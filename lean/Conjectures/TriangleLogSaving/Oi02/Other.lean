import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Blocks

namespace Orchard.Seeds
set_option maxRecDepth 90000 in
set_option maxHeartbeats 120000000 in
theorem exactSet : arrange redCodes = exceptional := by decide +kernel
end Orchard.Seeds
