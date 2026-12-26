import Conjectures.TriangleLogSaving.Oe02.Lookup

namespace OE
open JG13KPrime
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem block_ok4 : rangeSliceAll 16 4 checkFirst = true := by decide +kernel

end OE
