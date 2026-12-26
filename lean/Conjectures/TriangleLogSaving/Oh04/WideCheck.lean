import Conjectures.TriangleLogSaving.Oh04.WideData
namespace OI

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 150000 in
theorem wide_check :
    Search.run true wideRules wideInstr wideAccept 175 1 0 0 ≠ 0 := by decide +kernel

end OI
