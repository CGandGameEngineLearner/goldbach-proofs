import Conjectures.TriangleLogSaving.Ow03.HighCore

namespace OW03

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem blockH12 : ((high.drop 2376).take 210).all highOK = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem blockH13 : ((high.drop 2586).take 179).all highOK = true := by decide +kernel

end OW03
