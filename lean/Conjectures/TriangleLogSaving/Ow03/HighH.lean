import Conjectures.TriangleLogSaving.Ow03.HighCore

namespace OW03

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem blockH14 : ((high.drop 2765).take 163).all highOK = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem blockH15 : (high.drop 2928).all highOK = true := by decide +kernel

end OW03
