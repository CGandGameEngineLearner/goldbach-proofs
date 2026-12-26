import Conjectures.TriangleLogSaving.Ow03.HighCore

namespace OW03

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem blockH8 : ((high.drop 1638).take 195).all highOK = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem blockH9 : ((high.drop 1833).take 173).all highOK = true := by decide +kernel

end OW03
