import Conjectures.TriangleLogSaving.Ow03.HighCore

namespace OW03

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem blockH6 : ((high.drop 1151).take 261).all highOK = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem blockH7 : ((high.drop 1412).take 226).all highOK = true := by decide +kernel

end OW03
