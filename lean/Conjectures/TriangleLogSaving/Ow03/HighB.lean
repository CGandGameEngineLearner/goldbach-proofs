import Conjectures.TriangleLogSaving.Ow03.HighCore

namespace OW03

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem blockH2 : ((high.drop 453).take 185).all highOK = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem blockH3 : ((high.drop 638).take 180).all highOK = true := by decide +kernel

end OW03
