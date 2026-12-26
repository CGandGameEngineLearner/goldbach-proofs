import Conjectures.Cuts.Refute49d428871f026481babf6370.HiIndex
namespace RH.Hi
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem ready20 : testDirectory 20 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem good20 : checkLine 20 = true := by decide +kernel

end RH.Hi
