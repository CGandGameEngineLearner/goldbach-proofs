import Conjectures.Cuts.Refute49d428871f026481babf6370.HiIndex
namespace RH.Hi
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem ready8 : testDirectory 8 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem good8 : checkLine 8 = true := by decide +kernel

end RH.Hi
