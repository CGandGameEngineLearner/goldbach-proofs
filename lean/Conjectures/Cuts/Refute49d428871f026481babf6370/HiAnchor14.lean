import Conjectures.Cuts.Refute49d428871f026481babf6370.HiIndex
namespace RH.Hi
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem ready14 : testDirectory 14 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem good14 : checkLine 14 = true := by decide +kernel

end RH.Hi
