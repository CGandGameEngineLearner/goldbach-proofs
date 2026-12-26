import Conjectures.Cuts.Refute49d428871f026481babf6370.HiTiny
namespace RH.Hi

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65000 in
theorem test0 : testBlock 0 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65000 in
theorem test1 : testBlock 1 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65000 in
theorem test2 : testBlock 2 = true := by decide +kernel

end RH.Hi

