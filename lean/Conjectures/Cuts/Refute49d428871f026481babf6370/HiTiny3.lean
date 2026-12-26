import Conjectures.Cuts.Refute49d428871f026481babf6370.HiTiny
namespace RH.Hi

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65000 in
theorem test9 : testBlock 9 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65000 in
theorem test10 : testBlock 10 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65000 in
theorem test11 : testBlock 11 = true := by decide +kernel

end RH.Hi

