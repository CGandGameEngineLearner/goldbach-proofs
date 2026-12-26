import Conjectures.Cuts.Refute49d428871f026481babf6370.HiTiny
namespace RH.Hi

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65000 in
theorem test3 : testBlock 3 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65000 in
theorem test4 : testBlock 4 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65000 in
theorem test5 : testBlock 5 = true := by decide +kernel

end RH.Hi

