import Conjectures.Cuts.Refute49d428871f026481babf6370.HiTiny
namespace RH.Hi

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65000 in
theorem test6 : testBlock 6 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65000 in
theorem test7 : testBlock 7 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65000 in
theorem test8 : testBlock 8 = true := by decide +kernel

end RH.Hi

