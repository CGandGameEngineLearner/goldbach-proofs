import Conjectures.Cuts.Refute49d428871f026481babf6370.HiTiny
namespace RH.Hi

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65000 in
theorem test12 : testBlock 12 = true := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 65000 in
theorem test13 : testBlock 13 = true := by decide +kernel

end RH.Hi

