module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow033

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow111_ok : grid.lowCorrect 1 720 12 rowLow111 := by decide +kernel

theorem rowLow112_ok : grid.lowCorrect 1 726 6 rowLow112 := by decide +kernel

theorem rowLow113_ok : grid.lowCorrect 1 732 12 rowLow113 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
