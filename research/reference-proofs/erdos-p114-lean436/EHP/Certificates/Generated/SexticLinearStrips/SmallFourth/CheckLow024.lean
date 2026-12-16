module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow020

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow072_ok : grid.lowCorrect 1 432 6 rowLow072 := by decide +kernel

theorem rowLow073_ok : grid.lowCorrect 1 432 12 rowLow073 := by decide +kernel

theorem rowLow074_ok : grid.lowCorrect 1 438 6 rowLow074 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
