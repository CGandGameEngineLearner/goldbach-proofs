module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow020

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow072_ok : grid.lowCorrect 1 408 12 rowLow072 := by decide +kernel

theorem rowLow073_ok : grid.lowCorrect 1 411 3 rowLow073 := by decide +kernel

theorem rowLow074_ok : grid.lowCorrect 1 414 3 rowLow074 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
