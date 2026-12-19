module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow017

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow063_ok : grid.lowCorrect 1 378 6 rowLow063 := by decide +kernel

theorem rowLow064_ok : grid.lowCorrect 1 384 12 rowLow064 := by decide +kernel

theorem rowLow065_ok : grid.lowCorrect 1 396 6 rowLow065 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
