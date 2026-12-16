module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow024

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow084_ok : grid.lowCorrect 1 528 12 rowLow084 := by decide +kernel

theorem rowLow085_ok : grid.lowCorrect 1 540 6 rowLow085 := by decide +kernel

theorem rowLow086_ok : grid.lowCorrect 1 540 12 rowLow086 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
