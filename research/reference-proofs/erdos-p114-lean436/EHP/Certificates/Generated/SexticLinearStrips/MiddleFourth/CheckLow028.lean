module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow024

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow084_ok : grid.lowCorrect 1 438 6 rowLow084 := by decide +kernel

theorem rowLow085_ok : grid.lowCorrect 1 444 12 rowLow085 := by decide +kernel

theorem rowLow086_ok : grid.lowCorrect 1 456 12 rowLow086 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
