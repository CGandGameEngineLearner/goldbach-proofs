module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow023

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow081_ok : grid.lowCorrect 1 426 6 rowLow081 := by decide +kernel

theorem rowLow082_ok : grid.lowCorrect 1 432 6 rowLow082 := by decide +kernel

theorem rowLow083_ok : grid.lowCorrect 1 432 12 rowLow083 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
