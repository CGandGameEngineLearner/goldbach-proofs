module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow009

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow039_ok : grid.lowCorrect 1 252 12 rowLow039 := by decide +kernel

theorem rowLow040_ok : grid.lowCorrect 1 258 6 rowLow040 := by decide +kernel

theorem rowLow041_ok : grid.lowCorrect 1 264 6 rowLow041 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
