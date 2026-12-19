module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow011

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow045_ok : grid.lowCorrect 1 276 12 rowLow045 := by decide +kernel

theorem rowLow046_ok : grid.lowCorrect 1 288 12 rowLow046 := by decide +kernel

theorem rowLow047_ok : grid.lowCorrect 1 288 24 rowLow047 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
