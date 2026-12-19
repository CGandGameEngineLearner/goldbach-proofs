module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow030_ok : grid.lowCorrect 1 210 6 rowLow030 := by decide +kernel

theorem rowLow031_ok : grid.lowCorrect 1 216 6 rowLow031 := by decide +kernel

theorem rowLow032_ok : grid.lowCorrect 1 222 6 rowLow032 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
