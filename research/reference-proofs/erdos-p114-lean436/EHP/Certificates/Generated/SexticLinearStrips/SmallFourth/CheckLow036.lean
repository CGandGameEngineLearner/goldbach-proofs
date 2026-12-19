module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow032

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow108_ok : grid.lowCorrect 1 708 6 rowLow108 := by decide +kernel

theorem rowLow109_ok : grid.lowCorrect 1 714 6 rowLow109 := by decide +kernel

theorem rowLow110_ok : grid.lowCorrect 1 720 6 rowLow110 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
