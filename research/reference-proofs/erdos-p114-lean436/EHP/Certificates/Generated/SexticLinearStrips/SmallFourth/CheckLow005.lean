module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow001

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow015_ok : grid.lowCorrect 1 96 12 rowLow015 := by decide +kernel

theorem rowLow016_ok : grid.lowCorrect 1 108 12 rowLow016 := by decide +kernel

theorem rowLow017_ok : grid.lowCorrect 1 120 12 rowLow017 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
