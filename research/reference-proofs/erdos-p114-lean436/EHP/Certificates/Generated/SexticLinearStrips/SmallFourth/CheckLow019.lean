module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow015

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow057_ok : grid.lowCorrect 1 354 6 rowLow057 := by decide +kernel

theorem rowLow058_ok : grid.lowCorrect 1 360 6 rowLow058 := by decide +kernel

theorem rowLow059_ok : grid.lowCorrect 1 360 12 rowLow059 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
