module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow029

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow099_ok : grid.lowCorrect 1 624 12 rowLow099 := by decide +kernel

theorem rowLow100_ok : grid.lowCorrect 1 636 12 rowLow100 := by decide +kernel

theorem rowLow101_ok : grid.lowCorrect 1 648 12 rowLow101 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
