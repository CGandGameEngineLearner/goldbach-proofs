module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow030

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow102_ok : grid.lowCorrect 1 660 12 rowLow102 := by decide +kernel

theorem rowLow103_ok : grid.lowCorrect 1 672 12 rowLow103 := by decide +kernel

theorem rowLow104_ok : grid.lowCorrect 1 684 6 rowLow104 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
