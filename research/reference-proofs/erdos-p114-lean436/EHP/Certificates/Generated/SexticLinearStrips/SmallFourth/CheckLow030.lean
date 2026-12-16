module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow026

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow090_ok : grid.lowCorrect 1 564 6 rowLow090 := by decide +kernel

theorem rowLow091_ok : grid.lowCorrect 1 570 6 rowLow091 := by decide +kernel

theorem rowLow092_ok : grid.lowCorrect 1 576 6 rowLow092 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
