module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow030

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow102_ok : grid.lowCorrect 1 720 24 rowLow102 := by decide +kernel

theorem rowLow103_ok : grid.lowCorrect 1 720 48 rowLow103 := by decide +kernel

theorem rowLow104_ok : grid.lowCorrect 1 744 24 rowLow104 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
