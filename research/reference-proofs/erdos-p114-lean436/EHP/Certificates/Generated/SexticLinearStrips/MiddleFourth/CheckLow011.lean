module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow007

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow033_ok : grid.lowCorrect 1 234 6 rowLow033 := by decide +kernel

theorem rowLow034_ok : grid.lowCorrect 1 237 3 rowLow034 := by decide +kernel

theorem rowLow035_ok : grid.lowCorrect 1 240 6 rowLow035 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
