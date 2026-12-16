module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow036_ok : grid.lowCorrect 1 240 12 rowLow036 := by decide +kernel

theorem rowLow037_ok : grid.lowCorrect 1 246 6 rowLow037 := by decide +kernel

theorem rowLow038_ok : grid.lowCorrect 1 252 6 rowLow038 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
