module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow030_ok : grid.lowCorrect 1 228 12 rowLow030 := by decide +kernel

theorem rowLow031_ok : grid.lowCorrect 1 231 3 rowLow031 := by decide +kernel

theorem rowLow032_ok : grid.lowCorrect 1 234 3 rowLow032 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
