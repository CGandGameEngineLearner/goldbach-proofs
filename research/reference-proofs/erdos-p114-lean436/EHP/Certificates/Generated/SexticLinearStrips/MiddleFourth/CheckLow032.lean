module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow028

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow096_ok : grid.lowCorrect 1 600 24 rowLow096 := by decide +kernel

theorem rowLow097_ok : grid.lowCorrect 1 624 24 rowLow097 := by decide +kernel

theorem rowLow098_ok : grid.lowCorrect 1 648 24 rowLow098 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
