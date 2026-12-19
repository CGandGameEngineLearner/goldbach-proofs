module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow027

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow093_ok : grid.lowCorrect 1 552 24 rowLow093 := by decide +kernel

theorem rowLow094_ok : grid.lowCorrect 1 564 12 rowLow094 := by decide +kernel

theorem rowLow095_ok : grid.lowCorrect 1 576 24 rowLow095 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
