module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow027

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow093_ok : grid.lowCorrect 1 582 6 rowLow093 := by decide +kernel

theorem rowLow094_ok : grid.lowCorrect 1 588 6 rowLow094 := by decide +kernel

theorem rowLow095_ok : grid.lowCorrect 1 588 12 rowLow095 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
