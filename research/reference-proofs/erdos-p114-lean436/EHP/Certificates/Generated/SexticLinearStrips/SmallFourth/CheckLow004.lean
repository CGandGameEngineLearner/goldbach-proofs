module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow000

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow012_ok : grid.lowCorrect 1 84 6 rowLow012 := by decide +kernel

theorem rowLow013_ok : grid.lowCorrect 1 84 12 rowLow013 := by decide +kernel

theorem rowLow014_ok : grid.lowCorrect 1 90 6 rowLow014 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
