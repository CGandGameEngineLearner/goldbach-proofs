module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow000

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow012_ok : grid.lowCorrect 1 168 12 rowLow012 := by decide +kernel

theorem rowLow013_ok : grid.lowCorrect 1 168 24 rowLow013 := by decide +kernel

theorem rowLow014_ok : grid.lowCorrect 1 180 12 rowLow014 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
