module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow016

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow060_ok : grid.lowCorrect 1 372 12 rowLow060 := by decide +kernel

theorem rowLow061_ok : grid.lowCorrect 1 378 6 rowLow061 := by decide +kernel

theorem rowLow062_ok : grid.lowCorrect 1 384 6 rowLow062 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
