module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow019

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow069_ok : grid.lowCorrect 1 405 3 rowLow069 := by decide +kernel

theorem rowLow070_ok : grid.lowCorrect 1 408 3 rowLow070 := by decide +kernel

theorem rowLow071_ok : grid.lowCorrect 1 408 6 rowLow071 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
