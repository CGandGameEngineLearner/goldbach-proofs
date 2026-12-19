module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow013

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow051_ok : grid.lowCorrect 1 324 12 rowLow051 := by decide +kernel

theorem rowLow052_ok : grid.lowCorrect 1 336 12 rowLow052 := by decide +kernel

theorem rowLow053_ok : grid.lowCorrect 1 336 24 rowLow053 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
