module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow012

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow048_ok : grid.lowCorrect 1 300 12 rowLow048 := by decide +kernel

theorem rowLow049_ok : grid.lowCorrect 1 312 12 rowLow049 := by decide +kernel

theorem rowLow050_ok : grid.lowCorrect 1 312 24 rowLow050 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
