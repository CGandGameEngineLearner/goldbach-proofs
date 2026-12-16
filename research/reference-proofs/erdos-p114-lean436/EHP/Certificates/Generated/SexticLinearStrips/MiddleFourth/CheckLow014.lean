module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow010

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow042_ok : grid.lowCorrect 1 264 12 rowLow042 := by decide +kernel

theorem rowLow043_ok : grid.lowCorrect 1 264 24 rowLow043 := by decide +kernel

theorem rowLow044_ok : grid.lowCorrect 1 270 6 rowLow044 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
