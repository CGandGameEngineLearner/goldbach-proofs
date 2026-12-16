module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow010

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow042_ok : grid.lowCorrect 1 270 6 rowLow042 := by decide +kernel

theorem rowLow043_ok : grid.lowCorrect 1 276 6 rowLow043 := by decide +kernel

theorem rowLow044_ok : grid.lowCorrect 1 276 12 rowLow044 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
