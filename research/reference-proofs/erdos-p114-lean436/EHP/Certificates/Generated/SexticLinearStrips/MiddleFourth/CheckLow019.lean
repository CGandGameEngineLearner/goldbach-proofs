module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow015

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow057_ok : grid.lowCorrect 1 360 24 rowLow057 := by decide +kernel

theorem rowLow058_ok : grid.lowCorrect 1 366 6 rowLow058 := by decide +kernel

theorem rowLow059_ok : grid.lowCorrect 1 372 6 rowLow059 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
