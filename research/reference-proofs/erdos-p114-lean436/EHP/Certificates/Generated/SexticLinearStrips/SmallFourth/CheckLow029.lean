module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow025

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow087_ok : grid.lowCorrect 1 546 6 rowLow087 := by decide +kernel

theorem rowLow088_ok : grid.lowCorrect 1 552 6 rowLow088 := by decide +kernel

theorem rowLow089_ok : grid.lowCorrect 1 558 6 rowLow089 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
