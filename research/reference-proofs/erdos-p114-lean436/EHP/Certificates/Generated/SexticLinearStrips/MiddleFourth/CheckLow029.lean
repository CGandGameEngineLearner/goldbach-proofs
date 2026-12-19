module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow025

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow087_ok : grid.lowCorrect 1 456 24 rowLow087 := by decide +kernel

theorem rowLow088_ok : grid.lowCorrect 1 468 12 rowLow088 := by decide +kernel

theorem rowLow089_ok : grid.lowCorrect 1 480 24 rowLow089 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
