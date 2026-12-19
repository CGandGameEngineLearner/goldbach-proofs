module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow018

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow066_ok : grid.lowCorrect 1 396 12 rowLow066 := by decide +kernel

theorem rowLow067_ok : grid.lowCorrect 1 402 3 rowLow067 := by decide +kernel

theorem rowLow068_ok : grid.lowCorrect 1 402 6 rowLow068 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
