module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow014

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow054_ok : grid.lowCorrect 1 348 12 rowLow054 := by decide +kernel

theorem rowLow055_ok : grid.lowCorrect 1 360 6 rowLow055 := by decide +kernel

theorem rowLow056_ok : grid.lowCorrect 1 360 12 rowLow056 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
