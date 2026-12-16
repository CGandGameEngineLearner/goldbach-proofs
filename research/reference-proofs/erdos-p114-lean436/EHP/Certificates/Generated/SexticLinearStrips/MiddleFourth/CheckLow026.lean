module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow022

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow078_ok : grid.lowCorrect 1 420 6 rowLow078 := by decide +kernel

theorem rowLow079_ok : grid.lowCorrect 1 420 12 rowLow079 := by decide +kernel

theorem rowLow080_ok : grid.lowCorrect 1 423 3 rowLow080 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
