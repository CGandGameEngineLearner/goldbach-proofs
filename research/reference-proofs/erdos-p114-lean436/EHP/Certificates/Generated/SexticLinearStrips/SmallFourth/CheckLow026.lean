module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow022

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow078_ok : grid.lowCorrect 1 456 12 rowLow078 := by decide +kernel

theorem rowLow079_ok : grid.lowCorrect 1 468 12 rowLow079 := by decide +kernel

theorem rowLow080_ok : grid.lowCorrect 1 480 12 rowLow080 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
