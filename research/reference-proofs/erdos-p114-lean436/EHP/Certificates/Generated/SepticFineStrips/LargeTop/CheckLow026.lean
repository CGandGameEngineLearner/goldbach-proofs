module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow022

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow078_ok : grid.lowCorrect 1 1600 32 rowLow078 := by decide +kernel

theorem rowLow079_ok : grid.lowCorrect 1 1600 64 rowLow079 := by decide +kernel

theorem rowLow080_ok : grid.lowCorrect 1 1632 32 rowLow080 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
