module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow017

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow063_ok : grid.lowCorrect 1 1216 16 rowLow063 := by decide +kernel

theorem rowLow064_ok : grid.lowCorrect 1 1216 32 rowLow064 := by decide +kernel

theorem rowLow065_ok : grid.lowCorrect 1 1216 64 rowLow065 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
