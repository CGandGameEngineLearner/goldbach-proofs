module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow020

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow072_ok : grid.lowCorrect 1 1344 32 rowLow072 := by decide +kernel

theorem rowLow073_ok : grid.lowCorrect 1 1344 64 rowLow073 := by decide +kernel

theorem rowLow074_ok : grid.lowCorrect 1 1376 32 rowLow074 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
