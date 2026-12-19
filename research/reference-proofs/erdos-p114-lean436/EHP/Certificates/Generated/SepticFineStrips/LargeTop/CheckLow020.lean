module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow016

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow060_ok : grid.lowCorrect 1 1152 32 rowLow060 := by decide +kernel

theorem rowLow061_ok : grid.lowCorrect 1 1152 64 rowLow061 := by decide +kernel

theorem rowLow062_ok : grid.lowCorrect 1 1184 32 rowLow062 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
