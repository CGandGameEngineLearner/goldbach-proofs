module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow015

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow057_ok : grid.lowCorrect 1 1088 32 rowLow057 := by decide +kernel

theorem rowLow058_ok : grid.lowCorrect 1 1088 64 rowLow058 := by decide +kernel

theorem rowLow059_ok : grid.lowCorrect 1 1120 32 rowLow059 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
