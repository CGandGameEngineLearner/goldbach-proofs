module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow024

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow084_ok : grid.lowCorrect 1 1856 64 rowLow084 := by decide +kernel

theorem rowLow085_ok : grid.lowCorrect 1 1920 64 rowLow085 := by decide +kernel

theorem rowLow086_ok : grid.lowCorrect 1 1984 64 rowLow086 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
