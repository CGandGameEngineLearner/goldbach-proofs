module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow018

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow066_ok : grid.lowCorrect 1 1232 16 rowLow066 := by decide +kernel

theorem rowLow067_ok : grid.lowCorrect 1 1248 16 rowLow067 := by decide +kernel

theorem rowLow068_ok : grid.lowCorrect 1 1248 32 rowLow068 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
