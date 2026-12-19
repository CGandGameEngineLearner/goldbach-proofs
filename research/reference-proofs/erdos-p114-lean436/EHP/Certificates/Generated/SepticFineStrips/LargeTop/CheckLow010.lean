module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow006

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow030_ok : grid.lowCorrect 1 768 32 rowLow030 := by decide +kernel

theorem rowLow031_ok : grid.lowCorrect 1 768 64 rowLow031 := by decide +kernel

theorem rowLow032_ok : grid.lowCorrect 1 784 16 rowLow032 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
