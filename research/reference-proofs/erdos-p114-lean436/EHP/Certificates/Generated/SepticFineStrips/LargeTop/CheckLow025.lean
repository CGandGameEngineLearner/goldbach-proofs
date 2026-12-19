module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow021

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow075_ok : grid.lowCorrect 1 1408 64 rowLow075 := by decide +kernel

theorem rowLow076_ok : grid.lowCorrect 1 1472 64 rowLow076 := by decide +kernel

theorem rowLow077_ok : grid.lowCorrect 1 1536 64 rowLow077 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
