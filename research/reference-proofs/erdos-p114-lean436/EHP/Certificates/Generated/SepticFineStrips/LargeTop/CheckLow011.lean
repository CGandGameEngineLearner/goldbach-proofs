module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow007

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow033_ok : grid.lowCorrect 1 800 16 rowLow033 := by decide +kernel

theorem rowLow034_ok : grid.lowCorrect 1 800 32 rowLow034 := by decide +kernel

theorem rowLow035_ok : grid.lowCorrect 1 816 16 rowLow035 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
