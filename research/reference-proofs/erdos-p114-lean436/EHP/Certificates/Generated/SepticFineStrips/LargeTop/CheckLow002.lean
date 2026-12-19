module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.RowsData

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow006_ok : grid.lowCorrect 1 384 32 rowLow006 := by decide +kernel

theorem rowLow007_ok : grid.lowCorrect 1 384 64 rowLow007 := by decide +kernel

theorem rowLow008_ok : grid.lowCorrect 1 416 32 rowLow008 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
