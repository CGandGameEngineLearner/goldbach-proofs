module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.RowsData

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow003_ok : grid.lowCorrect 1 192 64 rowLow003 := by decide +kernel

theorem rowLow004_ok : grid.lowCorrect 1 256 64 rowLow004 := by decide +kernel

theorem rowLow005_ok : grid.lowCorrect 1 320 64 rowLow005 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
