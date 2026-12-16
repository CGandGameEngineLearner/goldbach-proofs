module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.RowsData

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow000_ok : grid.lowCorrect 1 0 64 rowLow000 := by decide +kernel

theorem rowLow001_ok : grid.lowCorrect 1 64 64 rowLow001 := by decide +kernel

theorem rowLow002_ok : grid.lowCorrect 1 128 64 rowLow002 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
