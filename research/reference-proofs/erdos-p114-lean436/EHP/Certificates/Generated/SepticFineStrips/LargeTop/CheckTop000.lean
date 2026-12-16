module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.RowsData

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop000_ok : grid.topCorrect 7 0 36 radix rowTop000 := by decide +kernel

theorem rowTop001_ok : grid.topCorrect 7 0 73 radix rowTop001 := by decide +kernel

theorem rowTop002_ok : grid.topCorrect 7 0 146 radix rowTop002 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
