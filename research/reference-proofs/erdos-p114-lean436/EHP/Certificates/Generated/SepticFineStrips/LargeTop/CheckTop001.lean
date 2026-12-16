module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.RowsData

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop003_ok : grid.topCorrect 7 36 18 radix rowTop003 := by decide +kernel

theorem rowTop004_ok : grid.topCorrect 7 36 37 radix rowTop004 := by decide +kernel

theorem rowTop005_ok : grid.topCorrect 7 54 19 radix rowTop005 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
