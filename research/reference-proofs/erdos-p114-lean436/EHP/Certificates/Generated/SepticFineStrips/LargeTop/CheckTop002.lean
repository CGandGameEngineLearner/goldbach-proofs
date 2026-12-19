module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.RowsData

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop006_ok : grid.topCorrect 7 73 18 radix rowTop006 := by decide +kernel

theorem rowTop007_ok : grid.topCorrect 7 73 36 radix rowTop007 := by decide +kernel

theorem rowTop008_ok : grid.topCorrect 7 73 73 radix rowTop008 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
