module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.RowsData

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop009_ok : grid.topCorrect 7 91 18 radix rowTop009 := by decide +kernel

theorem rowTop010_ok : grid.topCorrect 7 109 18 radix rowTop010 := by decide +kernel

theorem rowTop011_ok : grid.topCorrect 7 109 37 radix rowTop011 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
