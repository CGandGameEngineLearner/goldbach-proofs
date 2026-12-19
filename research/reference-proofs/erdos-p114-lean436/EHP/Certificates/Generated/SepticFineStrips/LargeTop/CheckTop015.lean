module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop011

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop045_ok : grid.topCorrect 7 549 37 radix rowTop045 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
