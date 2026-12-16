module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop033_ok : grid.topCorrect 7 402 37 radix rowTop033 := by decide +kernel

theorem rowTop034_ok : grid.topCorrect 7 420 19 radix rowTop034 := by decide +kernel

theorem rowTop035_ok : grid.topCorrect 7 439 36 radix rowTop035 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
