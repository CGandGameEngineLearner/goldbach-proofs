module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop036_ok : grid.topCorrect 7 439 73 radix rowTop036 := by decide +kernel

theorem rowTop037_ok : grid.topCorrect 7 439 147 radix rowTop037 := by decide +kernel

theorem rowTop038_ok : grid.topCorrect 7 475 18 radix rowTop038 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
