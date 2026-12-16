module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop006

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop030_ok : grid.topCorrect 7 366 36 radix rowTop030 := by decide +kernel

theorem rowTop031_ok : grid.topCorrect 7 366 73 radix rowTop031 := by decide +kernel

theorem rowTop032_ok : grid.topCorrect 7 402 18 radix rowTop032 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
