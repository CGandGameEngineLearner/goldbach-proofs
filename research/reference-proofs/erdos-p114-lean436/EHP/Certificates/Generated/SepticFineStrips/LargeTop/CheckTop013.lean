module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop009

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop039_ok : grid.topCorrect 7 475 37 radix rowTop039 := by decide +kernel

theorem rowTop040_ok : grid.topCorrect 7 493 19 radix rowTop040 := by decide +kernel

theorem rowTop041_ok : grid.topCorrect 7 512 18 radix rowTop041 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
