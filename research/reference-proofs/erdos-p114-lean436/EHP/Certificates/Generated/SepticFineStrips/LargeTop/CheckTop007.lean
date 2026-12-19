module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop003

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop021_ok : grid.topCorrect 7 219 74 radix rowTop021 := by decide +kernel

theorem rowTop022_ok : grid.topCorrect 7 237 19 radix rowTop022 := by decide +kernel

theorem rowTop023_ok : grid.topCorrect 7 256 37 radix rowTop023 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
