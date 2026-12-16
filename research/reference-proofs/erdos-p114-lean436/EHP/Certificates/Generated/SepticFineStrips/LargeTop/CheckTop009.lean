module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop005

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop027_ok : grid.topCorrect 7 329 18 radix rowTop027 := by decide +kernel

theorem rowTop028_ok : grid.topCorrect 7 329 37 radix rowTop028 := by decide +kernel

theorem rowTop029_ok : grid.topCorrect 7 347 19 radix rowTop029 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
