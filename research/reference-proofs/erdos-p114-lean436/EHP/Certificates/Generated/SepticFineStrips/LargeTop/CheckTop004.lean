module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop012_ok : grid.topCorrect 7 127 19 radix rowTop012 := by decide +kernel

theorem rowTop013_ok : grid.topCorrect 7 146 36 radix rowTop013 := by decide +kernel

theorem rowTop014_ok : grid.topCorrect 7 146 73 radix rowTop014 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
