module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop001

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop015_ok : grid.topCorrect 7 146 147 radix rowTop015 := by decide +kernel

theorem rowTop016_ok : grid.topCorrect 7 182 18 radix rowTop016 := by decide +kernel

theorem rowTop017_ok : grid.topCorrect 7 182 37 radix rowTop017 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
