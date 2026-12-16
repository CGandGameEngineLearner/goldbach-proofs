module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop018_ok : grid.topCorrect 7 200 19 radix rowTop018 := by decide +kernel

theorem rowTop019_ok : grid.topCorrect 7 219 18 radix rowTop019 := by decide +kernel

theorem rowTop020_ok : grid.topCorrect 7 219 37 radix rowTop020 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
