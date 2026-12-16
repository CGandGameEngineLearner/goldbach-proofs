module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop024_ok : grid.topCorrect 7 293 36 radix rowTop024 := by decide +kernel

theorem rowTop025_ok : grid.topCorrect 7 293 73 radix rowTop025 := by decide +kernel

theorem rowTop026_ok : grid.topCorrect 7 293 146 radix rowTop026 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
