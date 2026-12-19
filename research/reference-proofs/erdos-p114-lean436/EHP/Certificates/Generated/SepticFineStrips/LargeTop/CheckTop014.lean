module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop042_ok : grid.topCorrect 7 512 37 radix rowTop042 := by decide +kernel

theorem rowTop043_ok : grid.topCorrect 7 512 74 radix rowTop043 := by decide +kernel

theorem rowTop044_ok : grid.topCorrect 7 530 19 radix rowTop044 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
