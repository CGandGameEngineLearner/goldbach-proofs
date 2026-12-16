module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop048_ok : grid.topCorrect 6 192 64 radix rowTop048 := by decide +kernel

theorem rowTop049_ok : grid.topCorrect 6 200 8 radix rowTop049 := by decide +kernel

theorem rowTop050_ok : grid.topCorrect 6 208 8 radix rowTop050 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
