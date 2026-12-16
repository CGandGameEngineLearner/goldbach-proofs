module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop011

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop045_ok : grid.topCorrect 6 192 8 radix rowTop045 := by decide +kernel

theorem rowTop046_ok : grid.topCorrect 6 192 16 radix rowTop046 := by decide +kernel

theorem rowTop047_ok : grid.topCorrect 6 192 32 radix rowTop047 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
