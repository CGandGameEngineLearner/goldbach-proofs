module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop051_ok : grid.topCorrect 6 208 16 radix rowTop051 := by decide +kernel

theorem rowTop052_ok : grid.topCorrect 6 216 8 radix rowTop052 := by decide +kernel

theorem rowTop053_ok : grid.topCorrect 6 224 8 radix rowTop053 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
