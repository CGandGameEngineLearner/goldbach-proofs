module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop030_ok : grid.topCorrect 6 128 8 radix rowTop030 := by decide +kernel

theorem rowTop031_ok : grid.topCorrect 6 128 16 radix rowTop031 := by decide +kernel

theorem rowTop032_ok : grid.topCorrect 6 128 32 radix rowTop032 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
