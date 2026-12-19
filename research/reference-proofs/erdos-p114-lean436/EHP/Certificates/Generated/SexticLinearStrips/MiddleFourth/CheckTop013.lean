module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop009

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop039_ok : grid.topCorrect 6 160 16 radix rowTop039 := by decide +kernel

theorem rowTop040_ok : grid.topCorrect 6 160 32 radix rowTop040 := by decide +kernel

theorem rowTop041_ok : grid.topCorrect 6 168 8 radix rowTop041 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
