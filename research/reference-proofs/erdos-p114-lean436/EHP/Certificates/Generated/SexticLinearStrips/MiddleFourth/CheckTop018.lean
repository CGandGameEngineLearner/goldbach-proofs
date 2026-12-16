module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop014

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop054_ok : grid.topCorrect 6 224 16 radix rowTop054 := by decide +kernel

theorem rowTop055_ok : grid.topCorrect 6 224 32 radix rowTop055 := by decide +kernel

theorem rowTop056_ok : grid.topCorrect 6 232 8 radix rowTop056 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
