module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop007

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop033_ok : grid.topCorrect 6 128 64 radix rowTop033 := by decide +kernel

theorem rowTop034_ok : grid.topCorrect 6 136 8 radix rowTop034 := by decide +kernel

theorem rowTop035_ok : grid.topCorrect 6 144 8 radix rowTop035 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
