module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop027_ok : grid.topCorrect 6 240 16 radix rowTop027 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
