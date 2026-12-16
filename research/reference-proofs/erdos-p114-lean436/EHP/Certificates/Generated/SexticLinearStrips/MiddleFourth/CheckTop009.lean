module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop027_ok : grid.topCorrect 6 112 8 radix rowTop027 := by decide +kernel

theorem rowTop028_ok : grid.topCorrect 6 112 16 radix rowTop028 := by decide +kernel

theorem rowTop029_ok : grid.topCorrect 6 120 8 radix rowTop029 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
