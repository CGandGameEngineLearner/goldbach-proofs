module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop057_ok : grid.topCorrect 6 240 8 radix rowTop057 := by decide +kernel

theorem rowTop058_ok : grid.topCorrect 6 240 16 radix rowTop058 := by decide +kernel

theorem rowTop059_ok : grid.topCorrect 6 248 8 radix rowTop059 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
