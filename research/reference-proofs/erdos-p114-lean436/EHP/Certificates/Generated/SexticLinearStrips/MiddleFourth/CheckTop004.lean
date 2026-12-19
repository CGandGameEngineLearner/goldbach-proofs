module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop012_ok : grid.topCorrect 6 48 8 radix rowTop012 := by decide +kernel

theorem rowTop013_ok : grid.topCorrect 6 48 16 radix rowTop013 := by decide +kernel

theorem rowTop014_ok : grid.topCorrect 6 56 8 radix rowTop014 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
