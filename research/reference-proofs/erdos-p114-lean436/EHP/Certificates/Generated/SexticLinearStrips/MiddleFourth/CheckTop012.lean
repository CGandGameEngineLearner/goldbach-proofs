module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop036_ok : grid.topCorrect 6 144 16 radix rowTop036 := by decide +kernel

theorem rowTop037_ok : grid.topCorrect 6 152 8 radix rowTop037 := by decide +kernel

theorem rowTop038_ok : grid.topCorrect 6 160 8 radix rowTop038 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
