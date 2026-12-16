module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop042_ok : grid.topCorrect 6 176 8 radix rowTop042 := by decide +kernel

theorem rowTop043_ok : grid.topCorrect 6 176 16 radix rowTop043 := by decide +kernel

theorem rowTop044_ok : grid.topCorrect 6 184 8 radix rowTop044 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
