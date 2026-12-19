module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop021_ok : grid.topCorrect 6 192 16 radix rowTop021 := by decide +kernel

theorem rowTop022_ok : grid.topCorrect 6 192 32 radix rowTop022 := by decide +kernel

theorem rowTop023_ok : grid.topCorrect 6 192 64 radix rowTop023 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
