module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop021_ok : grid.topCorrect 6 80 16 radix rowTop021 := by decide +kernel

theorem rowTop022_ok : grid.topCorrect 6 88 8 radix rowTop022 := by decide +kernel

theorem rowTop023_ok : grid.topCorrect 6 96 8 radix rowTop023 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
