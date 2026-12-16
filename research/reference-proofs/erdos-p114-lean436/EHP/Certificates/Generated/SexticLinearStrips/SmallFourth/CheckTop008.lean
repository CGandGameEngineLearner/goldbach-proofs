module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop024_ok : grid.topCorrect 6 208 16 radix rowTop024 := by decide +kernel

theorem rowTop025_ok : grid.topCorrect 6 224 16 radix rowTop025 := by decide +kernel

theorem rowTop026_ok : grid.topCorrect 6 224 32 radix rowTop026 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
