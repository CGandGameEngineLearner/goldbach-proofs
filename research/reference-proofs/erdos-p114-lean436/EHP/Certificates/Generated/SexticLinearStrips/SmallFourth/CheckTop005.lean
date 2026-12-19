module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop015_ok : grid.topCorrect 6 128 32 radix rowTop015 := by decide +kernel

theorem rowTop016_ok : grid.topCorrect 6 128 64 radix rowTop016 := by decide +kernel

theorem rowTop017_ok : grid.topCorrect 6 144 16 radix rowTop017 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
