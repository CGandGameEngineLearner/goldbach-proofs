module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.RowsData

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop003_ok : grid.topCorrect 6 16 16 radix rowTop003 := by decide +kernel

theorem rowTop004_ok : grid.topCorrect 6 32 16 radix rowTop004 := by decide +kernel

theorem rowTop005_ok : grid.topCorrect 6 32 32 radix rowTop005 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
