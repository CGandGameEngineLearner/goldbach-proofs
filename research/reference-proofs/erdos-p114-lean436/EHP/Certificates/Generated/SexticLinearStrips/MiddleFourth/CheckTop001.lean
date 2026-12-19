module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.RowsData

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop003_ok : grid.topCorrect 6 0 64 radix rowTop003 := by decide +kernel

theorem rowTop004_ok : grid.topCorrect 6 8 8 radix rowTop004 := by decide +kernel

theorem rowTop005_ok : grid.topCorrect 6 16 8 radix rowTop005 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
