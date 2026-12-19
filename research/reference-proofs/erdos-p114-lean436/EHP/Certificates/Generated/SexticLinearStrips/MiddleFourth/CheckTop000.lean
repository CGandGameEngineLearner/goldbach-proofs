module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.RowsData

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop000_ok : grid.topCorrect 6 0 8 radix rowTop000 := by decide +kernel

theorem rowTop001_ok : grid.topCorrect 6 0 16 radix rowTop001 := by decide +kernel

theorem rowTop002_ok : grid.topCorrect 6 0 32 radix rowTop002 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
