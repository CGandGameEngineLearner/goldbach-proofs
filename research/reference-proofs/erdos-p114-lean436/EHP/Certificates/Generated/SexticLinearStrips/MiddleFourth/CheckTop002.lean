module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.RowsData

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop006_ok : grid.topCorrect 6 16 16 radix rowTop006 := by decide +kernel

theorem rowTop007_ok : grid.topCorrect 6 24 8 radix rowTop007 := by decide +kernel

theorem rowTop008_ok : grid.topCorrect 6 32 8 radix rowTop008 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
