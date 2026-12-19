module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.RowsData

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop006_ok : grid.topCorrect 6 48 16 radix rowTop006 := by decide +kernel

theorem rowTop007_ok : grid.topCorrect 6 64 16 radix rowTop007 := by decide +kernel

theorem rowTop008_ok : grid.topCorrect 6 64 32 radix rowTop008 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
