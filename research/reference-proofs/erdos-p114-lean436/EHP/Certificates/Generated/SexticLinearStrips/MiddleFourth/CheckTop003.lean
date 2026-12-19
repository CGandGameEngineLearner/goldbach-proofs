module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.RowsData

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop009_ok : grid.topCorrect 6 32 16 radix rowTop009 := by decide +kernel

theorem rowTop010_ok : grid.topCorrect 6 32 32 radix rowTop010 := by decide +kernel

theorem rowTop011_ok : grid.topCorrect 6 40 8 radix rowTop011 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
