module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.RowsData

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow003_ok : grid.lowCorrect 1 36 6 rowLow003 := by decide +kernel

theorem rowLow004_ok : grid.lowCorrect 1 36 12 rowLow004 := by decide +kernel

theorem rowLow005_ok : grid.lowCorrect 1 42 6 rowLow005 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
