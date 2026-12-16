module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.RowsData

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow003_ok : grid.lowCorrect 1 48 12 rowLow003 := by decide +kernel

theorem rowLow004_ok : grid.lowCorrect 1 48 24 rowLow004 := by decide +kernel

theorem rowLow005_ok : grid.lowCorrect 1 60 12 rowLow005 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
