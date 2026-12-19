module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.RowsData

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow000_ok : grid.lowCorrect 1 0 24 rowLow000 := by decide +kernel

theorem rowLow001_ok : grid.lowCorrect 1 0 48 rowLow001 := by decide +kernel

theorem rowLow002_ok : grid.lowCorrect 1 24 24 rowLow002 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
