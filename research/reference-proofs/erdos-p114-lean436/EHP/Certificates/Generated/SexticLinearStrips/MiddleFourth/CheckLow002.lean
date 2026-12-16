module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.RowsData

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow006_ok : grid.lowCorrect 1 72 12 rowLow006 := by decide +kernel

theorem rowLow007_ok : grid.lowCorrect 1 72 24 rowLow007 := by decide +kernel

theorem rowLow008_ok : grid.lowCorrect 1 84 12 rowLow008 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
