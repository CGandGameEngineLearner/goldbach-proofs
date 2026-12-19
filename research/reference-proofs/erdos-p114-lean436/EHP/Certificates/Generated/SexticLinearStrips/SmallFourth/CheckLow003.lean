module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.RowsData

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow009_ok : grid.lowCorrect 1 66 6 rowLow009 := by decide +kernel

theorem rowLow010_ok : grid.lowCorrect 1 72 6 rowLow010 := by decide +kernel

theorem rowLow011_ok : grid.lowCorrect 1 78 6 rowLow011 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
