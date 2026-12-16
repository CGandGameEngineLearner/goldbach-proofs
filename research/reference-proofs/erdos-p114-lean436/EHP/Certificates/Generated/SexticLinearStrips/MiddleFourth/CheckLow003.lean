module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.RowsData

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow009_ok : grid.lowCorrect 1 96 24 rowLow009 := by decide +kernel

theorem rowLow010_ok : grid.lowCorrect 1 120 24 rowLow010 := by decide +kernel

theorem rowLow011_ok : grid.lowCorrect 1 144 24 rowLow011 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
