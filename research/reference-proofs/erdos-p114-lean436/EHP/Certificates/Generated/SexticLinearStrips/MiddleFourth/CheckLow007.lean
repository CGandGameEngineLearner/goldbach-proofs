module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow021_ok : grid.lowCorrect 1 216 3 rowLow021 := by decide +kernel

theorem rowLow022_ok : grid.lowCorrect 1 216 6 rowLow022 := by decide +kernel

theorem rowLow023_ok : grid.lowCorrect 1 216 12 rowLow023 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
