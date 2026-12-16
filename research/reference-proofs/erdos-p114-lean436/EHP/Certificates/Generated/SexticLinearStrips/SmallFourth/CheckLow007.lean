module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow021_ok : grid.lowCorrect 1 168 12 rowLow021 := by decide +kernel

theorem rowLow022_ok : grid.lowCorrect 1 180 6 rowLow022 := by decide +kernel

theorem rowLow023_ok : grid.lowCorrect 1 180 12 rowLow023 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
