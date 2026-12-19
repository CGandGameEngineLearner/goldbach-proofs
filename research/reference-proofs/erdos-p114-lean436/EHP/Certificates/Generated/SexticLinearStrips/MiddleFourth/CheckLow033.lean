module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow029

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow099_ok : grid.lowCorrect 1 672 24 rowLow099 := by decide +kernel

theorem rowLow100_ok : grid.lowCorrect 1 672 48 rowLow100 := by decide +kernel

theorem rowLow101_ok : grid.lowCorrect 1 696 24 rowLow101 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
