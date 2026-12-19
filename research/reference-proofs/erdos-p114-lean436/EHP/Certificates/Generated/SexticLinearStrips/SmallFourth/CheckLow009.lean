module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow005

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow027_ok : grid.lowCorrect 1 198 6 rowLow027 := by decide +kernel

theorem rowLow028_ok : grid.lowCorrect 1 204 6 rowLow028 := by decide +kernel

theorem rowLow029_ok : grid.lowCorrect 1 204 12 rowLow029 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
