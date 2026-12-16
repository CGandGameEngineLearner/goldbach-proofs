module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow005

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow027_ok : grid.lowCorrect 1 225 3 rowLow027 := by decide +kernel

theorem rowLow028_ok : grid.lowCorrect 1 228 3 rowLow028 := by decide +kernel

theorem rowLow029_ok : grid.lowCorrect 1 228 6 rowLow029 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
