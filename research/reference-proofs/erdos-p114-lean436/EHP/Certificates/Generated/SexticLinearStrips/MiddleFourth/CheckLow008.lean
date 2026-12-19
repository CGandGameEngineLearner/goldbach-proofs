module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow024_ok : grid.lowCorrect 1 219 3 rowLow024 := by decide +kernel

theorem rowLow025_ok : grid.lowCorrect 1 222 3 rowLow025 := by decide +kernel

theorem rowLow026_ok : grid.lowCorrect 1 222 6 rowLow026 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
