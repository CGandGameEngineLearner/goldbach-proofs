module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow021

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow075_ok : grid.lowCorrect 1 414 6 rowLow075 := by decide +kernel

theorem rowLow076_ok : grid.lowCorrect 1 417 3 rowLow076 := by decide +kernel

theorem rowLow077_ok : grid.lowCorrect 1 420 3 rowLow077 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
