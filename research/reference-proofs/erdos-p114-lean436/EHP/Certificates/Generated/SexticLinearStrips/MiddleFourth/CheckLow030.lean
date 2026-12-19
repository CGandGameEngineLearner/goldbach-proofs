module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow026

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow090_ok : grid.lowCorrect 1 504 24 rowLow090 := by decide +kernel

theorem rowLow091_ok : grid.lowCorrect 1 528 24 rowLow091 := by decide +kernel

theorem rowLow092_ok : grid.lowCorrect 1 552 12 rowLow092 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
