module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow002

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow018_ok : grid.lowCorrect 1 132 12 rowLow018 := by decide +kernel

theorem rowLow019_ok : grid.lowCorrect 1 144 12 rowLow019 := by decide +kernel

theorem rowLow020_ok : grid.lowCorrect 1 156 12 rowLow020 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
