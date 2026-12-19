module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow031

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow105_ok : grid.lowCorrect 1 690 6 rowLow105 := by decide +kernel

theorem rowLow106_ok : grid.lowCorrect 1 696 6 rowLow106 := by decide +kernel

theorem rowLow107_ok : grid.lowCorrect 1 702 6 rowLow107 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.SmallFourth
