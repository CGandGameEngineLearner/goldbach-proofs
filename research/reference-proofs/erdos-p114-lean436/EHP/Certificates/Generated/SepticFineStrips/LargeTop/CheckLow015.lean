module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow011

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow045_ok : grid.lowCorrect 1 912 16 rowLow045 := by decide +kernel

theorem rowLow046_ok : grid.lowCorrect 1 928 16 rowLow046 := by decide +kernel

theorem rowLow047_ok : grid.lowCorrect 1 928 32 rowLow047 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
