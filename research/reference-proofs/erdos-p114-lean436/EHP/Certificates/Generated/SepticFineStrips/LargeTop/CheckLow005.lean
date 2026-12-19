module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow001

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow015_ok : grid.lowCorrect 1 512 16 rowLow015 := by decide +kernel

theorem rowLow016_ok : grid.lowCorrect 1 512 32 rowLow016 := by decide +kernel

theorem rowLow017_ok : grid.lowCorrect 1 512 64 rowLow017 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
