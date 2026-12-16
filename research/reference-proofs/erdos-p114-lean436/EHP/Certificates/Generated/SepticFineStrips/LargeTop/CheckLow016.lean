module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow012

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow048_ok : grid.lowCorrect 1 944 16 rowLow048 := by decide +kernel

theorem rowLow049_ok : grid.lowCorrect 1 960 16 rowLow049 := by decide +kernel

theorem rowLow050_ok : grid.lowCorrect 1 960 32 rowLow050 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
