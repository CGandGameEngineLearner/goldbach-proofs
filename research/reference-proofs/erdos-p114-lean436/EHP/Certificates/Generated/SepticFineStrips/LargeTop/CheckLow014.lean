module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow010

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow042_ok : grid.lowCorrect 1 896 16 rowLow042 := by decide +kernel

theorem rowLow043_ok : grid.lowCorrect 1 896 32 rowLow043 := by decide +kernel

theorem rowLow044_ok : grid.lowCorrect 1 896 64 rowLow044 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
