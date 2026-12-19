module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow008

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow036_ok : grid.lowCorrect 1 832 16 rowLow036 := by decide +kernel

theorem rowLow037_ok : grid.lowCorrect 1 832 32 rowLow037 := by decide +kernel

theorem rowLow038_ok : grid.lowCorrect 1 848 16 rowLow038 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
