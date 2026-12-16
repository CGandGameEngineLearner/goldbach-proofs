module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow019

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow069_ok : grid.lowCorrect 1 1264 16 rowLow069 := by decide +kernel

theorem rowLow070_ok : grid.lowCorrect 1 1280 32 rowLow070 := by decide +kernel

theorem rowLow071_ok : grid.lowCorrect 1 1312 32 rowLow071 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
