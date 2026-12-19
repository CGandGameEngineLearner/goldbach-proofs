module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow000

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow012_ok : grid.lowCorrect 1 480 16 rowLow012 := by decide +kernel

theorem rowLow013_ok : grid.lowCorrect 1 480 32 rowLow013 := by decide +kernel

theorem rowLow014_ok : grid.lowCorrect 1 496 16 rowLow014 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
