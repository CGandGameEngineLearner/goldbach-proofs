module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow009

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow039_ok : grid.lowCorrect 1 864 16 rowLow039 := by decide +kernel

theorem rowLow040_ok : grid.lowCorrect 1 864 32 rowLow040 := by decide +kernel

theorem rowLow041_ok : grid.lowCorrect 1 880 16 rowLow041 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
