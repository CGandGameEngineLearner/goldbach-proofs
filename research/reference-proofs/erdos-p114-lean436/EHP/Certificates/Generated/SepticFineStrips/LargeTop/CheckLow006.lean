module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow002

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow018_ok : grid.lowCorrect 1 528 16 rowLow018 := by decide +kernel

theorem rowLow019_ok : grid.lowCorrect 1 544 32 rowLow019 := by decide +kernel

theorem rowLow020_ok : grid.lowCorrect 1 576 32 rowLow020 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
