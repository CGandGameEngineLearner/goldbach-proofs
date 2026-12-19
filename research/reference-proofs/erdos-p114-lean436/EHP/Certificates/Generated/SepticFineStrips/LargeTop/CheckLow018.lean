module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow014

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow054_ok : grid.lowCorrect 1 1024 32 rowLow054 := by decide +kernel

theorem rowLow055_ok : grid.lowCorrect 1 1024 64 rowLow055 := by decide +kernel

theorem rowLow056_ok : grid.lowCorrect 1 1056 32 rowLow056 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
