module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow013

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow051_ok : grid.lowCorrect 1 960 64 rowLow051 := by decide +kernel

theorem rowLow052_ok : grid.lowCorrect 1 976 16 rowLow052 := by decide +kernel

theorem rowLow053_ok : grid.lowCorrect 1 992 32 rowLow053 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
