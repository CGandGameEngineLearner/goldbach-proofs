module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow023

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow081_ok : grid.lowCorrect 1 1664 64 rowLow081 := by decide +kernel

theorem rowLow082_ok : grid.lowCorrect 1 1728 64 rowLow082 := by decide +kernel

theorem rowLow083_ok : grid.lowCorrect 1 1792 64 rowLow083 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
