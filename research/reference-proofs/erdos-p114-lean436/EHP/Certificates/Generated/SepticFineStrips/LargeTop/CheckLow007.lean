module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow003

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow021_ok : grid.lowCorrect 1 576 64 rowLow021 := by decide +kernel

theorem rowLow022_ok : grid.lowCorrect 1 608 32 rowLow022 := by decide +kernel

theorem rowLow023_ok : grid.lowCorrect 1 640 32 rowLow023 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
