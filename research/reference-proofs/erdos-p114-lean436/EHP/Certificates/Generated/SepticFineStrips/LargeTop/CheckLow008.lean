module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow004

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow024_ok : grid.lowCorrect 1 640 64 rowLow024 := by decide +kernel

theorem rowLow025_ok : grid.lowCorrect 1 672 32 rowLow025 := by decide +kernel

theorem rowLow026_ok : grid.lowCorrect 1 704 32 rowLow026 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
