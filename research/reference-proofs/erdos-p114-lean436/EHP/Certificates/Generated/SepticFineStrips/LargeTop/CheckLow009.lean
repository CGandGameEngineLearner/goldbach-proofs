module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow005

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowLow027_ok : grid.lowCorrect 1 704 64 rowLow027 := by decide +kernel

theorem rowLow028_ok : grid.lowCorrect 1 736 32 rowLow028 := by decide +kernel

theorem rowLow029_ok : grid.lowCorrect 1 768 16 rowLow029 := by decide +kernel

end EHP.Certificates.SepticFineStrips.LargeTop
